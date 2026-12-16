-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:05:04.485511+00:00
-- url     : https://prove2.me/submissions/a9e97507-d159-4230-8499-f2a502ac40ad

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
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_12.hex_70.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_5177_1_881_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_85.hex_e9.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_format_volume_s841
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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec99905_5177_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_5177_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_12 e ec_h0).2

private theorem ec99905_5177_1_21 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_12 e ec_h0).1

private theorem ec99905_5177_1_22 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_20 e ec_h0).2

private theorem ec99905_5177_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_20 e ec_h0).1

private theorem ec99905_5177_1_24 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec99905_5177_1_25 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_22 e ec_h0).1

private theorem ec99905_5177_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_22 e ec_h0).2

private theorem ec99905_5177_1_38 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec99905_5177_1_24 (nat_lit 0)

private theorem ec99905_5177_1_44 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec99905_5177_1_32 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_5177_1_32) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_5177_1_32) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_5177_1_32

private theorem ec99905_5177_1_64 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_5177_1_45 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_5177_1_45 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_5177_1_45

private theorem ec99905_5177_1_69 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_46 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_46 e) → @LE.le Real Real.instLE (ec99905_5177_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_5177_1_46 e)

private theorem ec99905_5177_1_84 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_5177_1_66 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_5177_1_66 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_5177_1_66

private theorem ec99905_5177_1_92 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_68 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_5177_1_68 e)

private theorem ec99905_5177_1_93 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_5177_1_68 e)

private theorem ec99905_5177_1_99 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_71 → @LT.lt Real Real.instLT ec99905_5177_1_71 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_71

private theorem ec99905_5177_1_105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LT.lt Real Real.instLT (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_48 e) (ec99905_5177_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5177_1_48 e) (ec99905_5177_1_4 e)

private theorem ec99905_5177_1_130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_5177_1_46 e) ec99905_5177_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_5177_1_142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_46 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5177_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_46 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_46 e) → @LE.le Real Real.instLE (ec99905_5177_1_46 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_69 e ec99905_5177_1_31 ((by decide +kernel))).2

private theorem ec99905_5177_1_143 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) ec99905_5177_1_40)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) ec99905_5177_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5177_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) ec99905_5177_1_40) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_5177_1_48 e) ec99905_5177_1_40 ((by decide +kernel))).2

private theorem ec99905_5177_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_4 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 (ec99905_5177_1_4 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_5177_1_25 e ec_h0)

private theorem ec99905_5177_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) ec99905_5177_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5177_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_143 e).2.1

private theorem ec99905_5177_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5177_1_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_46 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_142 e).2.1

private theorem ec99905_5177_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_68 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_70 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_68 e) → @LT.lt Real Real.instLT (ec99905_5177_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_70 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_5177_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_68 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_70 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_68 e) → @LE.le Real Real.instLE (ec99905_5177_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_70 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5177_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_68 e) → @LE.le Real Real.instLE (ec99905_5177_1_68 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_70 e) → @LE.le Real Real.instLE (ec99905_5177_1_70 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_70 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_70 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)

private theorem ec99905_5177_1_169 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_5177_1_164)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_5177_1_164)) ec99905_5177_1_164) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_5177_1_164

private theorem ec99905_5177_1_174 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_5177_1_164)) ec99905_5177_1_164 :=
  ec99905_5177_1_169.2

private theorem ec99905_5177_1_175 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_5177_1_164) :=
  ec99905_5177_1_169.1

private theorem ec99905_5177_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_172 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_172 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_5177_1_172 e)

private theorem ec99905_5177_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5177_1_197 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_5177_1_197 e))) (ec99905_5177_1_197 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5177_1_197 e)

private theorem ec99905_5177_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_5177_1_197 e))) (ec99905_5177_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_207 e).2

private theorem ec99905_5177_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5177_1_197 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_207 e).1

private theorem ec99905_5177_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) (ec99905_5177_1_149 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) (ec99905_5177_1_149 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) (ec99905_5177_1_149 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_5177_1_149 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_5177_1_149 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) (ec99905_5177_1_149 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_48 e) → @LE.le Real Real.instLE (ec99905_5177_1_48 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_5177_1_149 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_48 e) (ec99905_5177_1_149 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_5177_1_48 e) (ec99905_5177_1_149 e)

private theorem ec99905_5177_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_199 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_199 e) → @LT.lt Real Real.instLT (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_199 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5177_1_199 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_199 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_199 e) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_199 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_199 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_199 e) → @LE.le Real Real.instLE (ec99905_5177_1_199 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_4 e) → @LE.le Real Real.instLE (ec99905_5177_1_4 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_199 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_199 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)

private theorem ec99905_5177_1_256 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_5177_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_5177_1_45)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_5177_1_164 ec99905_5177_1_45 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_5177_1_277 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_71 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_5177_1_71 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_5177_1_71 ec99905_5177_1_45 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_5177_1_32))

private theorem ec99905_5177_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5177_1_271 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_5177_1_271 e))) (ec99905_5177_1_271 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5177_1_271 e)

private theorem ec99905_5177_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_5177_1_271 e) b → False) → @LT.lt Real Real.instLT b (ec99905_5177_1_271 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_5177_1_271 e)

private theorem ec99905_5177_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5177_1_271 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5177_1_288 e).1

private theorem ec99905_5177_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_323 e) (ec99905_5177_1_323 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_5177_1_323 e)

private theorem ec99905_5177_1_351 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 ec99905_5177_1_36 ec99905_5177_1_319 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319

private theorem ec99905_5177_1_352 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319

private theorem ec99905_5177_1_354 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_36 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319

private theorem ec99905_5177_1_360 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5177_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5177_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_5177_1_353

private theorem ec99905_5177_1_362 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5177_1_353 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5177_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_5177_1_353

private theorem ec99905_5177_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_5177_1_173) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_46 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_5177_1_173 (ec99905_5177_1_46 e) (ec99905_5177_1_21 e ec_h0) ec99905_5177_1_175

private theorem ec99905_5177_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_208 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_48 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_5177_1_208 e) (ec99905_5177_1_48 e) (ec99905_5177_1_23 e ec_h0) (ec99905_5177_1_212 e)

private theorem ec99905_5177_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_48 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_208 e) (ec99905_5177_1_48 e) (ec99905_5177_1_212 e) (ec99905_5177_1_23 e ec_h0)

private theorem ec99905_5177_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)

private theorem ec99905_5177_1_426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) ec99905_5177_1_59 (ec99905_5177_1_403 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)

private theorem ec99905_5177_1_428 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)

private theorem ec99905_5177_1_429 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e)

private theorem ec99905_5177_1_432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_427 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_427 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_427 e)

private theorem ec99905_5177_1_435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_70 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_99 (ec99905_5177_1_70 e) ec99905_5177_1_277 (ec99905_5177_1_44 (ec99905_5177_1_35 e) (ec99905_5177_1_26 e ec_h0).1).1

private theorem ec99905_5177_1_438 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5177_1_46 e) ec99905_5177_1_31) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_142 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_173 (ec99905_5177_1_46 e) ec99905_5177_1_175 (ec99905_5177_1_21 e ec_h0))

private theorem ec99905_5177_1_448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_5177_1_230 e) (ec99905_5177_1_197 e) (ec99905_5177_1_211 e)

private theorem ec99905_5177_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)

private theorem ec99905_5177_1_467 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)

private theorem ec99905_5177_1_468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) ec99905_5177_1_52 (ec99905_5177_1_445 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)

private theorem ec99905_5177_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e)

private theorem ec99905_5177_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)

private theorem ec99905_5177_1_494 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) ec99905_5177_1_80 (ec99905_5177_1_475 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)

private theorem ec99905_5177_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)

private theorem ec99905_5177_1_497 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)

private theorem ec99905_5177_1_499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_501 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_502 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_505 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_496 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_496 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_496 e)

private theorem ec99905_5177_1_532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_239 e).1 ((ec99905_5177_1_143 e).1 (ec99905_5177_1_418 e ec_h0)) (ec99905_5177_1_144 e ec_h0)

private theorem ec99905_5177_1_533 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 ec99905_5177_1_16 ec99905_5177_1_106 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 ec99905_5177_1_16 ec99905_5177_1_182 ec99905_5177_1_106 ec99905_5177_1_351

private theorem ec99905_5177_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_199 e) (ec99905_5177_1_4 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_199 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_4 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_239 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_5177_1_532 e ec_h0)

private theorem ec99905_5177_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_5177_1_529 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_297 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5177_1_529 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5177_1_297 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_529 e) → @LE.le Real Real.instLE (ec99905_5177_1_529 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5177_1_297 e) → @LE.le Real Real.instLE (ec99905_5177_1_297 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_297 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_529 e) (ec99905_5177_1_297 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_529 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_297 e)))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5177_1_529 e) (ec99905_5177_1_297 e)).2.2.2.2.2.2

private theorem ec99905_5177_1_562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) ec99905_5177_1_41 (ec99905_5177_1_341 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_424 e ec99905_5177_1_41 (ec99905_5177_1_61 e) (ec99905_5177_1_341 e) (ec99905_5177_1_426 e)

private theorem ec99905_5177_1_580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) ec99905_5177_1_39 (ec99905_5177_1_414 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_466 e ec99905_5177_1_39 (ec99905_5177_1_68 e) (ec99905_5177_1_414 e) (ec99905_5177_1_468 e)

private theorem ec99905_5177_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) ec99905_5177_1_50 ec99905_5177_1_385 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_493 e ec99905_5177_1_50 (ec99905_5177_1_216 e) ec99905_5177_1_385 (ec99905_5177_1_494 e)

private theorem ec99905_5177_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) ec99905_5177_1_5 ec99905_5177_1_110 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_424 e ec99905_5177_1_5 (ec99905_5177_1_216 e) ec99905_5177_1_110 (ec99905_5177_1_562 e)

private theorem ec99905_5177_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_163 (ec99905_5177_1_584 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)

private theorem ec99905_5177_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_163 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)

private theorem ec99905_5177_1_593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)

private theorem ec99905_5177_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3689348814741910325200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3689348814741910325200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3689348814741910325200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_163 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)

private theorem ec99905_5177_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_596 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_600 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_592 e)

private theorem ec99905_5177_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)

private theorem ec99905_5177_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_202 (ec99905_5177_1_609 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)

private theorem ec99905_5177_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)

private theorem ec99905_5177_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20540676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20540676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20540676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_202 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)

private theorem ec99905_5177_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_622 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_623 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_616 e)

private theorem ec99905_5177_1_627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_157 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_230 e) (ec99905_5177_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) (ec99905_5177_1_438 e ec_h0) (ec99905_5177_1_448 e)) (ec99905_5177_1_417 e ec_h0)) (ec99905_5177_1_435 e ec_h0)

private theorem ec99905_5177_1_628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) ec99905_5177_1_14 (ec99905_5177_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_466 e ec99905_5177_1_14 (ec99905_5177_1_197 e) (ec99905_5177_1_259 e) (ec99905_5177_1_580 e)

private theorem ec99905_5177_1_629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_5177_1_45) ec99905_5177_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_5177_1_45)) (Nat.mul n ec99905_5177_1_232) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_623 e ec99905_5177_1_45 ec99905_5177_1_232

private theorem ec99905_5177_1_633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5177_1_68 e) (ec99905_5177_1_70 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_68 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5177_1_70 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5177_1_157 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_5177_1_627 e ec_h0)

private theorem ec99905_5177_1_636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) ec99905_5177_1_33 ec99905_5177_1_209 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_493 e ec99905_5177_1_33 ec99905_5177_1_182 ec99905_5177_1_209 (ec99905_5177_1_586 e)

private theorem ec99905_5177_1_640 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)

private theorem ec99905_5177_1_641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_249 (ec99905_5177_1_637 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)

private theorem ec99905_5177_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_249 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)

private theorem ec99905_5177_1_643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9671332696153762269323583680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9671332696153762269323583680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9671332696153762269323583680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)

private theorem ec99905_5177_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_644 e)

private theorem ec99905_5177_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) ec99905_5177_1_45 ec99905_5177_1_263 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_5177_1_45) (Nat.mul n ec99905_5177_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_653 e ec99905_5177_1_45 ec99905_5177_1_263

private theorem ec99905_5177_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) ec99905_5177_1_18 ec99905_5177_1_114 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_493 e ec99905_5177_1_18 ec99905_5177_1_73 ec99905_5177_1_114 (ec99905_5177_1_636 e)

private theorem ec99905_5177_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e)) ec99905_5177_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_80 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_495 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_5177_1_658 e)

private theorem ec99905_5177_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_153 (ec99905_5177_1_581 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_153 (ec99905_5177_1_68 e) (ec99905_5177_1_581 e) (ec99905_5177_1_590 e)

private theorem ec99905_5177_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)) (ec99905_5177_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_163 ec99905_5177_1_153) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_594 e ec99905_5177_1_153 (ec99905_5177_1_68 e) (ec99905_5177_1_581 e) (ec99905_5177_1_590 e)

private theorem ec99905_5177_1_669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_248 (ec99905_5177_1_668 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)

private theorem ec99905_5177_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)

private theorem ec99905_5177_1_671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)

private theorem ec99905_5177_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)

private theorem ec99905_5177_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5177_1_673 e)

private theorem ec99905_5177_1_681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_176 (ec99905_5177_1_587 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_176 ec99905_5177_1_188 (ec99905_5177_1_587 e) (ec99905_5177_1_613 e)

private theorem ec99905_5177_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_135 (ec99905_5177_1_568 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_135 (ec99905_5177_1_158 e) (ec99905_5177_1_568 e) (ec99905_5177_1_665 e)

private theorem ec99905_5177_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (ec99905_5177_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_249 ec99905_5177_1_236) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_642 e ec99905_5177_1_236 (ec99905_5177_1_68 e) (ec99905_5177_1_635 e) (ec99905_5177_1_641 e)

private theorem ec99905_5177_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_236 (ec99905_5177_1_635 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_236 (ec99905_5177_1_68 e) (ec99905_5177_1_635 e) (ec99905_5177_1_641 e)

private theorem ec99905_5177_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_162 (ec99905_5177_1_577 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_162 (ec99905_5177_1_217 e) (ec99905_5177_1_577 e) (ec99905_5177_1_681 e)

private theorem ec99905_5177_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_124 (ec99905_5177_1_558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_124 ec99905_5177_1_182 (ec99905_5177_1_558 e) (ec99905_5177_1_682 e)

private theorem ec99905_5177_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)) (ec99905_5177_1_61 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_202 ec99905_5177_1_147) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_615 e ec99905_5177_1_147 (ec99905_5177_1_61 e) (ec99905_5177_1_569 e) (ec99905_5177_1_685 e)

private theorem ec99905_5177_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_147 (ec99905_5177_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_147 (ec99905_5177_1_61 e) (ec99905_5177_1_569 e) (ec99905_5177_1_685 e)

private theorem ec99905_5177_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_115 (ec99905_5177_1_536 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_115 (ec99905_5177_1_222 e) (ec99905_5177_1_536 e) (ec99905_5177_1_686 e)

private theorem ec99905_5177_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_229 (ec99905_5177_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_229 (ec99905_5177_1_61 e) (ec99905_5177_1_631 e) (ec99905_5177_1_684 e)

private theorem ec99905_5177_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_78 (ec99905_5177_1_498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_78 (ec99905_5177_1_197 e) (ec99905_5177_1_498 e) (ec99905_5177_1_689 e)

private theorem ec99905_5177_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_138 (ec99905_5177_1_552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_138 (ec99905_5177_1_216 e) (ec99905_5177_1_552 e) (ec99905_5177_1_688 e)

private theorem ec99905_5177_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_235 (ec99905_5177_1_667 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_235 (ec99905_5177_1_313 e) (ec99905_5177_1_667 e) (ec99905_5177_1_669 e)

private theorem ec99905_5177_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_57 (ec99905_5177_1_394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_57 (ec99905_5177_1_308 e) (ec99905_5177_1_394 e) (ec99905_5177_1_691 e)

private theorem ec99905_5177_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_198 (ec99905_5177_1_611 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_198 (ec99905_5177_1_216 e) (ec99905_5177_1_611 e) (ec99905_5177_1_690 e)

private theorem ec99905_5177_1_696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_118 (ec99905_5177_1_542 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_118 (ec99905_5177_1_101 e) (ec99905_5177_1_542 e) (ec99905_5177_1_692 e)

private theorem ec99905_5177_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_34 (ec99905_5177_1_180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_34 (ec99905_5177_1_230 e) (ec99905_5177_1_180 e) (ec99905_5177_1_694 e)

private theorem ec99905_5177_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) ec99905_5177_1_19 (ec99905_5177_1_94 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_593 e ec99905_5177_1_19 ec99905_5177_1_45 (ec99905_5177_1_94 e) (ec99905_5177_1_697 e)

private theorem ec99905_5177_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e)) ec99905_5177_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_163 ec99905_5177_1_19) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_594 e ec99905_5177_1_19 ec99905_5177_1_45 (ec99905_5177_1_94 e) (ec99905_5177_1_697 e)

private theorem ec99905_5177_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_102 (ec99905_5177_1_528 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_102 (ec99905_5177_1_97 e) (ec99905_5177_1_528 e) (ec99905_5177_1_696 e)

private theorem ec99905_5177_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_183 (ec99905_5177_1_605 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_183 (ec99905_5177_1_97 e) (ec99905_5177_1_605 e) (ec99905_5177_1_695 e)

private theorem ec99905_5177_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_88 ec99905_5177_1_459 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_88 (ec99905_5177_1_214 e) ec99905_5177_1_459 (ec99905_5177_1_700 e)

private theorem ec99905_5177_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_58 ec99905_5177_1_379 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_58 ec99905_5177_1_182 ec99905_5177_1_379 (ec99905_5177_1_702 e)

private theorem ec99905_5177_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_227 (ec99905_5177_1_662 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_227 (ec99905_5177_1_531 e) (ec99905_5177_1_662 e) (ec99905_5177_1_693 e)

private theorem ec99905_5177_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_167 (ec99905_5177_1_582 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_167 (ec99905_5177_1_214 e) (ec99905_5177_1_582 e) (ec99905_5177_1_701 e)

private theorem ec99905_5177_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_28 ec99905_5177_1_304 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_28 ec99905_5177_1_73 ec99905_5177_1_304 (ec99905_5177_1_703 e)

private theorem ec99905_5177_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) ec99905_5177_1_17 ec99905_5177_1_205 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_612 e ec99905_5177_1_17 ec99905_5177_1_45 ec99905_5177_1_205 (ec99905_5177_1_706 e)

private theorem ec99905_5177_1_708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_5177_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_202 ec99905_5177_1_17) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_614 e ec99905_5177_1_17 ec99905_5177_1_45 ec99905_5177_1_205 (ec99905_5177_1_706 e)

private theorem ec99905_5177_1_709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_152 (ec99905_5177_1_571 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_152 (ec99905_5177_1_197 e) (ec99905_5177_1_571 e) (ec99905_5177_1_705 e)

private theorem ec99905_5177_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (ec99905_5177_1_197 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_249 ec99905_5177_1_152) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_642 e ec99905_5177_1_152 (ec99905_5177_1_197 e) (ec99905_5177_1_571 e) (ec99905_5177_1_705 e)

private theorem ec99905_5177_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_139 (ec99905_5177_1_560 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_139 (ec99905_5177_1_230 e) (ec99905_5177_1_560 e) (ec99905_5177_1_709 e)

private theorem ec99905_5177_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_203 (ec99905_5177_1_656 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_203 (ec99905_5177_1_553 e) (ec99905_5177_1_656 e) (ec99905_5177_1_704 e)

private theorem ec99905_5177_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_122 (ec99905_5177_1_547 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_122 (ec99905_5177_1_101 e) (ec99905_5177_1_547 e) (ec99905_5177_1_711 e)

private theorem ec99905_5177_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_104 (ec99905_5177_1_522 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_104 (ec99905_5177_1_222 e) (ec99905_5177_1_522 e) (ec99905_5177_1_713 e)

private theorem ec99905_5177_1_715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_271 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_178) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_178 (ec99905_5177_1_271 e) (ec99905_5177_1_639 e) (ec99905_5177_1_712 e)

private theorem ec99905_5177_1_716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_178 (ec99905_5177_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_178 (ec99905_5177_1_271 e) (ec99905_5177_1_639 e) (ec99905_5177_1_712 e)

private theorem ec99905_5177_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_83 (ec99905_5177_1_458 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_83 ec99905_5177_1_182 (ec99905_5177_1_458 e) (ec99905_5177_1_714 e)

private theorem ec99905_5177_1_718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_55 (ec99905_5177_1_311 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_55 (ec99905_5177_1_308 e) (ec99905_5177_1_311 e) (ec99905_5177_1_717 e)

private theorem ec99905_5177_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_37 (ec99905_5177_1_185 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_37 ec99905_5177_1_73 (ec99905_5177_1_185 e) (ec99905_5177_1_718 e)

private theorem ec99905_5177_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_168 (ec99905_5177_1_634 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_168 (ec99905_5177_1_312 e) (ec99905_5177_1_634 e) (ec99905_5177_1_716 e)

private theorem ec99905_5177_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) ec99905_5177_1_6 ec99905_5177_1_109 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_643 e ec99905_5177_1_6 (ec99905_5177_1_42 e) ec99905_5177_1_109 (ec99905_5177_1_719 e)

private theorem ec99905_5177_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_222 e) (ec99905_5177_1_98 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_413 ec99905_5177_1_336) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_647 e (ec99905_5177_1_98 e) (ec99905_5177_1_222 e) ec99905_5177_1_413 ec99905_5177_1_336 (ec99905_5177_1_649 e (ec99905_5177_1_68 e) ec99905_5177_1_407 (nat_lit 2) (ec99905_5177_1_640 e ec99905_5177_1_236 (ec99905_5177_1_68 e) (ec99905_5177_1_635 e) (ec99905_5177_1_641 e))) (ec99905_5177_1_642 e ec99905_5177_1_104 (ec99905_5177_1_222 e) (ec99905_5177_1_522 e) (ec99905_5177_1_713 e))

private theorem ec99905_5177_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_433 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_436 ec99905_5177_1_433) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_436 ec99905_5177_1_433 Bool.false Bool.true (ec99905_5177_1_617 e ec99905_5177_1_423 Bool.false (nat_lit 49) (ec99905_5177_1_626 e ec99905_5177_1_73 (ec99905_5177_1_97 e) ec99905_5177_1_245 ec99905_5177_1_305 (ec99905_5177_1_614 e ec99905_5177_1_28 ec99905_5177_1_73 ec99905_5177_1_304 (ec99905_5177_1_703 e)) (ec99905_5177_1_615 e ec99905_5177_1_102 (ec99905_5177_1_97 e) (ec99905_5177_1_528 e) (ec99905_5177_1_696 e)) (ec99905_5177_1_64 (ec99905_5177_1_70 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_5177_1_35 e)).2 (ec99905_5177_1_435 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec99905_5177_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_413 ec99905_5177_1_336) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_722 e (ec99905_5177_1_154 e)

private theorem ec99905_5177_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_616 e) (ec99905_5177_1_217 e) ec99905_5177_1_345 → @LE.le Real Real.instLE (ec99905_5177_1_231 e ec99905_5177_1_191) (ec99905_5177_1_217 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_434 ec99905_5177_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_626 e (ec99905_5177_1_231 e ec99905_5177_1_191) (ec99905_5177_1_217 e) ec99905_5177_1_434 ec99905_5177_1_345 (ec99905_5177_1_618 e (ec99905_5177_1_214 e) ec99905_5177_1_191 ec99905_5177_1_281 ec99905_5177_1_274 (ec99905_5177_1_614 e ec99905_5177_1_88 (ec99905_5177_1_214 e) ec99905_5177_1_459 (ec99905_5177_1_700 e)) (ec99905_5177_1_623 e ec99905_5177_1_182 ec99905_5177_1_268 (nat_lit 2) (ec99905_5177_1_614 e ec99905_5177_1_58 ec99905_5177_1_182 ec99905_5177_1_379 (ec99905_5177_1_702 e))))

private theorem ec99905_5177_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_308 e) (ec99905_5177_1_264 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_390 ec99905_5177_1_238) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_598 e (ec99905_5177_1_264 e) (ec99905_5177_1_308 e) ec99905_5177_1_390 ec99905_5177_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_5177_1_592 e) (ec99905_5177_1_222 e) (ec99905_5177_1_42 e) ec99905_5177_1_257 ec99905_5177_1_179 (ec99905_5177_1_591 e ec99905_5177_1_115 (ec99905_5177_1_222 e) (ec99905_5177_1_536 e) (ec99905_5177_1_686 e)) (ec99905_5177_1_591 e (nat_lit 1) (ec99905_5177_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910325200)) (ec99905_5177_1_698 e))) (ec99905_5177_1_594 e ec99905_5177_1_57 (ec99905_5177_1_308 e) (ec99905_5177_1_394 e) (ec99905_5177_1_691 e))

private theorem ec99905_5177_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_5177_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_640 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671332696153762269323583680)) (ec99905_5177_1_721 e)

private theorem ec99905_5177_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) ec99905_5177_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_249 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_642 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9671332696153762269323583680)) (ec99905_5177_1_721 e)

private theorem ec99905_5177_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_5177_1_73 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add (nat_lit 0) ec99905_5177_1_309) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_647 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_73 (nat_lit 0) ec99905_5177_1_309 (ec99905_5177_1_648 e) (ec99905_5177_1_642 e ec99905_5177_1_37 ec99905_5177_1_73 (ec99905_5177_1_185 e) (ec99905_5177_1_718 e))

private theorem ec99905_5177_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add (nat_lit 0) ec99905_5177_1_309) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_729 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_5177_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_390 ec99905_5177_1_238) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_726 e (ec99905_5177_1_548 e ec_h0)

private theorem ec99905_5177_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_457 ec99905_5177_1_525) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_457 ec99905_5177_1_525 Bool.false Bool.false (ec99905_5177_1_617 e ec99905_5177_1_452 Bool.false (nat_lit 49) (ec99905_5177_1_626 e (ec99905_5177_1_216 e) (ec99905_5177_1_101 e) ec99905_5177_1_330 ec99905_5177_1_314 (ec99905_5177_1_614 e ec99905_5177_1_138 (ec99905_5177_1_216 e) (ec99905_5177_1_552 e) (ec99905_5177_1_688 e)) (ec99905_5177_1_615 e ec99905_5177_1_118 (ec99905_5177_1_101 e) (ec99905_5177_1_542 e) (ec99905_5177_1_692 e)) (ec99905_5177_1_38 (nat_lit 0) (ec99905_5177_1_197 e) (ec99905_5177_1_68 e) (ec99905_5177_1_438 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_5177_1_52 (ec99905_5177_1_445 e) (Nat.add ec99905_5177_1_181 ec99905_5177_1_201) (ec99905_5177_1_197 e) (ec99905_5177_1_68 e) (ec99905_5177_1_60 ec99905_5177_1_14) (ec99905_5177_1_65 ec99905_5177_1_39) (ec99905_5177_1_467 e ec99905_5177_1_14 (ec99905_5177_1_197 e) (ec99905_5177_1_259 e) (ec99905_5177_1_580 e)) (ec99905_5177_1_469 e ec99905_5177_1_39 (ec99905_5177_1_68 e) (ec99905_5177_1_414 e) (ec99905_5177_1_468 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_470 e) ec99905_5177_1_181 ec99905_5177_1_201 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_470 e) (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) ec99905_5177_1_113 ec99905_5177_1_79 (ec99905_5177_1_469 e ec99905_5177_1_14 (ec99905_5177_1_197 e) (ec99905_5177_1_259 e) (ec99905_5177_1_580 e)) (ec99905_5177_1_467 e (nat_lit 1) (ec99905_5177_1_230 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_5177_1_628 e)) (ec99905_5177_1_211 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_470 e) (ec99905_5177_1_230 e) (ec99905_5177_1_68 e) ec99905_5177_1_90 ec99905_5177_1_120 (ec99905_5177_1_469 e (nat_lit 1) (ec99905_5177_1_230 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_5177_1_628 e)) (ec99905_5177_1_467 e ec99905_5177_1_39 (ec99905_5177_1_68 e) (ec99905_5177_1_414 e) (ec99905_5177_1_468 e)) (ec99905_5177_1_417 e ec_h0)))))))

private theorem ec99905_5177_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_553 e) ec99905_5177_1_389 → @LT.lt Real Real.instLT (ec99905_5177_1_312 e) (ec99905_5177_1_553 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_377 ec99905_5177_1_389) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_680 e (ec99905_5177_1_312 e) (ec99905_5177_1_553 e) ec99905_5177_1_377 ec99905_5177_1_389 (ec99905_5177_1_670 e ec99905_5177_1_168 (ec99905_5177_1_312 e) (ec99905_5177_1_634 e) (ec99905_5177_1_716 e))

private theorem ec99905_5177_1_734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_140 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_145 (ec99905_5177_1_140 e) (ec99905_5177_1_630 e) (ec99905_5177_1_720 e)

private theorem ec99905_5177_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_140 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_145 (ec99905_5177_1_140 e) (ec99905_5177_1_630 e) (ec99905_5177_1_720 e)

private theorem ec99905_5177_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_145 (ec99905_5177_1_630 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_145 (ec99905_5177_1_140 e) (ec99905_5177_1_630 e) (ec99905_5177_1_720 e)

private theorem ec99905_5177_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_5177_1_461) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_601 e ec99905_5177_1_461 Bool.false (nat_lit 49) (ec99905_5177_1_731 e ec_h0)

private theorem ec99905_5177_1_738 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_5177_1_45) (Nat.mul (nat_lit 1048576) ec99905_5177_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_655 e (nat_lit 1048576) (ec99905_5177_1_728 e)

private theorem ec99905_5177_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_5177_1_45)) (Nat.mul (nat_lit 18446744073709551616) ec99905_5177_1_255) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_649 e ec99905_5177_1_45 ec99905_5177_1_255 (nat_lit 18446744073709551616) (ec99905_5177_1_727 e)

private theorem ec99905_5177_1_740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_5177_1_45) (Nat.mul (nat_lit 70) ec99905_5177_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_655 e (nat_lit 70) (ec99905_5177_1_728 e)

private theorem ec99905_5177_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_5177_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_651 e ec99905_5177_1_507 Bool.false (nat_lit 65535999) (ec99905_5177_1_724 e)

private theorem ec99905_5177_1_742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_5177_1_322) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_651 e ec99905_5177_1_322 Bool.false (nat_lit 65535999) (ec99905_5177_1_730 e)

private theorem ec99905_5177_1_743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_5177_1_270 (ec99905_5177_1_216 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_5177_1_80 (ec99905_5177_1_475 e) (Nat.add ec99905_5177_1_388 ec99905_5177_1_380) ec99905_5177_1_270 (ec99905_5177_1_216 e) (Nat.add ec99905_5177_1_127 ec99905_5177_1_150) (ec99905_5177_1_96 ec99905_5177_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5177_1_496 e) ec99905_5177_1_73 ec99905_5177_1_200 ec99905_5177_1_127 ec99905_5177_1_150 (ec99905_5177_1_495 e ec99905_5177_1_18 ec99905_5177_1_73 ec99905_5177_1_114 (ec99905_5177_1_636 e)) (ec99905_5177_1_499 e ec99905_5177_1_182 ec99905_5177_1_133 (nat_lit 64) (ec99905_5177_1_495 e ec99905_5177_1_33 ec99905_5177_1_182 ec99905_5177_1_209 (ec99905_5177_1_586 e)))) (ec99905_5177_1_497 e ec99905_5177_1_50 (ec99905_5177_1_216 e) ec99905_5177_1_385 (ec99905_5177_1_494 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_5177_1_504 e ec99905_5177_1_388 ec99905_5177_1_380 Bool.true Bool.true (ec99905_5177_1_504 e ec99905_5177_1_159 ec99905_5177_1_293 Bool.false Bool.true (ec99905_5177_1_501 e ec99905_5177_1_136 Bool.false (nat_lit 9) (ec99905_5177_1_505 e ec99905_5177_1_73 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_123 (nat_lit 0) (ec99905_5177_1_497 e ec99905_5177_1_18 ec99905_5177_1_73 ec99905_5177_1_114 (ec99905_5177_1_636 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_5177_1_496 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_5177_1_73 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_5177_1_501 e ec99905_5177_1_265 Bool.true (nat_lit 63) (ec99905_5177_1_502 e ec99905_5177_1_193 ec99905_5177_1_77 ec99905_5177_1_151 ec99905_5177_1_126 (ec99905_5177_1_500 e ec99905_5177_1_182 ec99905_5177_1_137 (nat_lit 10) (ec99905_5177_1_497 e ec99905_5177_1_33 ec99905_5177_1_182 ec99905_5177_1_209 (ec99905_5177_1_586 e))) (ec99905_5177_1_499 e ec99905_5177_1_45 ec99905_5177_1_111 (nat_lit 7) (ec99905_5177_1_661 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_5177_1_36 ec99905_5177_1_319 (Nat.add ec99905_5177_1_112 ec99905_5177_1_89) ec99905_5177_1_193 ec99905_5177_1_77 (Nat.mul (nat_lit 10) ec99905_5177_1_91) (Nat.mul (nat_lit 7) ec99905_5177_1_51) (ec99905_5177_1_362 ec99905_5177_1_182 ec99905_5177_1_91 (nat_lit 10) (ec99905_5177_1_354 ec99905_5177_1_16 ec99905_5177_1_182 ec99905_5177_1_106 ec99905_5177_1_351)) (ec99905_5177_1_360 ec99905_5177_1_45 ec99905_5177_1_51 (nat_lit 7) (ec99905_5177_1_352 (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_5177_1_533)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_5177_1_353 ec99905_5177_1_204 ec99905_5177_1_76 ec99905_5177_1_112 ec99905_5177_1_89 (ec99905_5177_1_360 ec99905_5177_1_182 ec99905_5177_1_86 (nat_lit 100) (ec99905_5177_1_352 ec99905_5177_1_16 ec99905_5177_1_182 ec99905_5177_1_106 ec99905_5177_1_351)) (ec99905_5177_1_362 ec99905_5177_1_45 ec99905_5177_1_56 (nat_lit 70) (ec99905_5177_1_354 (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_5177_1_533)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_5177_1_504 e ec99905_5177_1_294 ec99905_5177_1_141 Bool.false Bool.true (ec99905_5177_1_501 e ec99905_5177_1_260 Bool.false (nat_lit 9) (ec99905_5177_1_505 e ec99905_5177_1_74 (ec99905_5177_1_216 e) ec99905_5177_1_129 ec99905_5177_1_148 (ec99905_5177_1_500 e ec99905_5177_1_45 ec99905_5177_1_103 (nat_lit 100000) (ec99905_5177_1_497 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_5177_1_658 e))) (ec99905_5177_1_495 e ec99905_5177_1_50 (ec99905_5177_1_216 e) ec99905_5177_1_385 (ec99905_5177_1_494 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_5177_1_59 (ec99905_5177_1_403 e) (Nat.add ec99905_5177_1_241 ec99905_5177_1_233) ec99905_5177_1_74 (ec99905_5177_1_216 e) (Nat.mul (nat_lit 100000) ec99905_5177_1_85) (ec99905_5177_1_67 ec99905_5177_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5177_1_427 e) ec99905_5177_1_45 ec99905_5177_1_85 (nat_lit 100000) (ec99905_5177_1_428 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_5177_1_589 e))) (ec99905_5177_1_429 e ec99905_5177_1_5 (ec99905_5177_1_216 e) ec99905_5177_1_110 (ec99905_5177_1_562 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5177_1_427 e) ec99905_5177_1_241 ec99905_5177_1_233 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5177_1_427 e) ec99905_5177_1_218 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_427 e) ec99905_5177_1_66 (ec99905_5177_1_61 e) ec99905_5177_1_108 ec99905_5177_1_125 (ec99905_5177_1_432 e ec99905_5177_1_45 ec99905_5177_1_87 (nat_lit 100) (ec99905_5177_1_429 e (nat_lit 1) ec99905_5177_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_5177_1_589 e))) (ec99905_5177_1_428 e ec99905_5177_1_41 (ec99905_5177_1_61 e) (ec99905_5177_1_341 e) (ec99905_5177_1_426 e)) (ec99905_5177_1_84 ec99905_5177_1_188 (ec99905_5177_1_61 e) (ec99905_5177_1_84 ec99905_5177_1_164 ec99905_5177_1_188 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_5177_1_164 ec99905_5177_1_66 ec99905_5177_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_5177_1_188 ec99905_5177_1_164 ec99905_5177_1_174)) (ec99905_5177_1_386 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_427 e) (ec99905_5177_1_95 e) (ec99905_5177_1_216 e) ec99905_5177_1_131 ec99905_5177_1_116 (ec99905_5177_1_432 e (ec99905_5177_1_61 e) ec99905_5177_1_121 (nat_lit 1000) (ec99905_5177_1_429 e ec99905_5177_1_41 (ec99905_5177_1_61 e) (ec99905_5177_1_341 e) (ec99905_5177_1_426 e))) (ec99905_5177_1_428 e ec99905_5177_1_5 (ec99905_5177_1_216 e) ec99905_5177_1_110 (ec99905_5177_1_562 e)) (ec99905_5177_1_155 e)))))) (ec99905_5177_1_501 e ec99905_5177_1_119 Bool.true (nat_lit 999551) (ec99905_5177_1_502 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 (nat_lit 0) ec99905_5177_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5177_1_496 e)) (ec99905_5177_1_661 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_5177_1_744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_197 e) ec99905_5177_1_72 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_197 e) ec99905_5177_1_72) (ec99905_5177_1_216 e) ec99905_5177_1_270 (ec99905_5177_1_38 (nat_lit 64) (ec99905_5177_1_197 e) ec99905_5177_1_45 (ec99905_5177_1_438 e ec_h0)) (ec99905_5177_1_743 e ec_h0)

private theorem ec99905_5177_1_745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) ec99905_5177_1_411 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_472 ec99905_5177_1_411) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_595 e ec99905_5177_1_472 ec99905_5177_1_411 Bool.false Bool.true (ec99905_5177_1_737 e ec_h0)

private theorem ec99905_5177_1_746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_5177_1_72 (ec99905_5177_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_5177_1_197 e) ec99905_5177_1_72 (ec99905_5177_1_744 e ec_h0)

private theorem ec99905_5177_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_5177_1_45) ec99905_5177_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_246 ec99905_5177_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_620 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec99905_5177_1_45) ec99905_5177_1_204 ec99905_5177_1_246 ec99905_5177_1_279 (ec99905_5177_1_629 e (nat_lit 69) (ec99905_5177_1_708 e)) (ec99905_5177_1_619 e ec99905_5177_1_182 ec99905_5177_1_261 (nat_lit 100) (ec99905_5177_1_615 e ec99905_5177_1_58 ec99905_5177_1_182 ec99905_5177_1_379 (ec99905_5177_1_702 e)))

private theorem ec99905_5177_1_748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_246 ec99905_5177_1_279) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_747 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1

private theorem ec99905_5177_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add (nat_lit 0) ec99905_5177_1_263) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_652 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 (nat_lit 0) ec99905_5177_1_263 (ec99905_5177_1_648 e) (ec99905_5177_1_728 e)

private theorem ec99905_5177_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add (nat_lit 0) ec99905_5177_1_263) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_749 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_5177_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (ec99905_5177_1_197 e) ec99905_5177_1_368 → @LT.lt Real Real.instLT ec99905_5177_1_72 (ec99905_5177_1_197 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_283 ec99905_5177_1_368) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_652 e ec99905_5177_1_72 (ec99905_5177_1_197 e) ec99905_5177_1_283 ec99905_5177_1_368 (ec99905_5177_1_739 e)

private theorem ec99905_5177_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_101 e) (ec99905_5177_1_97 e)) (Nat.add ec99905_5177_1_344 ec99905_5177_1_381) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_646 e (ec99905_5177_1_101 e) (ec99905_5177_1_97 e) ec99905_5177_1_344 ec99905_5177_1_381 (ec99905_5177_1_642 e ec99905_5177_1_122 (ec99905_5177_1_101 e) (ec99905_5177_1_547 e) (ec99905_5177_1_711 e)) (ec99905_5177_1_642 e ec99905_5177_1_183 (ec99905_5177_1_97 e) (ec99905_5177_1_605 e) (ec99905_5177_1_695 e))

private theorem ec99905_5177_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_410 ec99905_5177_1_447) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_595 e ec99905_5177_1_410 ec99905_5177_1_447 Bool.false Bool.false (ec99905_5177_1_601 e ec99905_5177_1_397 Bool.false (nat_lit 49) (ec99905_5177_1_598 e (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) ec99905_5177_1_247 ec99905_5177_1_228 (ec99905_5177_1_591 e ec99905_5177_1_78 (ec99905_5177_1_197 e) (ec99905_5177_1_498 e) (ec99905_5177_1_689 e)) (ec99905_5177_1_594 e ec99905_5177_1_34 (ec99905_5177_1_230 e) (ec99905_5177_1_180 e) (ec99905_5177_1_694 e)) (ec99905_5177_1_211 e))) (ec99905_5177_1_601 e ec99905_5177_1_440 Bool.false (nat_lit 49) (ec99905_5177_1_598 e (ec99905_5177_1_98 e) (ec99905_5177_1_222 e) ec99905_5177_1_326 ec99905_5177_1_262 (ec99905_5177_1_597 e (ec99905_5177_1_68 e) ec99905_5177_1_318 (nat_lit 2) (ec99905_5177_1_591 e ec99905_5177_1_153 (ec99905_5177_1_68 e) (ec99905_5177_1_581 e) (ec99905_5177_1_590 e))) (ec99905_5177_1_594 e ec99905_5177_1_115 (ec99905_5177_1_222 e) (ec99905_5177_1_536 e) (ec99905_5177_1_686 e)) (ec99905_5177_1_154 e)))

private theorem ec99905_5177_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_5177_1_140 e))) (Nat.mul (nat_lit 4) ec99905_5177_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_679 e (ec99905_5177_1_140 e) ec99905_5177_1_369 (nat_lit 4) (ec99905_5177_1_734 e)

private theorem ec99905_5177_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_419 ec99905_5177_1_240) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_595 e ec99905_5177_1_419 ec99905_5177_1_240 Bool.true Bool.true (ec99905_5177_1_599 e ec99905_5177_1_204 ec99905_5177_1_76 ec99905_5177_1_301 ec99905_5177_1_223 (ec99905_5177_1_597 e ec99905_5177_1_182 ec99905_5177_1_272 (nat_lit 100) (ec99905_5177_1_591 e ec99905_5177_1_124 ec99905_5177_1_182 (ec99905_5177_1_558 e) (ec99905_5177_1_682 e))) (ec99905_5177_1_600 e ec99905_5177_1_45 ec99905_5177_1_190 (nat_lit 70) (ec99905_5177_1_699 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec99905_5177_1_601 e ec99905_5177_1_219 Bool.true (nat_lit 922337203685477580729) (ec99905_5177_1_599 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 (nat_lit 0) ec99905_5177_1_190 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5177_1_592 e)) (ec99905_5177_1_699 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_5177_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 2417833174038440564918059007)) ec99905_5177_1_276) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_651 e ec99905_5177_1_276 Bool.true (nat_lit 2417833174038440564918059007) (ec99905_5177_1_750 e)

private theorem ec99905_5177_1_757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_538 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_420 ec99905_5177_1_538) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_624 e ec99905_5177_1_420 ec99905_5177_1_538 Bool.true Bool.false (ec99905_5177_1_748 e)

private theorem ec99905_5177_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_5177_1_231 e ec99905_5177_1_191) (ec99905_5177_1_217 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_434 ec99905_5177_1_345) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_725 e (ec99905_5177_1_615 e ec99905_5177_1_162 (ec99905_5177_1_217 e) (ec99905_5177_1_577 e) (ec99905_5177_1_681 e))

private theorem ec99905_5177_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_5177_1_164 ec99905_5177_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_250 ec99905_5177_1_213) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_622 e ec99905_5177_1_66 ec99905_5177_1_164 ec99905_5177_1_250 ec99905_5177_1_213 (ec99905_5177_1_629 e (nat_lit 100) (ec99905_5177_1_708 e)) (ec99905_5177_1_615 e (nat_lit 1) ec99905_5177_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20540676)) (ec99905_5177_1_707 e))

private theorem ec99905_5177_1_761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_165 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_134 (ec99905_5177_1_165 e) (ec99905_5177_1_625 e) (ec99905_5177_1_736 e)

private theorem ec99905_5177_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_134 (ec99905_5177_1_625 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_134 (ec99905_5177_1_165 e) (ec99905_5177_1_625 e) (ec99905_5177_1_736 e)

private theorem ec99905_5177_1_763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_250 ec99905_5177_1_213) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_759 e ec99905_5177_1_256

private theorem ec99905_5177_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_214 e) (ec99905_5177_1_186 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_444 ec99905_5177_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_622 e (ec99905_5177_1_186 e) (ec99905_5177_1_214 e) ec99905_5177_1_444 ec99905_5177_1_284 (ec99905_5177_1_618 e (ec99905_5177_1_101 e) (ec99905_5177_1_97 e) ec99905_5177_1_316 ec99905_5177_1_298 (ec99905_5177_1_614 e ec99905_5177_1_118 (ec99905_5177_1_101 e) (ec99905_5177_1_542 e) (ec99905_5177_1_692 e)) (ec99905_5177_1_614 e ec99905_5177_1_102 (ec99905_5177_1_97 e) (ec99905_5177_1_528 e) (ec99905_5177_1_696 e))) (ec99905_5177_1_615 e ec99905_5177_1_88 (ec99905_5177_1_214 e) ec99905_5177_1_459 (ec99905_5177_1_700 e))

private theorem ec99905_5177_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) ec99905_5177_1_537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_479 ec99905_5177_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_595 e ec99905_5177_1_479 ec99905_5177_1_537 Bool.true Bool.false (ec99905_5177_1_755 e)

private theorem ec99905_5177_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_331 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_310 ec99905_5177_1_331) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_645 e ec99905_5177_1_310 ec99905_5177_1_331 Bool.true Bool.false (ec99905_5177_1_756 e)

private theorem ec99905_5177_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.mul (Nat.succ (nat_lit 49849)) ec99905_5177_1_395) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_617 e ec99905_5177_1_395 Bool.false (nat_lit 49849) (ec99905_5177_1_763 e)

private theorem ec99905_5177_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_230 e) (ec99905_5177_1_197 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_367 ec99905_5177_1_361) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_647 e (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) ec99905_5177_1_367 ec99905_5177_1_361 (ec99905_5177_1_640 e ec99905_5177_1_152 (ec99905_5177_1_197 e) (ec99905_5177_1_571 e) (ec99905_5177_1_705 e)) (ec99905_5177_1_642 e ec99905_5177_1_139 (ec99905_5177_1_230 e) (ec99905_5177_1_560 e) (ec99905_5177_1_709 e))

private theorem ec99905_5177_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_367 ec99905_5177_1_361) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_768 e (ec99905_5177_1_211 e)

private theorem ec99905_5177_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_444 ec99905_5177_1_284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_764 e (ec99905_5177_1_633 e ec_h0)

private theorem ec99905_5177_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_271 e) ec99905_5177_1_382 → @LT.lt Real Real.instLT (ec99905_5177_1_156 e) (ec99905_5177_1_271 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_373 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_680 e (ec99905_5177_1_156 e) (ec99905_5177_1_271 e) ec99905_5177_1_373 ec99905_5177_1_382 (ec99905_5177_1_754 e)

private theorem ec99905_5177_1_772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_68 e) ec99905_5177_1_62) (Nat.add ec99905_5177_1_409 ec99905_5177_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_646 e (ec99905_5177_1_68 e) ec99905_5177_1_62 ec99905_5177_1_409 ec99905_5177_1_273 (ec99905_5177_1_683 e) (ec99905_5177_1_738 e)

private theorem ec99905_5177_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_5177_1_517) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_617 e ec99905_5177_1_517 Bool.false (nat_lit 49) (ec99905_5177_1_770 e ec_h0)

private theorem ec99905_5177_1_774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_431 ec99905_5177_1_503) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_595 e ec99905_5177_1_431 ec99905_5177_1_503 Bool.false Bool.false (ec99905_5177_1_601 e ec99905_5177_1_422 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5177_1_592 e) (ec99905_5177_1_230 e) (ec99905_5177_1_68 e) ec99905_5177_1_225 ec99905_5177_1_321 (ec99905_5177_1_591 e ec99905_5177_1_34 (ec99905_5177_1_230 e) (ec99905_5177_1_180 e) (ec99905_5177_1_694 e)) (ec99905_5177_1_666 e) (ec99905_5177_1_417 e ec_h0))) (ec99905_5177_1_601 e ec99905_5177_1_488 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5177_1_592 e) (ec99905_5177_1_158 e) (ec99905_5177_1_81 e (ec99905_5177_1_42 e)) ec99905_5177_1_306 ec99905_5177_1_415 (ec99905_5177_1_591 e ec99905_5177_1_135 (ec99905_5177_1_158 e) (ec99905_5177_1_568 e) (ec99905_5177_1_665 e)) (ec99905_5177_1_596 e (ec99905_5177_1_68 e) (ec99905_5177_1_42 e) ec99905_5177_1_321 ec99905_5177_1_187 (ec99905_5177_1_666 e) (ec99905_5177_1_594 e (nat_lit 1) (ec99905_5177_1_42 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3689348814741910325200)) (ec99905_5177_1_698 e))) ((ec99905_5177_1_105 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_5177_1_105 e).1 (ec99905_5177_1_418 e ec_h0) (ec99905_5177_1_144 e ec_h0)))))

private theorem ec99905_5177_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_269 ec99905_5177_1_292) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_624 e ec99905_5177_1_269 ec99905_5177_1_292 Bool.true Bool.false (ec99905_5177_1_617 e ec99905_5177_1_244 Bool.true (nat_lit 4985068) (ec99905_5177_1_620 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_45 (nat_lit 0) ec99905_5177_1_234 (ec99905_5177_1_621 e) (ec99905_5177_1_615 e ec99905_5177_1_17 ec99905_5177_1_45 ec99905_5177_1_205 (ec99905_5177_1_706 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_5177_1_617 e ec99905_5177_1_266 Bool.false (nat_lit 49) (ec99905_5177_1_622 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5177_1_73 (nat_lit 0) ec99905_5177_1_243 (ec99905_5177_1_621 e) (ec99905_5177_1_615 e ec99905_5177_1_28 ec99905_5177_1_73 ec99905_5177_1_304 (ec99905_5177_1_703 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))

private theorem ec99905_5177_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 131070999)) ec99905_5177_1_484) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_651 e ec99905_5177_1_484 Bool.false (nat_lit 131070999) (ec99905_5177_1_769 e)

private theorem ec99905_5177_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_140 e) ec99905_5177_1_366 → @Eq Real (ec99905_5177_1_165 e) (ec99905_5177_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_357 ec99905_5177_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_165 e) (ec99905_5177_1_140 e) ec99905_5177_1_357 ec99905_5177_1_366 (ec99905_5177_1_761 e)

private theorem ec99905_5177_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_128 (ec99905_5177_1_607 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_128 (ec99905_5177_1_189 e) (ec99905_5177_1_607 e) (ec99905_5177_1_762 e)

private theorem ec99905_5177_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_128 (ec99905_5177_1_189 e) (ec99905_5177_1_607 e) (ec99905_5177_1_762 e)

private theorem ec99905_5177_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_189 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_128) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_128 (ec99905_5177_1_189 e) (ec99905_5177_1_607 e) (ec99905_5177_1_762 e)

private theorem ec99905_5177_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) ec99905_5177_1_544 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_554 ec99905_5177_1_544) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_595 e ec99905_5177_1_554 ec99905_5177_1_544 Bool.false Bool.true (ec99905_5177_1_774 e ec_h0)

private theorem ec99905_5177_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_564 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_518 ec99905_5177_1_564) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_518 ec99905_5177_1_564 Bool.false Bool.false (ec99905_5177_1_773 e ec_h0)

private theorem ec99905_5177_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_214 e) ec99905_5177_1_196) (Nat.add ec99905_5177_1_374 ec99905_5177_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_646 e (ec99905_5177_1_214 e) ec99905_5177_1_196 ec99905_5177_1_374 ec99905_5177_1_335 (ec99905_5177_1_642 e ec99905_5177_1_167 (ec99905_5177_1_214 e) (ec99905_5177_1_582 e) (ec99905_5177_1_701 e)) (ec99905_5177_1_653 e ec99905_5177_1_182 ec99905_5177_1_327 (nat_lit 4) (ec99905_5177_1_642 e ec99905_5177_1_83 ec99905_5177_1_182 (ec99905_5177_1_458 e) (ec99905_5177_1_714 e)))

private theorem ec99905_5177_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec99905_5177_1_189 e))) (Nat.mul (nat_lit 16) ec99905_5177_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_679 e (ec99905_5177_1_189 e) ec99905_5177_1_349 (nat_lit 16) (ec99905_5177_1_779 e)

private theorem ec99905_5177_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_5177_1_189 e)) (Nat.mul (nat_lit 4) ec99905_5177_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_674 e (ec99905_5177_1_189 e) ec99905_5177_1_350 (nat_lit 4) (ec99905_5177_1_780 e)

private theorem ec99905_5177_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_323 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_107 (ec99905_5177_1_323 e) (ec99905_5177_1_583 e) (ec99905_5177_1_778 e)

private theorem ec99905_5177_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_107 (ec99905_5177_1_583 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_107 (ec99905_5177_1_323 e) (ec99905_5177_1_583 e) (ec99905_5177_1_778 e)

private theorem ec99905_5177_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_323 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_107) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_107 (ec99905_5177_1_323 e) (ec99905_5177_1_583 e) (ec99905_5177_1_778 e)

private theorem ec99905_5177_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_271 e) ec99905_5177_1_382 → @LT.lt Real Real.instLT (ec99905_5177_1_224 e) (ec99905_5177_1_271 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_355 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_680 e (ec99905_5177_1_224 e) (ec99905_5177_1_271 e) ec99905_5177_1_355 ec99905_5177_1_382 (ec99905_5177_1_784 e)

private theorem ec99905_5177_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_221 e) ec99905_5177_1_358 → @Eq Real (ec99905_5177_1_323 e) (ec99905_5177_1_221 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_339 ec99905_5177_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_323 e) (ec99905_5177_1_221 e) ec99905_5177_1_339 ec99905_5177_1_358 (ec99905_5177_1_788 e)

private theorem ec99905_5177_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_192 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_82 (ec99905_5177_1_192 e) (ec99905_5177_1_576 e) (ec99905_5177_1_787 e)

private theorem ec99905_5177_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_82 (ec99905_5177_1_192 e) (ec99905_5177_1_576 e) (ec99905_5177_1_787 e)

private theorem ec99905_5177_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_82 (ec99905_5177_1_576 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_82 (ec99905_5177_1_192 e) (ec99905_5177_1_576 e) (ec99905_5177_1_787 e)

private theorem ec99905_5177_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_308 e)) (ec99905_5177_1_253 ec99905_5177_1_55) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (Nat.add (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (Nat.mul (Nat.succ n) (Nat.add (ec99905_5177_1_253 ec99905_5177_1_55) (Nat.add ec99905_5177_1_374 ec99905_5177_1_335))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) Bool.true → @LT.lt Real Real.instLT (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) (Nat.add ec99905_5177_1_374 ec99905_5177_1_335) (ec99905_5177_1_253 ec99905_5177_1_55) (ec99905_5177_1_783 e)

private theorem ec99905_5177_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_553 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_531 e) (ec99905_5177_1_313 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_391 ec99905_5177_1_524) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_553 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_531 e) (ec99905_5177_1_313 e)) ec99905_5177_1_391 ec99905_5177_1_524 (ec99905_5177_1_670 e ec99905_5177_1_203 (ec99905_5177_1_553 e) (ec99905_5177_1_656 e) (ec99905_5177_1_704 e)) (ec99905_5177_1_676 e (ec99905_5177_1_531 e) (ec99905_5177_1_313 e) ec99905_5177_1_396 ec99905_5177_1_405 (ec99905_5177_1_672 e ec99905_5177_1_227 (ec99905_5177_1_531 e) (ec99905_5177_1_662 e) (ec99905_5177_1_693 e)) (ec99905_5177_1_672 e ec99905_5177_1_235 (ec99905_5177_1_313 e) (ec99905_5177_1_667 e) (ec99905_5177_1_669 e)))

private theorem ec99905_5177_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_192 e)) (ec99905_5177_1_251 ec99905_5177_1_82) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 416) ec99905_5177_1_248 (Nat.add (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) (Nat.mul (Nat.succ n) (Nat.add (ec99905_5177_1_251 ec99905_5177_1_82) ec99905_5177_1_358)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) s → @LE.le Real Real.instLE (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) ec99905_5177_1_358 (ec99905_5177_1_251 ec99905_5177_1_82) (ec99905_5177_1_785 e)

private theorem ec99905_5177_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_474 ec99905_5177_1_561) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_474 ec99905_5177_1_561 Bool.false Bool.false (ec99905_5177_1_617 e ec99905_5177_1_471 Bool.false (nat_lit 49) (ec99905_5177_1_622 e (ec99905_5177_1_95 e) (ec99905_5177_1_216 e) ec99905_5177_1_346 ec99905_5177_1_325 (ec99905_5177_1_623 e (ec99905_5177_1_61 e) ec99905_5177_1_332 (nat_lit 1000) (ec99905_5177_1_614 e ec99905_5177_1_147 (ec99905_5177_1_61 e) (ec99905_5177_1_569 e) (ec99905_5177_1_685 e))) (ec99905_5177_1_615 e ec99905_5177_1_138 (ec99905_5177_1_216 e) (ec99905_5177_1_552 e) (ec99905_5177_1_688 e)) (ec99905_5177_1_155 e))) (ec99905_5177_1_624 e ec99905_5177_1_481 ec99905_5177_1_480 Bool.false Bool.false (ec99905_5177_1_617 e ec99905_5177_1_476 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5177_1_616 e) (ec99905_5177_1_217 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_5177_1_61 e)) ec99905_5177_1_347 ec99905_5177_1_343 (ec99905_5177_1_614 e ec99905_5177_1_162 (ec99905_5177_1_217 e) (ec99905_5177_1_577 e) (ec99905_5177_1_681 e)) (ec99905_5177_1_619 e (ec99905_5177_1_61 e) ec99905_5177_1_340 (nat_lit 3) (ec99905_5177_1_687 e)) (ec99905_5177_1_69 e ec99905_5177_1_30 ((by decide +kernel))).2.2.1)) (ec99905_5177_1_617 e ec99905_5177_1_477 Bool.false (nat_lit 49849) (ec99905_5177_1_626 e ec99905_5177_1_188 (ec99905_5177_1_61 e) ec99905_5177_1_359 ec99905_5177_1_340 (ec99905_5177_1_614 e ec99905_5177_1_176 ec99905_5177_1_188 (ec99905_5177_1_587 e) (ec99905_5177_1_613 e)) (ec99905_5177_1_687 e) (ec99905_5177_1_386 e ec_h0))))

private theorem ec99905_5177_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_192 e)) (Nat.mul (nat_lit 2) ec99905_5177_1_324) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_674 e (ec99905_5177_1_192 e) ec99905_5177_1_324 (nat_lit 2) (ec99905_5177_1_792 e)

private theorem ec99905_5177_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_5177_1_312 e) (ec99905_5177_1_553 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_377 ec99905_5177_1_389) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_733 e (ec99905_5177_1_672 e ec99905_5177_1_203 (ec99905_5177_1_553 e) (ec99905_5177_1_656 e) (ec99905_5177_1_704 e))

private theorem ec99905_5177_1_800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_197 e) ec99905_5177_1_62) (Nat.add ec99905_5177_1_368 ec99905_5177_1_273) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_646 e (ec99905_5177_1_197 e) ec99905_5177_1_62 ec99905_5177_1_368 ec99905_5177_1_273 (ec99905_5177_1_710 e) (ec99905_5177_1_738 e)

private theorem ec99905_5177_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_5177_1_72 (ec99905_5177_1_197 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_283 ec99905_5177_1_368) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_751 e (ec99905_5177_1_710 e)

private theorem ec99905_5177_1_802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_372 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_54 (ec99905_5177_1_372 e) (ec99905_5177_1_556 e) (ec99905_5177_1_793 e)

private theorem ec99905_5177_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_54 (ec99905_5177_1_372 e) (ec99905_5177_1_556 e) (ec99905_5177_1_793 e)

private theorem ec99905_5177_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_54 (ec99905_5177_1_556 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_54 (ec99905_5177_1_372 e) (ec99905_5177_1_556 e) (ec99905_5177_1_793 e)

private theorem ec99905_5177_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_214 e) (ec99905_5177_1_186 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_375 ec99905_5177_1_487) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5177_1_644 e) (ec99905_5177_1_214 e) (ec99905_5177_1_186 e) ec99905_5177_1_375 ec99905_5177_1_487 (ec99905_5177_1_640 e ec99905_5177_1_167 (ec99905_5177_1_214 e) (ec99905_5177_1_582 e) (ec99905_5177_1_701 e)) (ec99905_5177_1_752 e)

private theorem ec99905_5177_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_375 ec99905_5177_1_487) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_805 e (ec99905_5177_1_633 e ec_h0)

private theorem ec99905_5177_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_604 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_585 ec99905_5177_1_604) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_585 ec99905_5177_1_604 Bool.false Bool.false (ec99905_5177_1_797 e ec_h0)

private theorem ec99905_5177_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_222 e) (ec99905_5177_1_42 e))) (Nat.add ec99905_5177_1_334 ec99905_5177_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_5177_1_644 e) (ec99905_5177_1_222 e) (ec99905_5177_1_42 e) ec99905_5177_1_334 ec99905_5177_1_282 (ec99905_5177_1_640 e ec99905_5177_1_104 (ec99905_5177_1_222 e) (ec99905_5177_1_522 e) (ec99905_5177_1_713 e)) (ec99905_5177_1_640 e ec99905_5177_1_6 (ec99905_5177_1_42 e) ec99905_5177_1_109 (ec99905_5177_1_719 e))

private theorem ec99905_5177_1_809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_192 e)) ec99905_5177_1_338 → @Eq Real (ec99905_5177_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_192 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_315 ec99905_5177_1_338) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_192 e)) ec99905_5177_1_315 ec99905_5177_1_338 (ec99905_5177_1_802 e)

private theorem ec99905_5177_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_5177_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_651 e ec99905_5177_1_545 Bool.false (nat_lit 65535999) (ec99905_5177_1_806 e ec_h0)

private theorem ec99905_5177_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_296 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_27 (ec99905_5177_1_296 e) (ec99905_5177_1_535 e) (ec99905_5177_1_804 e)

private theorem ec99905_5177_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_296 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 ec99905_5177_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e ec99905_5177_1_27 (ec99905_5177_1_296 e) (ec99905_5177_1_535 e) (ec99905_5177_1_804 e)

private theorem ec99905_5177_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_27 (ec99905_5177_1_535 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_27 (ec99905_5177_1_296 e) (ec99905_5177_1_535 e) (ec99905_5177_1_804 e)

private theorem ec99905_5177_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_312 e) (ec99905_5177_1_271 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_384 ec99905_5177_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5177_1_673 e) (ec99905_5177_1_271 e) (ec99905_5177_1_312 e) ec99905_5177_1_384 ec99905_5177_1_371 (ec99905_5177_1_670 e ec99905_5177_1_178 (ec99905_5177_1_271 e) (ec99905_5177_1_639 e) (ec99905_5177_1_712 e)) (ec99905_5177_1_672 e ec99905_5177_1_168 (ec99905_5177_1_312 e) (ec99905_5177_1_634 e) (ec99905_5177_1_716 e))

private theorem ec99905_5177_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_384 ec99905_5177_1_371) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_814 e (ec99905_5177_1_288 e).2

private theorem ec99905_5177_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_226 ec99905_5177_1_242) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_599 e ec99905_5177_1_72 (ec99905_5177_1_197 e) ec99905_5177_1_226 ec99905_5177_1_242 (ec99905_5177_1_597 e ec99905_5177_1_45 ec99905_5177_1_195 (nat_lit 18446744073709551616) (ec99905_5177_1_591 e ec99905_5177_1_19 ec99905_5177_1_45 (ec99905_5177_1_94 e) (ec99905_5177_1_697 e))) (ec99905_5177_1_594 e ec99905_5177_1_78 (ec99905_5177_1_197 e) (ec99905_5177_1_498 e) (ec99905_5177_1_689 e)) (ec99905_5177_1_746 e ec_h0)

private theorem ec99905_5177_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_644 e) (ec99905_5177_1_308 e) ec99905_5177_1_317 → @Eq Real (ec99905_5177_1_308 e) (ec99905_5177_1_264 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_449 ec99905_5177_1_317) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_647 e (ec99905_5177_1_264 e) (ec99905_5177_1_308 e) ec99905_5177_1_449 ec99905_5177_1_317 (ec99905_5177_1_808 e)

private theorem ec99905_5177_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_5177_1_402) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_601 e ec99905_5177_1_402 Bool.true (nat_lit 49) (ec99905_5177_1_816 e ec_h0)

private theorem ec99905_5177_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_473 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_546 ec99905_5177_1_473) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_546 ec99905_5177_1_473 Bool.false Bool.true (ec99905_5177_1_810 e ec_h0)

private theorem ec99905_5177_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_526 ec99905_5177_1_512) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_645 e ec99905_5177_1_526 ec99905_5177_1_512 Bool.false Bool.false (ec99905_5177_1_651 e ec99905_5177_1_520 Bool.false (nat_lit 65535) (ec99905_5177_1_647 e (ec99905_5177_1_95 e) (ec99905_5177_1_216 e) ec99905_5177_1_408 ec99905_5177_1_393 (ec99905_5177_1_649 e (ec99905_5177_1_61 e) ec99905_5177_1_398 (nat_lit 1000) (ec99905_5177_1_640 e ec99905_5177_1_229 (ec99905_5177_1_61 e) (ec99905_5177_1_631 e) (ec99905_5177_1_684 e))) (ec99905_5177_1_642 e ec99905_5177_1_198 (ec99905_5177_1_216 e) (ec99905_5177_1_611 e) (ec99905_5177_1_690 e)) (ec99905_5177_1_155 e))) (ec99905_5177_1_741 e)

private theorem ec99905_5177_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_430 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 ec99905_5177_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e ec99905_5177_1_7 (ec99905_5177_1_430 e) (ec99905_5177_1_406 e) (ec99905_5177_1_813 e)

private theorem ec99905_5177_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e) ec99905_5177_1_7 (ec99905_5177_1_406 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_671 e ec99905_5177_1_7 (ec99905_5177_1_430 e) (ec99905_5177_1_406 e) (ec99905_5177_1_813 e)

private theorem ec99905_5177_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_323 e) ec99905_5177_1_337 → @Eq Real (ec99905_5177_1_296 e) (ec99905_5177_1_323 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_302 ec99905_5177_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_296 e) (ec99905_5177_1_323 e) ec99905_5177_1_302 ec99905_5177_1_337 (ec99905_5177_1_812 e)

private theorem ec99905_5177_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_509 Bool.false (nat_lit 3) (ec99905_5177_1_815 e)

private theorem ec99905_5177_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_5177_1_73 (ec99905_5177_1_42 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_303 ec99905_5177_1_275) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_650 e ec99905_5177_1_73 (ec99905_5177_1_42 e) ec99905_5177_1_303 ec99905_5177_1_275 (ec99905_5177_1_640 e ec99905_5177_1_37 ec99905_5177_1_73 (ec99905_5177_1_185 e) (ec99905_5177_1_718 e)) (ec99905_5177_1_642 e ec99905_5177_1_6 (ec99905_5177_1_42 e) ec99905_5177_1_109 (ec99905_5177_1_719 e))

private theorem ec99905_5177_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_303 ec99905_5177_1_275) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_826 e (ec99905_5177_1_64 (ec99905_5177_1_4 e) (ec99905_5177_1_25 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec99905_5177_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_5177_1_204 ec99905_5177_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_333 ec99905_5177_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_652 e ec99905_5177_1_204 ec99905_5177_1_76 ec99905_5177_1_333 ec99905_5177_1_280 (ec99905_5177_1_649 e ec99905_5177_1_182 ec99905_5177_1_329 (nat_lit 100) (ec99905_5177_1_640 e ec99905_5177_1_83 ec99905_5177_1_182 (ec99905_5177_1_458 e) (ec99905_5177_1_714 e))) (ec99905_5177_1_740 e)

private theorem ec99905_5177_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_333 ec99905_5177_1_280) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_828 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_5177_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_5177_1_437) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_651 e ec99905_5177_1_437 Bool.false (nat_lit 65535999) (ec99905_5177_1_827 e ec_h0)

private theorem ec99905_5177_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (ec99905_5177_1_387 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5177_1_248 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_672 e (nat_lit 1) (ec99905_5177_1_387 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 416)) (ec99905_5177_1_822 e)

private theorem ec99905_5177_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_5177_1_387 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5177_1_248 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_670 e (nat_lit 1) (ec99905_5177_1_387 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 416)) (ec99905_5177_1_822 e)

private theorem ec99905_5177_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_513 ec99905_5177_1_489) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_513 ec99905_5177_1_489 Bool.false Bool.false (ec99905_5177_1_825 e)

private theorem ec99905_5177_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_446 ec99905_5177_1_412) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_624 e ec99905_5177_1_446 ec99905_5177_1_412 Bool.false Bool.false (ec99905_5177_1_617 e ec99905_5177_1_441 Bool.false (nat_lit 49849) (ec99905_5177_1_622 e ec99905_5177_1_164 ec99905_5177_1_188 ec99905_5177_1_220 ec99905_5177_1_356 (ec99905_5177_1_614 e (nat_lit 1) ec99905_5177_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20540676)) (ec99905_5177_1_707 e)) (ec99905_5177_1_615 e ec99905_5177_1_176 ec99905_5177_1_188 (ec99905_5177_1_587 e) (ec99905_5177_1_613 e)) ec99905_5177_1_174)) (ec99905_5177_1_767 e)

private theorem ec99905_5177_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_5177_1_156 e) (ec99905_5177_1_271 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_373 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_771 e (ec99905_5177_1_715 e)

private theorem ec99905_5177_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 2621439)) ec99905_5177_1_450) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_651 e ec99905_5177_1_450 Bool.true (nat_lit 2621439) (ec99905_5177_1_829 e)

private theorem ec99905_5177_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_541 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_443 ec99905_5177_1_541) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_443 ec99905_5177_1_541 Bool.false Bool.true (ec99905_5177_1_830 e ec_h0)

private theorem ec99905_5177_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_5177_1_101 e)) (ec99905_5177_1_81 e ec99905_5177_1_62) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_363 ec99905_5177_1_483) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_652 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_5177_1_101 e)) (ec99905_5177_1_81 e ec99905_5177_1_62) ec99905_5177_1_363 ec99905_5177_1_483 (ec99905_5177_1_649 e (ec99905_5177_1_101 e) ec99905_5177_1_348 (nat_lit 65536) (ec99905_5177_1_640 e ec99905_5177_1_122 (ec99905_5177_1_101 e) (ec99905_5177_1_547 e) (ec99905_5177_1_711 e))) (ec99905_5177_1_772 e)

private theorem ec99905_5177_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_363 ec99905_5177_1_483) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_839 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_5177_1_68 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_230 e) (ec99905_5177_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_197 e) (ec99905_5177_1_230 e) (ec99905_5177_1_130 e) (ec99905_5177_1_448 e)) (ec99905_5177_1_417 e ec_h0)))

private theorem ec99905_5177_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_454 ec99905_5177_1_490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_645 e ec99905_5177_1_454 ec99905_5177_1_490 Bool.true Bool.false (ec99905_5177_1_837 e)

private theorem ec99905_5177_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_372 e) ec99905_5177_1_320 → @Eq Real (ec99905_5177_1_387 e) (ec99905_5177_1_372 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_258 ec99905_5177_1_320) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_387 e) (ec99905_5177_1_372 e) ec99905_5177_1_258 ec99905_5177_1_320 (ec99905_5177_1_832 e)

private theorem ec99905_5177_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (ec99905_5177_1_430 e) ec99905_5177_1_286 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_387 e) (ec99905_5177_1_430 e)) (Nat.add ec99905_5177_1_267 ec99905_5177_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_676 e (ec99905_5177_1_387 e) (ec99905_5177_1_430 e) ec99905_5177_1_267 ec99905_5177_1_286 (ec99905_5177_1_831 e)

private theorem ec99905_5177_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_5177_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_197 e) ec99905_5177_1_62) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_401 ec99905_5177_1_463) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_652 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_5177_1_216 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_197 e) ec99905_5177_1_62) ec99905_5177_1_401 ec99905_5177_1_463 (ec99905_5177_1_649 e (ec99905_5177_1_216 e) ec99905_5177_1_392 (nat_lit 65536) (ec99905_5177_1_640 e ec99905_5177_1_198 (ec99905_5177_1_216 e) (ec99905_5177_1_611 e) (ec99905_5177_1_690 e))) (ec99905_5177_1_800 e)

private theorem ec99905_5177_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_401 ec99905_5177_1_463) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_844 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_5177_1_197 e)).2.1 (ec99905_5177_1_130 e))

private theorem ec99905_5177_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 999)) ec99905_5177_1_540) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_651 e ec99905_5177_1_540 Bool.true (nat_lit 999) (ec99905_5177_1_840 e ec_h0)

private theorem ec99905_5177_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_313 e) (ec99905_5177_1_296 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_404 ec99905_5177_1_299) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_313 e) (ec99905_5177_1_296 e) ec99905_5177_1_404 ec99905_5177_1_299 (ec99905_5177_1_670 e ec99905_5177_1_235 (ec99905_5177_1_313 e) (ec99905_5177_1_667 e) (ec99905_5177_1_669 e)) (ec99905_5177_1_811 e)

private theorem ec99905_5177_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_404 ec99905_5177_1_299) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_847 e (ec99905_5177_1_215 e).2.2.1

private theorem ec99905_5177_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_453 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_543 ec99905_5177_1_453) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_543 ec99905_5177_1_453 Bool.true Bool.true (ec99905_5177_1_846 e ec_h0)

private theorem ec99905_5177_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_486) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_486 Bool.false (nat_lit 3) (ec99905_5177_1_848 e)

private theorem ec99905_5177_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_310 ec99905_5177_1_331) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_766 e (ec99905_5177_1_742 e)

private theorem ec99905_5177_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_436 ec99905_5177_1_433) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_723 e ec_h0 (ec99905_5177_1_775 e)

private theorem ec99905_5177_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_5177_1_224 e) (ec99905_5177_1_271 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_355 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_789 e (ec99905_5177_1_715 e)

private theorem ec99905_5177_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_165 e) (ec99905_5177_1_140 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_357 ec99905_5177_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_777 e (ec99905_5177_1_735 e)

private theorem ec99905_5177_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_357 ec99905_5177_1_366) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_854 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5177_1_140 e)).2

private theorem ec99905_5177_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_479 ec99905_5177_1_537) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_765 e (ec99905_5177_1_753 e)

private theorem ec99905_5177_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_565 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_539 ec99905_5177_1_565) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_539 ec99905_5177_1_565 Bool.true Bool.true (ec99905_5177_1_852 e ec_h0)

private theorem ec99905_5177_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) ec99905_5177_1_606 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_574 ec99905_5177_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_595 e ec99905_5177_1_574 ec99905_5177_1_606 Bool.true Bool.true (ec99905_5177_1_856 e)

private theorem ec99905_5177_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_485) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_485 Bool.false (nat_lit 3) (ec99905_5177_1_855 e)

private theorem ec99905_5177_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (Nat.add (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (Nat.mul (Nat.succ n) (Nat.add (ec99905_5177_1_253 ec99905_5177_1_55) (Nat.add ec99905_5177_1_374 ec99905_5177_1_335))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) Bool.true → @LT.lt Real Real.instLT (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_794 e (ec99905_5177_1_640 e ec99905_5177_1_55 (ec99905_5177_1_308 e) (ec99905_5177_1_311 e) (ec99905_5177_1_717 e))

private theorem ec99905_5177_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (Nat.add (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec99905_5177_1_253 ec99905_5177_1_55) (Nat.add ec99905_5177_1_374 ec99905_5177_1_335))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) Bool.true → @LT.lt Real Real.instLT (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_860 e (nat_lit 65535999)

private theorem ec99905_5177_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9671332696153762269323583680) ec99905_5177_1_249 (ec99905_5177_1_637 e)) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) Bool.true → @LT.lt Real Real.instLT (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_861 e ((by decide +kernel))

private theorem ec99905_5177_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_566 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_491 ec99905_5177_1_566) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_491 ec99905_5177_1_566 Bool.false Bool.false (ec99905_5177_1_859 e)

private theorem ec99905_5177_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_308 e) (ec99905_5177_1_264 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_449 ec99905_5177_1_317) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_817 e (ec99905_5177_1_642 e ec99905_5177_1_55 (ec99905_5177_1_308 e) (ec99905_5177_1_311 e) (ec99905_5177_1_717 e))

private theorem ec99905_5177_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_449 ec99905_5177_1_317) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_864 e (ec99905_5177_1_548 e ec_h0)

private theorem ec99905_5177_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_5177_1_523) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_651 e ec99905_5177_1_523 Bool.false (nat_lit 65535999) (ec99905_5177_1_865 e ec_h0)

private theorem ec99905_5177_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_283 ec99905_5177_1_368) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_801 e (ec99905_5177_1_746 e ec_h0)

private theorem ec99905_5177_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.mul (Nat.succ (nat_lit 131070998)) ec99905_5177_1_462) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_651 e ec99905_5177_1_462 Bool.true (nat_lit 131070998) (ec99905_5177_1_867 e ec_h0)

private theorem ec99905_5177_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_472 ec99905_5177_1_411) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_745 e ec_h0 (ec99905_5177_1_818 e ec_h0)

private theorem ec99905_5177_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_323 e) (ec99905_5177_1_221 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_339 ec99905_5177_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_790 e (ec99905_5177_1_785 e)

private theorem ec99905_5177_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_339 ec99905_5177_1_358) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_870 e (ec99905_5177_1_93 e (ec99905_5177_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_5177_1_70 e)) (ec99905_5177_1_323 e) (ec99905_5177_1_221 e) (ec99905_5177_1_328 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_5177_1_68 e) (nat_lit 4) (ec99905_5177_1_70 e) (ec99905_5177_1_189 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_5177_1_189 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_5177_1_194 e) (ec99905_5177_1_70 e) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_5177_1_63 (ec99905_5177_1_70 e) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_5177_1_29))))

private theorem ec99905_5177_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_478) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_478 Bool.false (nat_lit 3) (ec99905_5177_1_871 e)

private theorem ec99905_5177_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_420 ec99905_5177_1_538) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_757 e (ec99905_5177_1_835 e)

private theorem ec99905_5177_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 416) ec99905_5177_1_248 (Nat.add (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) (Nat.mul (Nat.succ n) (Nat.add (ec99905_5177_1_251 ec99905_5177_1_82) ec99905_5177_1_358)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) s → @LE.le Real Real.instLE (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_796 e (ec99905_5177_1_791 e)

private theorem ec99905_5177_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 416) ec99905_5177_1_248 (Nat.add (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) (Nat.mul (Nat.succ (nat_lit 7)) (Nat.add (ec99905_5177_1_251 ec99905_5177_1_82) ec99905_5177_1_358)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) s → @LE.le Real Real.instLE (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_875 e (nat_lit 7)

private theorem ec99905_5177_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) s → @LE.le Real Real.instLE (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_876 e ((by decide +kernel))

private theorem ec99905_5177_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 416) ec99905_5177_1_248 (ec99905_5177_1_668 e)) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) Bool.true → @LE.le Real Real.instLE (ec99905_5177_1_221 e) (ec99905_5177_1_192 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_877 e Bool.true

private theorem ec99905_5177_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_563 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_482 ec99905_5177_1_563) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_482 ec99905_5177_1_563 Bool.false Bool.true (ec99905_5177_1_872 e)

private theorem ec99905_5177_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_296 e) (ec99905_5177_1_323 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_302 ec99905_5177_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_824 e (ec99905_5177_1_786 e)

private theorem ec99905_5177_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_454 ec99905_5177_1_490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_841 e (ec99905_5177_1_776 e)

private theorem ec99905_5177_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_302 ec99905_5177_1_337) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_882 e (ec99905_5177_1_93 e (ec99905_5177_1_172 e) (ec99905_5177_1_194 e) (ec99905_5177_1_296 e) (ec99905_5177_1_323 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_5177_1_132 e (ec99905_5177_1_172 e)) (ec99905_5177_1_296 e) (ec99905_5177_1_370 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_5177_1_68 e) (ec99905_5177_1_172 e) (ec99905_5177_1_184 e) (ec99905_5177_1_285 e) (ec99905_5177_1_370 e) (ec99905_5177_1_92 e) (ec99905_5177_1_177 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_5177_1_68 e) ec99905_5177_1_45 (ec99905_5177_1_285 e) (ec99905_5177_1_285 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_5177_1_285 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_5177_1_172 e) (ec99905_5177_1_68 e) (ec99905_5177_1_285 e) (ec99905_5177_1_184 e) (ec99905_5177_1_370 e) (ec99905_5177_1_177 e) (ec99905_5177_1_92 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_5177_1_68 e) (ec99905_5177_1_285 e) ec99905_5177_1_45 (ec99905_5177_1_285 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_5177_1_285 e))))) (ec99905_5177_1_328 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_5177_1_29 (ec99905_5177_1_35 e)))

private theorem ec99905_5177_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5177_1_192 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_315 ec99905_5177_1_338) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_809 e (ec99905_5177_1_798 e)

private theorem ec99905_5177_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_315 ec99905_5177_1_338) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_885 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_5177_1_372 e) (ec99905_5177_1_192 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_5177_1_166 (ec99905_5177_1_192 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))))

private theorem ec99905_5177_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_573 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_559 ec99905_5177_1_573) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_645 e ec99905_5177_1_559 ec99905_5177_1_573 Bool.true Bool.false (ec99905_5177_1_883 e)

private theorem ec99905_5177_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_451) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_451 Bool.false (nat_lit 3) (ec99905_5177_1_884 e)

private theorem ec99905_5177_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_456) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_456 Bool.false (nat_lit 3) (ec99905_5177_1_886 e)

private theorem ec99905_5177_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_519 ec99905_5177_1_527) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_519 ec99905_5177_1_527 Bool.false Bool.false (ec99905_5177_1_651 e ec99905_5177_1_516 Bool.false (nat_lit 65535999) (ec99905_5177_1_650 e (ec99905_5177_1_97 e) (ec99905_5177_1_61 e) ec99905_5177_1_383 ec99905_5177_1_399 (ec99905_5177_1_640 e ec99905_5177_1_183 (ec99905_5177_1_97 e) (ec99905_5177_1_605 e) (ec99905_5177_1_695 e)) (ec99905_5177_1_642 e ec99905_5177_1_229 (ec99905_5177_1_61 e) (ec99905_5177_1_631 e) (ec99905_5177_1_684 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_5177_1_70 e) (ec99905_5177_1_46 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_5177_1_35 e) (ec99905_5177_1_10 e) (ec99905_5177_1_26 e ec_h0).2) (ec99905_5177_1_435 e ec_h0)))) (ec99905_5177_1_866 e ec_h0)

private theorem ec99905_5177_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_465 ec99905_5177_1_460) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_465 ec99905_5177_1_460 Bool.false Bool.false (ec99905_5177_1_889 e)

private theorem ec99905_5177_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_578 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_575 ec99905_5177_1_578) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_575 ec99905_5177_1_578 Bool.false Bool.true (ec99905_5177_1_890 e ec_h0)

private theorem ec99905_5177_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_387 e) (ec99905_5177_1_372 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_258 ec99905_5177_1_320) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_842 e (ec99905_5177_1_803 e)

private theorem ec99905_5177_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_258 ec99905_5177_1_320) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_893 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5177_1_372 e)).2

private theorem ec99905_5177_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_5177_1_439) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_678 e ec99905_5177_1_439 Bool.false (nat_lit 3) (ec99905_5177_1_894 e)

private theorem ec99905_5177_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5177_1_673 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_387 e) (ec99905_5177_1_430 e)) (Nat.add ec99905_5177_1_267 ec99905_5177_1_286) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_843 e (ec99905_5177_1_821 e)

private theorem ec99905_5177_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_442 ec99905_5177_1_551) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_442 ec99905_5177_1_551 Bool.false Bool.false (ec99905_5177_1_895 e)

private theorem ec99905_5177_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_443 ec99905_5177_1_541) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_838 e ec_h0 (ec99905_5177_1_845 e)

private theorem ec99905_5177_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_554 ec99905_5177_1_544) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_781 e ec_h0 (ec99905_5177_1_869 e ec_h0)

private theorem ec99905_5177_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_513 ec99905_5177_1_489) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_834 e (ec99905_5177_1_850 e)

private theorem ec99905_5177_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_543 ec99905_5177_1_453) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_849 e ec_h0 (ec99905_5177_1_851 e)

private theorem ec99905_5177_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5177_1_531 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_387 e) (ec99905_5177_1_430 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_400 ec99905_5177_1_425) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_675 e (ec99905_5177_1_531 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5177_1_387 e) (ec99905_5177_1_430 e)) ec99905_5177_1_400 ec99905_5177_1_425 (ec99905_5177_1_670 e ec99905_5177_1_227 (ec99905_5177_1_531 e) (ec99905_5177_1_662 e) (ec99905_5177_1_693 e)) (ec99905_5177_1_896 e)

private theorem ec99905_5177_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_632 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_572 ec99905_5177_1_632) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_572 ec99905_5177_1_632 Bool.true Bool.true (ec99905_5177_1_901 e ec_h0)

private theorem ec99905_5177_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_546 ec99905_5177_1_473) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_819 e ec_h0 (ec99905_5177_1_868 e ec_h0)

private theorem ec99905_5177_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_514 ec99905_5177_1_570) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_514 ec99905_5177_1_570 Bool.false Bool.true (ec99905_5177_1_651 e ec99905_5177_1_510 Bool.false (nat_lit 131070999) (ec99905_5177_1_650 e (ec99905_5177_1_230 e) (ec99905_5177_1_68 e) ec99905_5177_1_365 ec99905_5177_1_409 (ec99905_5177_1_640 e ec99905_5177_1_139 (ec99905_5177_1_230 e) (ec99905_5177_1_560 e) (ec99905_5177_1_709 e)) (ec99905_5177_1_683 e) (ec99905_5177_1_417 e ec_h0))) (ec99905_5177_1_898 e ec_h0)

private theorem ec99905_5177_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_638 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_608 ec99905_5177_1_638) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_608 ec99905_5177_1_638 Bool.true Bool.true (ec99905_5177_1_905 e ec_h0)

private theorem ec99905_5177_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_559 ec99905_5177_1_573) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_887 e (ec99905_5177_1_820 e)

private theorem ec99905_5177_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_539 ec99905_5177_1_565) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_857 e ec_h0 (ec99905_5177_1_874 e)

private theorem ec99905_5177_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) ec99905_5177_1_659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_616 e) (Nat.add ec99905_5177_1_610 ec99905_5177_1_659) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_624 e ec99905_5177_1_610 ec99905_5177_1_659 Bool.true Bool.false (ec99905_5177_1_908 e ec_h0)

private theorem ec99905_5177_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_592 e) (Nat.add ec99905_5177_1_574 ec99905_5177_1_606) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_858 e (ec99905_5177_1_899 e ec_h0)

private theorem ec99905_5177_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_491 ec99905_5177_1_566) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_863 e (ec99905_5177_1_900 e)

private theorem ec99905_5177_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_603 ec99905_5177_1_579) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_603 ec99905_5177_1_579 Bool.false Bool.false (ec99905_5177_1_911 e)

private theorem ec99905_5177_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_465 ec99905_5177_1_460) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_891 e (ec99905_5177_1_888 e)

private theorem ec99905_5177_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_5177_1_342 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 3689348814741910325200) ec99905_5177_1_163 (ec99905_5177_1_584 e) (Nat.add ec99905_5177_1_574 ec99905_5177_1_606) (ec99905_5177_1_342 e) (ec99905_5177_1_308 e) (Nat.add ec99905_5177_1_300 ec99905_5177_1_307) (ec99905_5177_1_170 ec99905_5177_1_57) (ec99905_5177_1_596 e (ec99905_5177_1_158 e) ec99905_5177_1_191 ec99905_5177_1_300 ec99905_5177_1_307 (ec99905_5177_1_594 e ec99905_5177_1_135 (ec99905_5177_1_158 e) (ec99905_5177_1_568 e) (ec99905_5177_1_665 e)) (ec99905_5177_1_600 e ec99905_5177_1_182 ec99905_5177_1_278 (nat_lit 2) (ec99905_5177_1_594 e ec99905_5177_1_124 ec99905_5177_1_182 (ec99905_5177_1_558 e) (ec99905_5177_1_682 e)))) (ec99905_5177_1_591 e ec99905_5177_1_57 (ec99905_5177_1_308 e) (ec99905_5177_1_394 e) (ec99905_5177_1_691 e)) (nat_lit 49) ((by decide +kernel)) (ec99905_5177_1_910 e ec_h0)

private theorem ec99905_5177_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_5177_1_291 e (ec99905_5177_1_156 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_5177_1_291 e (ec99905_5177_1_156 e)) (ec99905_5177_1_308 e) (ec99905_5177_1_342 e) (ec99905_5177_1_38 (nat_lit 2) (ec99905_5177_1_271 e) (ec99905_5177_1_140 e) (ec99905_5177_1_532 e ec_h0)) (ec99905_5177_1_914 e ec_h0)

private theorem ec99905_5177_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_5177_1_156 e) (ec99905_5177_1_271 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_289 e (ec99905_5177_1_156 e) (ec99905_5177_1_915 e ec_h0)

private theorem ec99905_5177_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_575 ec99905_5177_1_578) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_892 e ec_h0 (ec99905_5177_1_904 e ec_h0)

private theorem ec99905_5177_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_373 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_836 e (ec99905_5177_1_916 e ec_h0)

private theorem ec99905_5177_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_572 ec99905_5177_1_632) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_903 e ec_h0 (ec99905_5177_1_907 e)

private theorem ec99905_5177_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) ec99905_5177_1_663 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_645 e ec99905_5177_1_660 ec99905_5177_1_663 Bool.true Bool.true (ec99905_5177_1_919 e ec_h0)

private theorem ec99905_5177_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_442 ec99905_5177_1_551) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_897 e (ec99905_5177_1_913 e)

private theorem ec99905_5177_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_608 ec99905_5177_1_638) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_906 e ec_h0 (ec99905_5177_1_917 e ec_h0)

private theorem ec99905_5177_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_603 ec99905_5177_1_579) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_912 e (ec99905_5177_1_921 e)

private theorem ec99905_5177_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_664 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_657 ec99905_5177_1_664) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5177_1_677 e ec99905_5177_1_657 ec99905_5177_1_664 Bool.false Bool.true (ec99905_5177_1_923 e)

private theorem ec99905_5177_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_644 e) (Nat.add ec99905_5177_1_660 ec99905_5177_1_663) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_920 e ec_h0 (ec99905_5177_1_922 e ec_h0)

private theorem ec99905_5177_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_5177_1_376 e) (ec99905_5177_1_308 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_862 e (ec99905_5177_1_925 e ec_h0)

private theorem ec99905_5177_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ec99905_5177_1_291 e (ec99905_5177_1_224 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_5177_1_291 e (ec99905_5177_1_224 e)) (ec99905_5177_1_308 e) (ec99905_5177_1_376 e) (ec99905_5177_1_38 (nat_lit 4) (ec99905_5177_1_271 e) (ec99905_5177_1_189 e) (ec99905_5177_1_532 e ec_h0)) (ec99905_5177_1_926 e ec_h0)

private theorem ec99905_5177_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_5177_1_224 e) (ec99905_5177_1_271 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_289 e (ec99905_5177_1_224 e) (ec99905_5177_1_927 e ec_h0)

private theorem ec99905_5177_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_355 ec99905_5177_1_382) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_853 e (ec99905_5177_1_928 e ec_h0)

private theorem ec99905_5177_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_5177_1_492) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_678 e ec99905_5177_1_492 Bool.true (nat_lit 2) (ec99905_5177_1_929 e ec_h0)

private theorem ec99905_5177_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) ec99905_5177_1_508 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_506 ec99905_5177_1_508) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_677 e ec99905_5177_1_506 ec99905_5177_1_508 Bool.true Bool.true (ec99905_5177_1_930 e ec_h0)

private theorem ec99905_5177_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5177_1_673 e) (Nat.add ec99905_5177_1_506 ec99905_5177_1_508) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5177_1_931 e ec_h0 (ec99905_5177_1_918 e ec_h0)

private theorem ec99905_5177_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e)) → @LT.lt Real Real.instLT (ec99905_5177_1_290 e) (ec99905_5177_1_550 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_5177_1_550 e) (ec99905_5177_1_290 e) h

private theorem ec99905_5177_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_550 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_290 e) (ec99905_5177_1_550 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_290 e) (ec99905_5177_1_295 e)) (ec99905_5177_1_933 e h)

private theorem ec99905_5177_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 20540676) ec99905_5177_1_202 (ec99905_5177_1_609 e) (Nat.add ec99905_5177_1_610 ec99905_5177_1_659) (ec99905_5177_1_909 e ec_h0 (ec99905_5177_1_807 e ec_h0 (ec99905_5177_1_782 e ec_h0 (ec99905_5177_1_732 e ec_h0 (ec99905_5177_1_617 e ec99905_5177_1_521 Bool.false (nat_lit 49) (ec99905_5177_1_758 e (ec99905_5177_1_24 (nat_lit 2) (nat_lit 0) (ec99905_5177_1_189 e) (ec99905_5177_1_192 e) (ec99905_5177_1_627 e ec_h0) (ec99905_5177_1_878 e (ec99905_5177_1_924 e (ec99905_5177_1_677 e ec99905_5177_1_588 ec99905_5177_1_654 Bool.true Bool.true (ec99905_5177_1_880 e (ec99905_5177_1_677 e ec99905_5177_1_515 ec99905_5177_1_464 Bool.true Bool.false (ec99905_5177_1_678 e ec99905_5177_1_511 Bool.true (nat_lit 3) (ec99905_5177_1_799 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_5177_1_290 e) (ec99905_5177_1_550 e) (ec99905_5177_1_933 e h) (ec99905_5177_1_295 e)))) (ec99905_5177_1_881_s841 e ec_h0))) (ec99905_5177_1_677 e ec99905_5177_1_602 ec99905_5177_1_567 Bool.false Bool.true (ec99905_5177_1_677 e ec99905_5177_1_557 ec99905_5177_1_534 Bool.false Bool.false (ec99905_5177_1_678 e ec99905_5177_1_555 Bool.false (nat_lit 3) (ec99905_5177_1_795 e ((ec99905_5177_1_549 e).2.2.2.2.1 (ec99905_5177_1_934 e h)))) (ec99905_5177_1_678 e ec99905_5177_1_530 Bool.false (nat_lit 3) (ec99905_5177_1_902 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5177_1_378 e) (ec99905_5177_1_421 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_5177_1_529 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_529 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_5177_1_550 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_529 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5177_1_297 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5177_1_550 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_5177_1_549 e).1 ((ec99905_5177_1_215 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_5177_1_1 e)).1)) (ec99905_5177_1_934 e h))))))) (ec99905_5177_1_932 e ec_h0)))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma bit_cap : e.volume ≤ exp ((e.k:ℝ)^2*e.ℓ) :=
  e.format_volume_s841.trans (by 
                              exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5177_1_550 e) (ec99905_5177_1_290 e)) (ec99905_5177_1_935 e ec_h0))))

private theorem ec99905_5981_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841 e ec_h0

private theorem ec99905_5981_1_10 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5981_1_6 e ec_h0).2

private theorem ec99905_5981_1_11 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5981_1_6 e ec_h0).1

private theorem ec99905_5981_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5981_1_10 e ec_h0).1

private theorem ec99905_5981_1_22 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_5981_1_37 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_24 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LE.le Real Real.instLE (ec99905_5981_1_24 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_5981_1_24 e)

private theorem ec99905_5981_1_46 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_5981_1_42 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_5981_1_42 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_5981_1_42

private theorem ec99905_5981_1_86 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5981_1_3 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5981_1_25 (ec99905_5981_1_3 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_5981_1_10 e ec_h0).2

private theorem ec99905_5981_1_87 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5981_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_24 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LE.le Real Real.instLE (ec99905_5981_1_24 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5981_1_37 e ec99905_5981_1_17 ((by decide +kernel))).2

private theorem ec99905_5981_1_88 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5981_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_24 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_24 e) → @LE.le Real Real.instLE (ec99905_5981_1_24 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_24 e) ec99905_5981_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5981_1_37 e ec99905_5981_1_18 ((by decide +kernel))).2

private theorem ec99905_5981_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_26 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_26 e) ec99905_5981_1_19)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_26 e) ec99905_5981_1_19)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_5981_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_26 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_26 e) → @LE.le Real Real.instLE (ec99905_5981_1_26 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_5981_1_26 e) ec99905_5981_1_19) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_5981_1_26 e) ec99905_5981_1_19 ((by decide +kernel))).2

private theorem ec99905_5981_1_101 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_5981_1_100)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_5981_1_100)) ec99905_5981_1_100) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_5981_1_100

private theorem ec99905_5981_1_105 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_5981_1_100) :=
  ec99905_5981_1_101.1

private theorem ec99905_5981_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5981_1_118 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_5981_1_118 e))) (ec99905_5981_1_118 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5981_1_118 e)

private theorem ec99905_5981_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5981_1_118 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_5981_1_119 e).1

private theorem ec99905_5981_1_135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_114 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_114 e) → @LT.lt Real Real.instLT (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5981_1_114 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5981_1_114 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_114 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_114 e) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5981_1_114 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5981_1_114 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_114 e) → @LE.le Real Real.instLE (ec99905_5981_1_114 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_114 e) (ec99905_5981_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_114 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5981_1_114 e) (ec99905_5981_1_3 e)

private theorem ec99905_5981_1_136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_110 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_110 e) → @LT.lt Real Real.instLT (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5981_1_110 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_5981_1_110 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_110 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_110 e) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5981_1_110 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_5981_1_110 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_110 e) → @LE.le Real Real.instLE (ec99905_5981_1_110 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_5981_1_3 e) → @LE.le Real Real.instLE (ec99905_5981_1_3 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_110 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_110 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_5981_1_3 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)

private theorem ec99905_5981_1_153 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_5981_1_150 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_5981_1_150 e))) (ec99905_5981_1_150 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5981_1_150 e)

private theorem ec99905_5981_1_169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164

private theorem ec99905_5981_1_170 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 ec99905_5981_1_15 ec99905_5981_1_164 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164

private theorem ec99905_5981_1_171 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164

private theorem ec99905_5981_1_173 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5981_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5981_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_5981_1_172

private theorem ec99905_5981_1_174 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5981_1_172 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_5981_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_5981_1_172

private theorem ec99905_5981_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5981_1_24 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_5981_1_121 e) (ec99905_5981_1_24 e) (ec99905_5981_1_122 e) (ec99905_5981_1_12 e ec_h0)

private theorem ec99905_5981_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)

private theorem ec99905_5981_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)

private theorem ec99905_5981_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)

private theorem ec99905_5981_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) ec99905_5981_1_33 (ec99905_5981_1_181 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e)

private theorem ec99905_5981_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5981_1_192 e)

private theorem ec99905_5981_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) ec99905_5981_1_50 (ec99905_5981_1_203 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)

private theorem ec99905_5981_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)

private theorem ec99905_5981_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)

private theorem ec99905_5981_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_50 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)

private theorem ec99905_5981_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_209 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_209 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5981_1_209 e)

private theorem ec99905_5981_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_5981_1_110 e) (ec99905_5981_1_3 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_5981_1_136 e).1 ((ec99905_5981_1_87 e).1 (ec99905_5981_1_183 e ec_h0)) (ec99905_5981_1_86 e ec_h0)

private theorem ec99905_5981_1_219 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 ec99905_5981_1_4 ec99905_5981_1_67 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 ec99905_5981_1_4 ec99905_5981_1_108 ec99905_5981_1_67 ec99905_5981_1_170

private theorem ec99905_5981_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) ec99905_5981_1_53 (ec99905_5981_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)

private theorem ec99905_5981_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)

private theorem ec99905_5981_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)

private theorem ec99905_5981_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_53 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e)

private theorem ec99905_5981_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_228 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_228 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_228 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5981_1_228 e)

private theorem ec99905_5981_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) ec99905_5981_1_13 (ec99905_5981_1_168 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_188 e ec99905_5981_1_13 (ec99905_5981_1_39 e) (ec99905_5981_1_168 e) (ec99905_5981_1_191 e)

private theorem ec99905_5981_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) ec99905_5981_1_28 (ec99905_5981_1_180 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_207 e ec99905_5981_1_28 ec99905_5981_1_108 (ec99905_5981_1_180 e) (ec99905_5981_1_206 e)

private theorem ec99905_5981_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) ec99905_5981_1_5 ec99905_5981_1_63 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_188 e ec99905_5981_1_5 (ec99905_5981_1_124 e) ec99905_5981_1_63 (ec99905_5981_1_232 e)

private theorem ec99905_5981_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)

private theorem ec99905_5981_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_5981_1_99 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)

private theorem ec99905_5981_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_99 (ec99905_5981_1_239 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)

private theorem ec99905_5981_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_99 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)

private theorem ec99905_5981_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_5981_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5981_1_243 e)

private theorem ec99905_5981_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) ec99905_5981_1_16 ec99905_5981_1_120 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_207 e ec99905_5981_1_16 (ec99905_5981_1_124 e) ec99905_5981_1_120 (ec99905_5981_1_237 e)

private theorem ec99905_5981_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) ec99905_5981_1_29 (ec99905_5981_1_217 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_227 e ec99905_5981_1_29 (ec99905_5981_1_161 e) (ec99905_5981_1_217 e) (ec99905_5981_1_225 e)

private theorem ec99905_5981_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) ec99905_5981_1_9 ec99905_5981_1_58 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_207 e ec99905_5981_1_9 ec99905_5981_1_35 ec99905_5981_1_58 (ec99905_5981_1_253 e)

private theorem ec99905_5981_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e)) ec99905_5981_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_50 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_208 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_5981_1_255 e)

private theorem ec99905_5981_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) ec99905_5981_1_20 (ec99905_5981_1_200 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_227 e ec99905_5981_1_20 (ec99905_5981_1_151 e) (ec99905_5981_1_200 e) (ec99905_5981_1_254 e)

private theorem ec99905_5981_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_90 (ec99905_5981_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_90 (ec99905_5981_1_118 e) (ec99905_5981_1_236 e) (ec99905_5981_1_242 e)

private theorem ec99905_5981_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) ec99905_5981_1_1 (ec99905_5981_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_227 e ec99905_5981_1_1 (ec99905_5981_1_163 e) (ec99905_5981_1_167 e) (ec99905_5981_1_257 e)

private theorem ec99905_5981_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_83 (ec99905_5981_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_83 (ec99905_5981_1_130 e) (ec99905_5981_1_233 e) (ec99905_5981_1_258 e)

private theorem ec99905_5981_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_78 (ec99905_5981_1_231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_78 (ec99905_5981_1_43 e) (ec99905_5981_1_231 e) (ec99905_5981_1_260 e)

private theorem ec99905_5981_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e)) (ec99905_5981_1_43 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_5981_1_99 ec99905_5981_1_78) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_244 e ec99905_5981_1_78 (ec99905_5981_1_43 e) (ec99905_5981_1_231 e) (ec99905_5981_1_260 e)

private theorem ec99905_5981_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_59 (ec99905_5981_1_222 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_59 (ec99905_5981_1_125 e) (ec99905_5981_1_222 e) (ec99905_5981_1_261 e)

private theorem ec99905_5981_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_47 (ec99905_5981_1_205 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_47 (ec99905_5981_1_160 e) (ec99905_5981_1_205 e) (ec99905_5981_1_263 e)

private theorem ec99905_5981_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_30 (ec99905_5981_1_202 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_30 (ec99905_5981_1_21 e) (ec99905_5981_1_202 e) (ec99905_5981_1_264 e)

private theorem ec99905_5981_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_14 (ec99905_5981_1_176 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_14 (ec99905_5981_1_123 e) (ec99905_5981_1_176 e) (ec99905_5981_1_265 e)

private theorem ec99905_5981_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) ec99905_5981_1_2 ec99905_5981_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_240 e ec99905_5981_1_2 (ec99905_5981_1_157 e) ec99905_5981_1_66 (ec99905_5981_1_266 e)

private theorem ec99905_5981_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_198 ec99905_5981_1_185) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_251 e ec99905_5981_1_198 ec99905_5981_1_185 Bool.false Bool.false (ec99905_5981_1_250 e ec99905_5981_1_197 Bool.false (nat_lit 7) (ec99905_5981_1_246 e (ec99905_5981_1_118 e) (ec99905_5981_1_130 e) ec99905_5981_1_165 ec99905_5981_1_158 (ec99905_5981_1_241 e ec99905_5981_1_90 (ec99905_5981_1_118 e) (ec99905_5981_1_236 e) (ec99905_5981_1_242 e)) (ec99905_5981_1_244 e ec99905_5981_1_83 (ec99905_5981_1_130 e) (ec99905_5981_1_233 e) (ec99905_5981_1_258 e)) (ec99905_5981_1_119 e).2)) (ec99905_5981_1_246 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_5981_1_43 e)) (ec99905_5981_1_123 e) ec99905_5981_1_155 ec99905_5981_1_128 (ec99905_5981_1_249 e (ec99905_5981_1_43 e) ec99905_5981_1_148 (nat_lit 10) (ec99905_5981_1_241 e ec99905_5981_1_78 (ec99905_5981_1_43 e) (ec99905_5981_1_231 e) (ec99905_5981_1_260 e))) (ec99905_5981_1_244 e ec99905_5981_1_14 (ec99905_5981_1_123 e) (ec99905_5981_1_176 e) (ec99905_5981_1_265 e)) (ec99905_5981_1_87 e).2.1)

private theorem ec99905_5981_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) ec99905_5981_1_187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_204 ec99905_5981_1_187) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_251 e ec99905_5981_1_204 ec99905_5981_1_187 Bool.false Bool.true (ec99905_5981_1_245 e (ec99905_5981_1_160 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5981_1_125 e) (ec99905_5981_1_21 e)) ec99905_5981_1_140 ec99905_5981_1_182 (ec99905_5981_1_241 e ec99905_5981_1_47 (ec99905_5981_1_160 e) (ec99905_5981_1_205 e) (ec99905_5981_1_263 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5981_1_243 e) (ec99905_5981_1_125 e) (ec99905_5981_1_21 e) ec99905_5981_1_142 ec99905_5981_1_133 (ec99905_5981_1_244 e ec99905_5981_1_59 (ec99905_5981_1_125 e) (ec99905_5981_1_222 e) (ec99905_5981_1_261 e)) (ec99905_5981_1_244 e ec99905_5981_1_30 (ec99905_5981_1_21 e) (ec99905_5981_1_202 e) (ec99905_5981_1_264 e))) ((ec99905_5981_1_135 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_5981_1_135 e).1 ((ec99905_5981_1_88 e).1 (ec99905_5981_1_183 e ec_h0)) (ec99905_5981_1_86 e ec_h0))))

private theorem ec99905_5981_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) ec99905_5981_1_235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_221 ec99905_5981_1_235) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_251 e ec99905_5981_1_221 ec99905_5981_1_235 Bool.false Bool.true (ec99905_5981_1_251 e ec99905_5981_1_194 ec99905_5981_1_196 Bool.false Bool.false (ec99905_5981_1_245 e (ec99905_5981_1_125 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_5981_1_43 e)) ec99905_5981_1_143 ec99905_5981_1_156 (ec99905_5981_1_241 e ec99905_5981_1_59 (ec99905_5981_1_125 e) (ec99905_5981_1_222 e) (ec99905_5981_1_261 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5981_1_243 e) (ec99905_5981_1_43 e) ec99905_5981_1_149 (nat_lit 2) (ec99905_5981_1_262 e)) (ec99905_5981_1_88 e).2.1) (ec99905_5981_1_250 e ec99905_5981_1_195 Bool.false (nat_lit 7) (ec99905_5981_1_247 e (ec99905_5981_1_130 e) (ec99905_5981_1_43 e) ec99905_5981_1_159 ec99905_5981_1_149 (ec99905_5981_1_241 e ec99905_5981_1_83 (ec99905_5981_1_130 e) (ec99905_5981_1_233 e) (ec99905_5981_1_258 e)) (ec99905_5981_1_262 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_5981_1_121 e) (ec99905_5981_1_24 e) (ec99905_5981_1_12 e ec_h0) (ec99905_5981_1_122 e)))))

private theorem ec99905_5981_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_5981_1_146 (ec99905_5981_1_124 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_5981_1_50 (ec99905_5981_1_203 e) (Nat.add ec99905_5981_1_179 ec99905_5981_1_175) ec99905_5981_1_146 (ec99905_5981_1_124 e) (Nat.add ec99905_5981_1_76 ec99905_5981_1_98) (ec99905_5981_1_55 ec99905_5981_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_5981_1_209 e) ec99905_5981_1_35 ec99905_5981_1_112 ec99905_5981_1_76 ec99905_5981_1_98 (ec99905_5981_1_208 e ec99905_5981_1_9 ec99905_5981_1_35 ec99905_5981_1_58 (ec99905_5981_1_253 e)) (ec99905_5981_1_216 e ec99905_5981_1_108 ec99905_5981_1_92 (nat_lit 64) (ec99905_5981_1_208 e ec99905_5981_1_28 ec99905_5981_1_108 (ec99905_5981_1_180 e) (ec99905_5981_1_206 e)))) (ec99905_5981_1_210 e ec99905_5981_1_16 (ec99905_5981_1_124 e) ec99905_5981_1_120 (ec99905_5981_1_237 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_5981_1_213 e ec99905_5981_1_179 ec99905_5981_1_175 Bool.true Bool.true (ec99905_5981_1_213 e ec99905_5981_1_95 ec99905_5981_1_162 Bool.false Bool.true (ec99905_5981_1_212 e ec99905_5981_1_81 Bool.false (nat_lit 9) (ec99905_5981_1_214 e ec99905_5981_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5981_1_71 (nat_lit 0) (ec99905_5981_1_210 e ec99905_5981_1_9 ec99905_5981_1_35 ec99905_5981_1_58 (ec99905_5981_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_5981_1_209 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_5981_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_5981_1_212 e ec99905_5981_1_147 Bool.true (nat_lit 63) (ec99905_5981_1_211 e ec99905_5981_1_113 ec99905_5981_1_38 ec99905_5981_1_97 ec99905_5981_1_73 (ec99905_5981_1_215 e ec99905_5981_1_108 ec99905_5981_1_91 (nat_lit 10) (ec99905_5981_1_210 e ec99905_5981_1_28 ec99905_5981_1_108 (ec99905_5981_1_180 e) (ec99905_5981_1_206 e))) (ec99905_5981_1_216 e ec99905_5981_1_25 ec99905_5981_1_65 (nat_lit 7) (ec99905_5981_1_256 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_5981_1_15 ec99905_5981_1_164 (Nat.add ec99905_5981_1_61 ec99905_5981_1_48) ec99905_5981_1_113 ec99905_5981_1_38 (Nat.mul (nat_lit 10) ec99905_5981_1_52) (Nat.mul (nat_lit 7) ec99905_5981_1_34) (ec99905_5981_1_174 ec99905_5981_1_108 ec99905_5981_1_52 (nat_lit 10) (ec99905_5981_1_171 ec99905_5981_1_4 ec99905_5981_1_108 ec99905_5981_1_67 ec99905_5981_1_170)) (ec99905_5981_1_173 ec99905_5981_1_25 ec99905_5981_1_34 (nat_lit 7) (ec99905_5981_1_169 (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_5981_1_219)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_5981_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_5981_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_5981_1_25) ec99905_5981_1_61 ec99905_5981_1_48 (ec99905_5981_1_173 ec99905_5981_1_108 ec99905_5981_1_45 (nat_lit 100) (ec99905_5981_1_169 ec99905_5981_1_4 ec99905_5981_1_108 ec99905_5981_1_67 ec99905_5981_1_170)) (ec99905_5981_1_174 ec99905_5981_1_25 ec99905_5981_1_31 (nat_lit 70) (ec99905_5981_1_171 (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_5981_1_219)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_5981_1_213 e ec99905_5981_1_145 ec99905_5981_1_85 Bool.false Bool.true (ec99905_5981_1_212 e ec99905_5981_1_141 Bool.false (nat_lit 9) (ec99905_5981_1_214 e ec99905_5981_1_41 (ec99905_5981_1_124 e) ec99905_5981_1_77 ec99905_5981_1_82 (ec99905_5981_1_215 e ec99905_5981_1_25 ec99905_5981_1_60 (nat_lit 100000) (ec99905_5981_1_210 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_5981_1_255 e))) (ec99905_5981_1_208 e ec99905_5981_1_16 (ec99905_5981_1_124 e) ec99905_5981_1_120 (ec99905_5981_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_5981_1_33 (ec99905_5981_1_181 e) (Nat.add ec99905_5981_1_134 ec99905_5981_1_132) ec99905_5981_1_41 (ec99905_5981_1_124 e) (Nat.mul (nat_lit 100000) ec99905_5981_1_51) (ec99905_5981_1_36 ec99905_5981_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_5981_1_192 e) ec99905_5981_1_25 ec99905_5981_1_51 (nat_lit 100000) (ec99905_5981_1_190 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_5981_1_238 e))) (ec99905_5981_1_189 e ec99905_5981_1_5 (ec99905_5981_1_124 e) ec99905_5981_1_63 (ec99905_5981_1_232 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_5981_1_192 e) ec99905_5981_1_134 ec99905_5981_1_132 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_5981_1_192 e) ec99905_5981_1_126 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_5981_1_192 e) ec99905_5981_1_42 (ec99905_5981_1_39 e) ec99905_5981_1_62 ec99905_5981_1_79 (ec99905_5981_1_193 e ec99905_5981_1_25 ec99905_5981_1_49 (nat_lit 100) (ec99905_5981_1_189 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_5981_1_238 e))) (ec99905_5981_1_190 e ec99905_5981_1_13 (ec99905_5981_1_39 e) (ec99905_5981_1_168 e) (ec99905_5981_1_191 e)) (ec99905_5981_1_46 ec99905_5981_1_109 (ec99905_5981_1_39 e) (ec99905_5981_1_46 ec99905_5981_1_100 ec99905_5981_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_5981_1_100 ec99905_5981_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_5981_1_100 ec99905_5981_1_25 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_5981_1_109 ec99905_5981_1_100 ec99905_5981_1_101.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_5981_1_104 (ec99905_5981_1_26 e) (ec99905_5981_1_11 e ec_h0) ec99905_5981_1_105)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5981_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_5981_1_39 e)) (ec99905_5981_1_124 e) ec99905_5981_1_84 ec99905_5981_1_64 (ec99905_5981_1_193 e (ec99905_5981_1_39 e) ec99905_5981_1_75 (nat_lit 1000) (ec99905_5981_1_189 e ec99905_5981_1_13 (ec99905_5981_1_39 e) (ec99905_5981_1_168 e) (ec99905_5981_1_191 e))) (ec99905_5981_1_190 e ec99905_5981_1_5 (ec99905_5981_1_124 e) ec99905_5981_1_63 (ec99905_5981_1_232 e)) (ec99905_5981_1_89 e).2.1))))) (ec99905_5981_1_212 e ec99905_5981_1_70 Bool.true (nat_lit 999551) (ec99905_5981_1_211 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5981_1_25 (nat_lit 0) ec99905_5981_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5981_1_209 e)) (ec99905_5981_1_256 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_5981_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5981_1_118 e) ec99905_5981_1_44 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_5981_1_118 e) ec99905_5981_1_44) (ec99905_5981_1_124 e) ec99905_5981_1_146 (ec99905_5981_1_22 (nat_lit 64) (ec99905_5981_1_118 e) ec99905_5981_1_25 ((ec99905_5981_1_89 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5981_1_104 (ec99905_5981_1_26 e) ec99905_5981_1_105 (ec99905_5981_1_11 e ec_h0)))) (ec99905_5981_1_271 e ec_h0)

private theorem ec99905_5981_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_5981_1_44 (ec99905_5981_1_118 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_5981_1_118 e) ec99905_5981_1_44 (ec99905_5981_1_272 e ec_h0)

private theorem ec99905_5981_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_5981_1_157 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5981_1_123 e) (ec99905_5981_1_21 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_178 ec99905_5981_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_5981_1_246 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_5981_1_123 e) (ec99905_5981_1_21 e)) (ec99905_5981_1_157 e) ec99905_5981_1_178 ec99905_5981_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_5981_1_243 e) (ec99905_5981_1_123 e) (ec99905_5981_1_21 e) ec99905_5981_1_127 ec99905_5981_1_131 (ec99905_5981_1_241 e ec99905_5981_1_14 (ec99905_5981_1_123 e) (ec99905_5981_1_176 e) (ec99905_5981_1_265 e)) (ec99905_5981_1_241 e ec99905_5981_1_30 (ec99905_5981_1_21 e) (ec99905_5981_1_202 e) (ec99905_5981_1_264 e))) (ec99905_5981_1_244 e ec99905_5981_1_2 (ec99905_5981_1_157 e) ec99905_5981_1_66 (ec99905_5981_1_266 e))

private theorem ec99905_5981_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_178 ec99905_5981_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_274 e ((ec99905_5981_1_136 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_5981_1_218 e ec_h0))

private theorem ec99905_5981_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) ec99905_5981_1_223 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_199 ec99905_5981_1_223) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_251 e ec99905_5981_1_199 ec99905_5981_1_223 Bool.false Bool.true (ec99905_5981_1_275 e ec_h0)

private theorem ec99905_5981_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_111 ec99905_5981_1_166) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_248 e ec99905_5981_1_44 (ec99905_5981_1_118 e) ec99905_5981_1_111 ec99905_5981_1_166 (ec99905_5981_1_249 e ec99905_5981_1_25 ec99905_5981_1_107 (nat_lit 18446744073709551616) (ec99905_5981_1_241 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651836)) (ec99905_5981_1_267 e))) (ec99905_5981_1_244 e ec99905_5981_1_90 (ec99905_5981_1_118 e) (ec99905_5981_1_236 e) (ec99905_5981_1_242 e)) (ec99905_5981_1_273 e ec_h0)

private theorem ec99905_5981_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.mul (Nat.succ (nat_lit 7)) ec99905_5981_1_184) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_250 e ec99905_5981_1_184 Bool.true (nat_lit 7) (ec99905_5981_1_277 e ec_h0)

private theorem ec99905_5981_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_204 ec99905_5981_1_187) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_269 e ec_h0 (ec99905_5981_1_278 e ec_h0)

private theorem ec99905_5981_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_199 ec99905_5981_1_223) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_276 e ec_h0 (ec99905_5981_1_279 e ec_h0)

private theorem ec99905_5981_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_5981_1_243 e) (Nat.add ec99905_5981_1_221 ec99905_5981_1_235) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_5981_1_270 e ec_h0 (ec99905_5981_1_280 e ec_h0)

private theorem ec99905_5981_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5981_1_154 e) (ec99905_5981_1_152 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5981_1_154 e) (ec99905_5981_1_152 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 590295810358705651836) ec99905_5981_1_99 (ec99905_5981_1_239 e) (Nat.add ec99905_5981_1_234 ec99905_5981_1_252) (ec99905_5981_1_251 e ec99905_5981_1_234 ec99905_5981_1_252 Bool.true Bool.true (ec99905_5981_1_251 e ec99905_5981_1_201 ec99905_5981_1_220 Bool.true Bool.false (ec99905_5981_1_251 e ec99905_5981_1_177 ec99905_5981_1_129 Bool.false Bool.true (ec99905_5981_1_247 e (ec99905_5981_1_157 e) (ec99905_5981_1_160 e) ec99905_5981_1_116 ec99905_5981_1_137 (ec99905_5981_1_241 e ec99905_5981_1_2 (ec99905_5981_1_157 e) ec99905_5981_1_66 (ec99905_5981_1_266 e)) (ec99905_5981_1_244 e ec99905_5981_1_47 (ec99905_5981_1_160 e) (ec99905_5981_1_205 e) (ec99905_5981_1_263 e)) (ec99905_5981_1_22 (nat_lit 0) (ec99905_5981_1_150 e) (ec99905_5981_1_151 e) (ec99905_5981_1_218 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_5981_1_53 (ec99905_5981_1_224 e) (Nat.add ec99905_5981_1_138 ec99905_5981_1_186) (ec99905_5981_1_150 e) (ec99905_5981_1_151 e) (ec99905_5981_1_57 (nat_lit 1)) (ec99905_5981_1_56 ec99905_5981_1_20) (ec99905_5981_1_226 e (nat_lit 1) (ec99905_5981_1_150 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_5981_1_259 e)) (ec99905_5981_1_229 e ec99905_5981_1_20 (ec99905_5981_1_151 e) (ec99905_5981_1_200 e) (ec99905_5981_1_254 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_5981_1_230 e ec99905_5981_1_138 ec99905_5981_1_186 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_5981_1_228 e) (ec99905_5981_1_150 e) (ec99905_5981_1_161 e) ec99905_5981_1_68 ec99905_5981_1_94 (ec99905_5981_1_229 e (nat_lit 1) (ec99905_5981_1_150 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_5981_1_259 e)) (ec99905_5981_1_226 e ec99905_5981_1_29 (ec99905_5981_1_161 e) (ec99905_5981_1_217 e) (ec99905_5981_1_225 e)) (ec99905_5981_1_153 e).2) (ec99905_5981_1_230 e ec99905_5981_1_139 ec99905_5981_1_144 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_5981_1_228 e) (ec99905_5981_1_163 e) (ec99905_5981_1_151 e) ec99905_5981_1_74 ec99905_5981_1_80 (ec99905_5981_1_229 e ec99905_5981_1_1 (ec99905_5981_1_163 e) (ec99905_5981_1_167 e) (ec99905_5981_1_257 e)) (ec99905_5981_1_226 e ec99905_5981_1_20 (ec99905_5981_1_151 e) (ec99905_5981_1_200 e) (ec99905_5981_1_254 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_5981_1_151 e)).2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_5981_1_228 e) (ec99905_5981_1_161 e) (ec99905_5981_1_163 e) ec99905_5981_1_93 ec99905_5981_1_72 (ec99905_5981_1_229 e ec99905_5981_1_29 (ec99905_5981_1_161 e) (ec99905_5981_1_217 e) (ec99905_5981_1_225 e)) (ec99905_5981_1_226 e ec99905_5981_1_1 (ec99905_5981_1_163 e) (ec99905_5981_1_167 e) (ec99905_5981_1_257 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_5981_1_152 e) (ec99905_5981_1_154 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_5981_1_154 e) (ec99905_5981_1_152 e) h) (ec99905_5981_1_153 e).1))))))) (ec99905_5981_1_250 e ec99905_5981_1_117 Bool.true (nat_lit 147573952589676412927) (ec99905_5981_1_248 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_5981_1_25 (nat_lit 0) ec99905_5981_1_106 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_5981_1_243 e)) (ec99905_5981_1_244 e (nat_lit 1) ec99905_5981_1_25 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651836)) (ec99905_5981_1_267 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec99905_5981_1_268 e)) (ec99905_5981_1_281 e ec_h0)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma sectors_quota_s841_oai : (Fintype.card e.Sector : ℝ) ≤ exp e.quota := by
  apply le_trans (b := e.volume)
  · rw [volume, Nat.cast_le, Fintype.card_prod e.Sector]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · exact e.bit_cap.trans (by 
                                exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_5981_1_154 e) (ec99905_5981_1_152 e)) (ec99905_5981_1_282 e ec_h0))))

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841_oai
