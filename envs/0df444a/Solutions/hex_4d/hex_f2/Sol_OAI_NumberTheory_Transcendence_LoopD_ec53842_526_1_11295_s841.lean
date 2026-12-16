-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11295_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:27:27.005238+00:00
-- url     : https://prove2.me/submissions/f0ea501b-5fd6-4c5f-8880-a7d62789e797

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

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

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

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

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

private theorem ec53842_526_1_71 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_91 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_231 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_172 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_273 :
    ∀ (x : @Subtype Nat ec53842_526_1_4), ec53842_526_1_4 (@Subtype.val Nat ec53842_526_1_4 x) :=
  @Subtype.prop Nat ec53842_526_1_4

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_320 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_526_1_234 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_526_1_234

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_353 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_526_1_202 (nat_lit 2)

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

private theorem ec53842_526_1_545 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_335 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_335 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_753 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_792 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s ec53842_526_1_652 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_886 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_915 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_935 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_526_1_652 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_989 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_526_1_1678 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_526_1_1576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_526_1_1576

private theorem ec53842_526_1_1679 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576

private theorem ec53842_526_1_1706 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_526_1_1638

private theorem ec53842_526_1_1711 :
    @Eq Real ec53842_526_1_1638 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_526_1_1638

private theorem ec53842_526_1_1715 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_526_1_1638

private theorem ec53842_526_1_1719 :
    ∀ (y a b c : Real), @Eq Real ec53842_526_1_1638 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_526_1_1638

private theorem ec53842_526_1_1763 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1820 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_563 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_259)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_526_1_2453 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s ec53842_526_1_2335 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2534 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2535 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2550 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_218 ec53842_526_1_2745 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3196 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3244 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3141

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_526_1_2912

private theorem ec53842_526_1_3703 :
    @LE.le Real Real.instLE ec53842_526_1_3673 ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3673

private theorem ec53842_526_1_3728 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE x ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3673

private theorem ec53842_526_1_3769 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE y ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3673

private theorem ec53842_526_1_3784 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3793 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673

private theorem ec53842_526_1_3794 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3799 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3673 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3673) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3673) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3673 (nat_lit 1048576)

private theorem ec53842_526_1_3812 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 1)

private theorem ec53842_526_1_3828 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 1)

private theorem ec53842_526_1_3831 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 2)

private theorem ec53842_526_1_3834 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 0)

private theorem ec53842_526_1_3835 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 3)

private theorem ec53842_526_1_3843 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 0)

private theorem ec53842_526_1_3844 :
    @LE.le Real Real.instLE ec53842_526_1_515 ec53842_526_1_1576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

private theorem ec53842_526_1_3864 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 2)

private theorem ec53842_526_1_4020 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_3673

private theorem ec53842_526_1_4432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_222 ec53842_526_1_4236 :=
  ec53842_526_1_412 ec53842_526_1_4236

private theorem ec53842_526_1_4438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_4236

private theorem ec53842_526_1_4462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_4236

private theorem ec53842_526_1_4947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_369 ec53842_526_1_4829 :=
  ec53842_526_1_751 ec53842_526_1_4829

private theorem ec53842_526_1_4958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 d t :=
  ec53842_526_1_595 ec53842_526_1_4829

private theorem ec53842_526_1_4967 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4829

private theorem ec53842_526_1_4972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4829

private theorem ec53842_526_1_4980 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4952

private theorem ec53842_526_1_4985 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4952 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4952

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

private theorem ec53842_526_1_6424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) (ec53842_526_1_233 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_1756 ec53842_526_1_2163)) ec53842_526_1_6006)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.1

private theorem ec53842_526_1_6426 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3835 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6454 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_260)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_260

private theorem ec53842_526_1_6465 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4661) (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6424 s genericMarker).1

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6488 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_5384 (ec53842_526_1_271 ec53842_526_1_3558 ec53842_526_1_3838)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6465 s genericMarker).2

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6517 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_545 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6559 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6528 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6587 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6528 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6591 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_251 p) s hp

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6612 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6640 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6528 s) ec53842_526_1_335

private theorem ec53842_526_1_6645 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_526_1_251 p) (ec53842_526_1_6449 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_526_1_251 p) (ec53842_526_1_6449 s)

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6652 :
    ∀ (p : Nat.Primes), @Eq Real (ec53842_526_1_6554 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6554 p)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6746 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) :=
  fun (s : Nat) ↦ (ec53842_526_1_6435 s ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 12500))).1

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6834 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_353 (ec53842_526_1_6802 s B)

private theorem ec53842_526_1_6841 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6802 s B))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6802 s B))) (ec53842_526_1_6802 s B)) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6802 s B)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6899 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6802 s B)) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_526_1_6841 s B).1

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6909 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_260 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6926 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).1

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6948 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6961 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).2.1

private theorem ec53842_526_1_6962 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6909 s).2.1

private theorem ec53842_526_1_6967 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).2.1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_7008 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_4020 (ec53842_526_1_6814 s) ec53842_526_1_6388

private theorem ec53842_526_1_7031 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6488 s genericMarker).1)

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7064 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_652 (ec53842_526_1_6990 s) :=
  fun (s : Nat) ↦ ec53842_526_1_792 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7067 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_915 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7072 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_989 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7073 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_886 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7076 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6554 p) → @LE.le Real Real.instLE (ec53842_526_1_6554 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7171 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1678 (ec53842_526_1_6444 p) (ec53842_526_1_6872 p) ec53842_526_1_6338

private theorem ec53842_526_1_7181 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6537 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6537 s)).2.1 (ec53842_526_1_6746 s)

private theorem ec53842_526_1_7182 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7031 s genericMarker)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7279 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6948 s p (ec53842_526_1_6747 s)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7328 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6516 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7363 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7031 s genericMarker))

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7390 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7182 s genericMarker)

private theorem ec53842_526_1_7399 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7182 s genericMarker)

private theorem ec53842_526_1_7406 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7416 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_464 (ec53842_526_1_7377 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7425 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7436 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7449 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7452 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1763 (ec53842_526_1_6554 p) ec53842_526_1_6342 (ec53842_526_1_7171 p)

private theorem ec53842_526_1_7458 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7463 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7465 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7499 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7279 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7512 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_7554 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6678 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6473 s) ec53842_526_1_780).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6436 s)).1 ec53842_526_1_6344)

private theorem ec53842_526_1_7569 :
    ∀ (s : Nat) (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_140 s) (ec53842_526_1_6591 s p hp) (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7613 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6554 p) (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7616 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6802 s B) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7668 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6554 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7076 s p).1 (ec53842_526_1_7452 p)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7705 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6554 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6554 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6554 p)).2.1 (ec53842_526_1_7613 p)

private theorem ec53842_526_1_7717 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6802 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6987 s p))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6802 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec53842_526_1_6987 s p)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_6834 s B (ec53842_526_1_6987 s p) (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7730 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7390 s genericMarker)))

private theorem ec53842_526_1_7848 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7035 s (ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7363 s genericMarker)))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_186 (ec53842_526_1_7303 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_7966 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8148 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6583 s p B)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6583 s p B) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8340 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8360 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_94 (ec53842_526_1_6983 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8404 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) d t :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2535 (ec53842_526_1_8395 s p B)

private theorem ec53842_526_1_8410 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2550 (ec53842_526_1_8395 s p B)

private theorem ec53842_526_1_8411 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2520 (ec53842_526_1_8395 s p B)

private theorem ec53842_526_1_8414 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_2453 (ec53842_526_1_8395 s p B)

private theorem ec53842_526_1_8418 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8422 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8424 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8425 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8426 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8429 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8430 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8431 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8432 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8436 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8408 s p B)

private theorem ec53842_526_1_8460 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) ec53842_526_1_335 ec53842_526_1_2516 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2516) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8422 s p B ec53842_526_1_335 ec53842_526_1_2516

private theorem ec53842_526_1_8461 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_2420 (ec53842_526_1_8415 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

private theorem ec53842_526_1_8462 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2420 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

private theorem ec53842_526_1_8464 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

private theorem ec53842_526_1_8465 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 207691240516092870145196279868536487936100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 207691240516092870145196279868536487936100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 207691240516092870145196279868536487936100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2420 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)

private theorem ec53842_526_1_8468 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8469 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8472 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8475 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8478 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8479 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8480 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8484 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8487 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8490 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8458 s B)

private theorem ec53842_526_1_8516 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2340 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

private theorem ec53842_526_1_8520 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2340 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

private theorem ec53842_526_1_8522 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_2340 (ec53842_526_1_8459 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

private theorem ec53842_526_1_8523 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596148429267413814405987803026017485300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596148429267413814405987803026017485300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596148429267413814405987803026017485300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)

private theorem ec53842_526_1_8534 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) ec53842_526_1_335 ec53842_526_1_2547 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2547) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8484 s B ec53842_526_1_335 ec53842_526_1_2547

private theorem ec53842_526_1_8536 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8537 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8539 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8540 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8541 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8542 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8543 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8544 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8545 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8531 s)

private theorem ec53842_526_1_8547 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) ec53842_526_1_335 ec53842_526_1_2468 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2468) :=
  fun (s : Nat) ↦ ec53842_526_1_8539 s ec53842_526_1_335 ec53842_526_1_2468

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_526_1_8594 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7436 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8843 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

private theorem ec53842_526_1_8845 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) d t :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

private theorem ec53842_526_1_8846 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2949 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

private theorem ec53842_526_1_8847 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2949 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)

private theorem ec53842_526_1_8848 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8849 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8850 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8851 :
    ∀ (s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8852 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8853 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8855 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8856 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8857 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8844 s p B)

private theorem ec53842_526_1_8858 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) ec53842_526_1_335 ec53842_526_1_3118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3118) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8851 s p B ec53842_526_1_335 ec53842_526_1_3118

private theorem ec53842_526_1_8909 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6516 s) (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6713 p (ec53842_526_1_6528 s)) (ec53842_526_1_6987 s p) (ec53842_526_1_7089 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6554 p) (ec53842_526_1_6528 s) (ec53842_526_1_6781 p) (ec53842_526_1_6671 s) (ec53842_526_1_7089 s p) (ec53842_526_1_6652 p) (ec53842_526_1_6587 s) (ec53842_526_1_6612 s (ec53842_526_1_6781 p) ec53842_526_1_335 (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6781 p)))) (ec53842_526_1_6559 s (ec53842_526_1_6554 p) (ec53842_526_1_6671 s) (ec53842_526_1_6781 p) (ec53842_526_1_7089 s p) (ec53842_526_1_6587 s) (ec53842_526_1_6652 p) (ec53842_526_1_6640 s (ec53842_526_1_6781 p) (ec53842_526_1_6781 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6781 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6998 s p)) (ec53842_526_1_6454 s)

private theorem ec53842_526_1_8924 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6987 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6998 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6987 s p) (ec53842_526_1_6998 s p) (ec53842_526_1_8909 s p)

private theorem ec53842_526_1_8992 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_2175 (ec53842_526_1_8300 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8300 s p B) (ec53842_526_1_8411 s p B)

private theorem ec53842_526_1_9010 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_2194 (ec53842_526_1_8270 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_2194 (ec53842_526_1_6717 s) (ec53842_526_1_8270 s B) (ec53842_526_1_8461 s B)

private theorem ec53842_526_1_9019 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_2184 (ec53842_526_1_8390 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_2184 ec53842_526_1_563 (ec53842_526_1_8390 s) (ec53842_526_1_8522 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9042 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add ec53842_526_1_1870 ec53842_526_1_689) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7419 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1870 ec53842_526_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_7419 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_877 ec53842_526_1_1200 (ec53842_526_1_7436 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)) (ec53842_526_1_7436 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s))) (ec53842_526_1_7425 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_9117 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_2090 (ec53842_526_1_8249 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8249 s p B) (ec53842_526_1_8992 s p B)

private theorem ec53842_526_1_9119 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_2034 (ec53842_526_1_8226 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_2034 (ec53842_526_1_6537 s) (ec53842_526_1_8226 s B) (ec53842_526_1_9010 s B)

private theorem ec53842_526_1_9124 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_2077 (ec53842_526_1_8280 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_2077 (ec53842_526_1_6607 s) (ec53842_526_1_8280 s) (ec53842_526_1_9019 s)

private theorem ec53842_526_1_9158 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2863 (ec53842_526_1_8777 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2863 (ec53842_526_1_6717 s) (ec53842_526_1_8777 s p B) (ec53842_526_1_8843 s p B)

private theorem ec53842_526_1_9169 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1907 (ec53842_526_1_8142 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1907 (ec53842_526_1_7130 s p) (ec53842_526_1_8142 s p B) (ec53842_526_1_9117 s p B)

private theorem ec53842_526_1_9170 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1872 (ec53842_526_1_8147 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1872 (ec53842_526_1_6753 s) (ec53842_526_1_8147 s B) (ec53842_526_1_9119 s B)

private theorem ec53842_526_1_9183 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1913 (ec53842_526_1_8201 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1913 (ec53842_526_1_6753 s) (ec53842_526_1_8201 s) (ec53842_526_1_9124 s)

private theorem ec53842_526_1_9220 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) :=
  fun (s : Nat) ↦ ec53842_526_1_753 (ec53842_526_1_7377 s) ec53842_526_1_4027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_726 (ec53842_526_1_7463 s) (ec53842_526_1_8594 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7458 s ec53842_526_1_1094 ec53842_526_1_3452 Bool.false Bool.true (ec53842_526_1_7465 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7449 s) (ec53842_526_1_8340 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7458 s ec53842_526_1_1298 ec53842_526_1_2590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_7449 s) (ec53842_526_1_7966 s) ec53842_526_1_3672) (ec53842_526_1_9042 s)))

private theorem ec53842_526_1_9221 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1761 (ec53842_526_1_8086 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8086 s p B) (ec53842_526_1_9169 s p B)

private theorem ec53842_526_1_9225 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1791 (ec53842_526_1_8053 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1791 (ec53842_526_1_6445 B) (ec53842_526_1_8053 s B) (ec53842_526_1_9170 s B)

private theorem ec53842_526_1_9236 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1745 (ec53842_526_1_8093 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1745 (ec53842_526_1_6747 s) (ec53842_526_1_8093 s) (ec53842_526_1_9183 s)

private theorem ec53842_526_1_9259 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7399 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7399 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9274 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1661 (ec53842_526_1_7979 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_7979 s p B) (ec53842_526_1_9221 s p B)

private theorem ec53842_526_1_9275 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1640 (ec53842_526_1_7949 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1640 (ec53842_526_1_6760 s) (ec53842_526_1_7949 s B) (ec53842_526_1_9225 s B)

private theorem ec53842_526_1_9280 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2701 (ec53842_526_1_8752 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2701 (ec53842_526_1_6537 s) (ec53842_526_1_8752 s p B) (ec53842_526_1_9158 s p B)

private theorem ec53842_526_1_9290 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1693 (ec53842_526_1_7968 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1693 (ec53842_526_1_6687 s) (ec53842_526_1_7968 s) (ec53842_526_1_9236 s)

private theorem ec53842_526_1_9314 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1564 (ec53842_526_1_7885 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1564 (ec53842_526_1_6946 s B) (ec53842_526_1_7885 s p) (ec53842_526_1_9274 s p B)

private theorem ec53842_526_1_9315 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1590 (ec53842_526_1_7792 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1590 (ec53842_526_1_6946 s B) (ec53842_526_1_7792 s) (ec53842_526_1_9275 s B)

private theorem ec53842_526_1_9329 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1565 (ec53842_526_1_7945 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1565 ec53842_526_1_1804 (ec53842_526_1_7945 s) (ec53842_526_1_9290 s)

private theorem ec53842_526_1_9345 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1423 (ec53842_526_1_7675 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1423 (ec53842_526_1_6687 s) (ec53842_526_1_7675 s) (ec53842_526_1_9315 s B)

private theorem ec53842_526_1_9346 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1388 (ec53842_526_1_7780 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1388 (ec53842_526_1_6726 s) (ec53842_526_1_7780 s p) (ec53842_526_1_9314 s p B)

private theorem ec53842_526_1_9360 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1417 (ec53842_526_1_7812 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1417 (ec53842_526_1_6868 s) (ec53842_526_1_7812 s) (ec53842_526_1_9329 s)

private theorem ec53842_526_1_9372 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2605 (ec53842_526_1_8717 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2605 (ec53842_526_1_6932 s) (ec53842_526_1_8717 s p B) (ec53842_526_1_9280 s p B)

private theorem ec53842_526_1_9376 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1357 (ec53842_526_1_7621 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1357 ec53842_526_1_1804 (ec53842_526_1_7621 s) (ec53842_526_1_9345 s B)

private theorem ec53842_526_1_9383 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1241 (ec53842_526_1_7679 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1241 (ec53842_526_1_6649 s) (ec53842_526_1_7679 s p) (ec53842_526_1_9346 s p B)

private theorem ec53842_526_1_9393 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1297 (ec53842_526_1_7683 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1297 (ec53842_526_1_6726 s) (ec53842_526_1_7683 s) (ec53842_526_1_9360 s)

private theorem ec53842_526_1_9401 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_1218 (ec53842_526_1_7356 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_1218 (ec53842_526_1_6868 s) (ec53842_526_1_7356 s) (ec53842_526_1_9376 s B)

private theorem ec53842_526_1_9406 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 ec53842_526_1_1150) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8414 s p B ec53842_526_1_1150 (ec53842_526_1_6523 s) (ec53842_526_1_7622 s p) (ec53842_526_1_9383 s p B)

private theorem ec53842_526_1_9407 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_1150 (ec53842_526_1_7622 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_1150 (ec53842_526_1_6523 s) (ec53842_526_1_7622 s p) (ec53842_526_1_9383 s p B)

private theorem ec53842_526_1_9414 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_1060 (ec53842_526_1_7584 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_1060 (ec53842_526_1_6523 s) (ec53842_526_1_7584 s) (ec53842_526_1_9393 s)

private theorem ec53842_526_1_9419 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_961 (ec53842_526_1_6880 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_961 (ec53842_526_1_6726 s) (ec53842_526_1_6880 s) (ec53842_526_1_9401 s B)

private theorem ec53842_526_1_9428 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_799 (ec53842_526_1_7451 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_799 (ec53842_526_1_6762 p) (ec53842_526_1_7451 s p) (ec53842_526_1_9407 s p B)

private theorem ec53842_526_1_9433 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_981 (ec53842_526_1_7351 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_981 (ec53842_526_1_6678 s) (ec53842_526_1_7351 s) (ec53842_526_1_9414 s)

private theorem ec53842_526_1_9435 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_646 ec53842_526_1_5117 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_646 (ec53842_526_1_6523 s) ec53842_526_1_5117 (ec53842_526_1_9419 s B)

private theorem ec53842_526_1_9436 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2420 ec53842_526_1_646) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8462 s B ec53842_526_1_646 (ec53842_526_1_6523 s) ec53842_526_1_5117 (ec53842_526_1_9419 s B)

private theorem ec53842_526_1_9441 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2503 (ec53842_526_1_8688 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2503 (ec53842_526_1_6956 s p) (ec53842_526_1_8688 s p B) (ec53842_526_1_9372 s p B)

private theorem ec53842_526_1_9444 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_746 (ec53842_526_1_6768 p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_746 (ec53842_526_1_7103 s p) (ec53842_526_1_6768 p) (ec53842_526_1_9428 s p B)

private theorem ec53842_526_1_9450 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_425 ec53842_526_1_3523 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_425 ec53842_526_1_3673 ec53842_526_1_3523 (ec53842_526_1_9435 s B)

private theorem ec53842_526_1_9453 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_577 (ec53842_526_1_6835 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_577 (ec53842_526_1_6659 s) (ec53842_526_1_6835 s) (ec53842_526_1_9433 s)

private theorem ec53842_526_1_9457 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_399 ec53842_526_1_3504 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_399 (ec53842_526_1_6554 p) ec53842_526_1_3504 (ec53842_526_1_9444 s p B)

private theorem ec53842_526_1_9465 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_188 ec53842_526_1_1859 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_188 ec53842_526_1_1638 ec53842_526_1_1859 (ec53842_526_1_9450 s B)

private theorem ec53842_526_1_9469 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_428 ec53842_526_1_3508 :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_428 (ec53842_526_1_6526 s) ec53842_526_1_3508 (ec53842_526_1_9453 s)

private theorem ec53842_526_1_9470 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)) (ec53842_526_1_6526 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2340 ec53842_526_1_428) :=
  fun (s : Nat) ↦ ec53842_526_1_8520 s ec53842_526_1_428 (ec53842_526_1_6526 s) ec53842_526_1_3508 (ec53842_526_1_9453 s)

private theorem ec53842_526_1_9472 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_278 ec53842_526_1_1843 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_278 ec53842_526_1_1638 ec53842_526_1_1843 (ec53842_526_1_9457 s p B)

private theorem ec53842_526_1_9479 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) ec53842_526_1_83 ec53842_526_1_883 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8464 s B ec53842_526_1_83 ec53842_526_1_513 ec53842_526_1_883 (ec53842_526_1_9465 s B)

private theorem ec53842_526_1_9481 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_297 ec53842_526_1_1831 :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_297 ec53842_526_1_1638 ec53842_526_1_1831 (ec53842_526_1_9469 s)

private theorem ec53842_526_1_9483 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_154 ec53842_526_1_1004 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8404 s p B ec53842_526_1_154 ec53842_526_1_513 ec53842_526_1_1004 (ec53842_526_1_9472 s p B)

private theorem ec53842_526_1_9486 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2376 (ec53842_526_1_8653 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2376 (ec53842_526_1_7346 s p) (ec53842_526_1_8653 s p B) (ec53842_526_1_9441 s p B)

private theorem ec53842_526_1_9491 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2420 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8462 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207691240516092870145196279868536487936100)) (ec53842_526_1_9479 s B)

private theorem ec53842_526_1_9494 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) ec53842_526_1_76 ec53842_526_1_914 :=
  fun (s : Nat) ↦ ec53842_526_1_8523 s ec53842_526_1_76 ec53842_526_1_513 ec53842_526_1_914 (ec53842_526_1_9481 s)

private theorem ec53842_526_1_9495 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8414 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100)) (ec53842_526_1_9483 s p B)

private theorem ec53842_526_1_9501 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8458 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2547) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8534 s B (nat_lit 1048576) (ec53842_526_1_9491 s B)

private theorem ec53842_526_1_9502 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2516) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8460 s p B (nat_lit 1048576) (ec53842_526_1_9495 s p B)

private theorem ec53842_526_1_9503 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2340 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8520 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596148429267413814405987803026017485300)) (ec53842_526_1_9494 s)

private theorem ec53842_526_1_9511 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2468) :=
  fun (s : Nat) ↦ ec53842_526_1_8547 s (nat_lit 1048576) (ec53842_526_1_9503 s)

private theorem ec53842_526_1_9516 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2178 (ec53842_526_1_8630 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2178 (ec53842_526_1_6445 B) (ec53842_526_1_8630 s p B) (ec53842_526_1_9486 s p B)

private theorem ec53842_526_1_9533 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_2099 (ec53842_526_1_8610 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_2099 (ec53842_526_1_6760 s) (ec53842_526_1_8610 s p B) (ec53842_526_1_9516 s p B)

private theorem ec53842_526_1_9549 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1992 (ec53842_526_1_8564 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1992 (ec53842_526_1_6946 s B) (ec53842_526_1_8564 s p B) (ec53842_526_1_9533 s p B)

private theorem ec53842_526_1_9564 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1754 (ec53842_526_1_8492 s p B) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1754 (ec53842_526_1_6802 s B) (ec53842_526_1_8492 s p B) (ec53842_526_1_9549 s p B)

private theorem ec53842_526_1_9565 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) (ec53842_526_1_6802 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2949 ec53842_526_1_1754) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8847 s p B ec53842_526_1_1754 (ec53842_526_1_6802 s B) (ec53842_526_1_8492 s p B) (ec53842_526_1_9549 s p B)

private theorem ec53842_526_1_9579 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1665 (ec53842_526_1_8294 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1665 (ec53842_526_1_7024 s B) (ec53842_526_1_8294 s p) (ec53842_526_1_9564 s p B)

private theorem ec53842_526_1_9592 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1568 (ec53842_526_1_8223 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1568 (ec53842_526_1_6726 s) (ec53842_526_1_8223 s p) (ec53842_526_1_9579 s p B)

private theorem ec53842_526_1_9603 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1390 (ec53842_526_1_8164 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1390 (ec53842_526_1_6523 s) (ec53842_526_1_8164 s p) (ec53842_526_1_9592 s p B)

private theorem ec53842_526_1_9615 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1304 (ec53842_526_1_8041 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1304 (ec53842_526_1_6678 s) (ec53842_526_1_8041 s p) (ec53842_526_1_9603 s p B)

private theorem ec53842_526_1_9629 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_1065 (ec53842_526_1_7953 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_1065 (ec53842_526_1_6659 s) (ec53842_526_1_7953 s p) (ec53842_526_1_9615 s p B)

private theorem ec53842_526_1_9640 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_927 (ec53842_526_1_7923 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_927 ec53842_526_1_1638 (ec53842_526_1_7923 s p) (ec53842_526_1_9629 s p B)

private theorem ec53842_526_1_9650 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_717 (ec53842_526_1_7860 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_717 ec53842_526_1_513 (ec53842_526_1_7860 s p) (ec53842_526_1_9640 s p B)

private theorem ec53842_526_1_9661 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_452 (ec53842_526_1_7674 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_452 (ec53842_526_1_6987 s p) (ec53842_526_1_7674 s p) (ec53842_526_1_9650 s p B)

private theorem ec53842_526_1_9669 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_299 (ec53842_526_1_7454 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_299 (ec53842_526_1_6922 s p) (ec53842_526_1_7454 s p) (ec53842_526_1_9661 s p B)

private theorem ec53842_526_1_9679 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) ec53842_526_1_31 ec53842_526_1_921 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8845 s p B ec53842_526_1_31 (ec53842_526_1_7266 s p) ec53842_526_1_921 (ec53842_526_1_9669 s p B)

private theorem ec53842_526_1_9687 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2949 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8847 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25961484292674138144059878005349298999600)) (ec53842_526_1_9679 s p B)

private theorem ec53842_526_1_9695 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3118) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8858 s p B (nat_lit 1048576) (ec53842_526_1_9687 s p B)

private theorem ec53842_526_1_9755 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) ec53842_526_1_6199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_5504 ec53842_526_1_6199) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) ↦ ec53842_526_1_8537 s ec53842_526_1_5504 ec53842_526_1_6199 Bool.true Bool.false (ec53842_526_1_8537 s ec53842_526_1_4410 ec53842_526_1_4429 Bool.true Bool.true (ec53842_526_1_8540 s ec53842_526_1_4337 Bool.true (nat_lit 1073741823) (ec53842_526_1_8543 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2831 ec53842_526_1_2581 (ec53842_526_1_8545 s ec53842_526_1_1638 ec53842_526_1_2781 (nat_lit 100) (ec53842_526_1_8516 s ec53842_526_1_297 ec53842_526_1_1638 ec53842_526_1_1831 (ec53842_526_1_9469 s))) (ec53842_526_1_8547 s (nat_lit 70) (ec53842_526_1_9503 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_526_1_8537 s ec53842_526_1_2811 ec53842_526_1_2927 Bool.true Bool.false (ec53842_526_1_8540 s ec53842_526_1_2629 Bool.true (nat_lit 649037107316853453003362085938024939494) (ec53842_526_1_8543 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2468 (ec53842_526_1_8544 s) (ec53842_526_1_9503 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8540 s ec53842_526_1_2736 Bool.false (nat_lit 107374182399) (ec53842_526_1_8541 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2645 (ec53842_526_1_8544 s) (ec53842_526_1_8520 s ec53842_526_1_76 ec53842_526_1_513 ec53842_526_1_914 (ec53842_526_1_9481 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))))

private theorem ec53842_526_1_9771 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add ec53842_526_1_5858 ec53842_526_1_5750) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8436 s p B ec53842_526_1_5858 ec53842_526_1_5750 Bool.false Bool.false (ec53842_526_1_8436 s p B ec53842_526_1_5104 ec53842_526_1_5055 Bool.false Bool.false (ec53842_526_1_8424 s p B ec53842_526_1_5070 Bool.false (nat_lit 1638399) (ec53842_526_1_8426 s p B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_3860 ec53842_526_1_3571 (ec53842_526_1_8410 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8249 s p B) (ec53842_526_1_8992 s p B)) (ec53842_526_1_8414 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_7979 s p B) (ec53842_526_1_9221 s p B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8424 s p B ec53842_526_1_5006 Bool.false (nat_lit 107374182399) (ec53842_526_1_8426 s p B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3311 ec53842_526_1_3937 (ec53842_526_1_8432 s p B (ec53842_526_1_6523 s) ec53842_526_1_3216 (nat_lit 25000) (ec53842_526_1_8410 s p B ec53842_526_1_1150 (ec53842_526_1_6523 s) (ec53842_526_1_7622 s p) (ec53842_526_1_9383 s p B))) (ec53842_526_1_8414 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8300 s p B) (ec53842_526_1_8411 s p B)) (ec53842_526_1_6968 s)))) (ec53842_526_1_8436 s p B ec53842_526_1_4832 ec53842_526_1_4876 Bool.false Bool.false (ec53842_526_1_8424 s p B ec53842_526_1_4796 Bool.false (nat_lit 1638399) (ec53842_526_1_8430 s p B (ec53842_526_1_6649 s) (ec53842_526_1_6732 s) ec53842_526_1_3307 ec53842_526_1_3333 (ec53842_526_1_8410 s p B ec53842_526_1_1241 (ec53842_526_1_6649 s) (ec53842_526_1_7679 s p) (ec53842_526_1_9346 s p B)) (ec53842_526_1_8422 s p B (ec53842_526_1_6523 s) ec53842_526_1_3213 (nat_lit 20000) (ec53842_526_1_9406 s p B)) (ec53842_526_1_6962 s))) (ec53842_526_1_8424 s p B ec53842_526_1_4838 Bool.false (nat_lit 1638399) (ec53842_526_1_8430 s p B (ec53842_526_1_7103 s p) (ec53842_526_1_7130 s p) ec53842_526_1_3016 ec53842_526_1_3727 (ec53842_526_1_8410 s p B ec53842_526_1_746 (ec53842_526_1_7103 s p) (ec53842_526_1_6768 p) (ec53842_526_1_9428 s p B)) (ec53842_526_1_8414 s p B ec53842_526_1_1907 (ec53842_526_1_7130 s p) (ec53842_526_1_8142 s p B) (ec53842_526_1_9117 s p B)) (ec53842_526_1_8924 s p))))

private theorem ec53842_526_1_9774 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6659 s) ec53842_526_1_1796) (Nat.add ec53842_526_1_3628 ec53842_526_1_3637) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8850 s p B (ec53842_526_1_6659 s) ec53842_526_1_1796 ec53842_526_1_3628 ec53842_526_1_3637 (ec53842_526_1_8847 s p B ec53842_526_1_1065 (ec53842_526_1_6659 s) (ec53842_526_1_7953 s p) (ec53842_526_1_9615 s p B)) (ec53842_526_1_8851 s p B ec53842_526_1_1638 ec53842_526_1_3556 (nat_lit 1) (ec53842_526_1_8847 s p B ec53842_526_1_927 ec53842_526_1_1638 (ec53842_526_1_7923 s p) (ec53842_526_1_9629 s p B)))

private theorem ec53842_526_1_9821 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3202 ec53842_526_1_3884) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8857 s p B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3202 ec53842_526_1_3884 (ec53842_526_1_8848 s p B ec53842_526_1_335 ec53842_526_1_3085 (nat_lit 18446744073709551616) (ec53842_526_1_8846 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25961484292674138144059878005349298999600)) (ec53842_526_1_9679 s p B))) (ec53842_526_1_8847 s p B ec53842_526_1_1568 (ec53842_526_1_6726 s) (ec53842_526_1_8223 s p) (ec53842_526_1_9579 s p B))

private theorem ec53842_526_1_9857 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8844 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3863 ec53842_526_1_3233) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8850 s p B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3863 ec53842_526_1_3233 (ec53842_526_1_8847 s p B ec53842_526_1_1390 (ec53842_526_1_6523 s) (ec53842_526_1_8164 s p) (ec53842_526_1_9592 s p B)) (ec53842_526_1_9695 s p B)

private theorem ec53842_526_1_9859 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_5271 ec53842_526_1_4642) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8537 s ec53842_526_1_5271 ec53842_526_1_4642 Bool.true Bool.true (ec53842_526_1_8540 s ec53842_526_1_5243 Bool.true (nat_lit 107374182399) (ec53842_526_1_8543 s ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_2606 ec53842_526_1_4732 (ec53842_526_1_8516 s ec53842_526_1_76 ec53842_526_1_513 ec53842_526_1_914 (ec53842_526_1_9481 s)) (ec53842_526_1_8536 s ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_3491 ec53842_526_1_2904 (ec53842_526_1_8520 s ec53842_526_1_1565 ec53842_526_1_1804 (ec53842_526_1_7945 s) (ec53842_526_1_9290 s)) (ec53842_526_1_8539 s ec53842_526_1_1638 ec53842_526_1_2706 (nat_lit 1) (ec53842_526_1_8520 s ec53842_526_1_297 ec53842_526_1_1638 ec53842_526_1_1831 (ec53842_526_1_9469 s)))) ec53842_526_1_6360)) (ec53842_526_1_8540 s ec53842_526_1_4558 Bool.true (nat_lit 35184372088831999999) (ec53842_526_1_8543 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2662 ec53842_526_1_3332 (ec53842_526_1_8545 s ec53842_526_1_335 ec53842_526_1_2478 (nat_lit 18446744073709551616) (ec53842_526_1_8516 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2596148429267413814405987803026017485300)) (ec53842_526_1_9494 s))) (ec53842_526_1_8520 s ec53842_526_1_1297 (ec53842_526_1_6726 s) (ec53842_526_1_7683 s) (ec53842_526_1_9360 s)) (ec53842_526_1_9259 s genericMarker)))

private theorem ec53842_526_1_9938 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3202 ec53842_526_1_3884) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9821 s p B (ec53842_526_1_9259 s genericMarker)

private theorem ec53842_526_1_9940 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6008 ec53842_526_1_5688) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) ↦ ec53842_526_1_8537 s ec53842_526_1_6008 ec53842_526_1_5688 Bool.false Bool.false (ec53842_526_1_8537 s ec53842_526_1_5650 ec53842_526_1_4875 Bool.false Bool.false (ec53842_526_1_8540 s ec53842_526_1_5636 Bool.false (nat_lit 24) (ec53842_526_1_8542 s (ec53842_526_1_6747 s) (ec53842_526_1_6796 s) ec53842_526_1_3597 ec53842_526_1_5166 (ec53842_526_1_8516 s ec53842_526_1_1745 (ec53842_526_1_6747 s) (ec53842_526_1_8093 s) (ec53842_526_1_9183 s)) (ec53842_526_1_8536 s (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_3865 ec53842_526_1_3916 (ec53842_526_1_8520 s ec53842_526_1_2077 (ec53842_526_1_6607 s) (ec53842_526_1_8280 s) (ec53842_526_1_9019 s)) (ec53842_526_1_8520 s ec53842_526_1_2184 ec53842_526_1_563 (ec53842_526_1_8390 s) (ec53842_526_1_8522 s))) (ec53842_526_1_6684 s))) (ec53842_526_1_8540 s ec53842_526_1_4845 Bool.false (nat_lit 24) (ec53842_526_1_8542 s (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) ec53842_526_1_3823 ec53842_526_1_2843 (ec53842_526_1_8516 s ec53842_526_1_2077 (ec53842_526_1_6607 s) (ec53842_526_1_8280 s) (ec53842_526_1_9019 s)) (ec53842_526_1_9470 s) (ec53842_526_1_6506 s)))) (ec53842_526_1_8537 s ec53842_526_1_4831 ec53842_526_1_4676 Bool.false Bool.false (ec53842_526_1_8540 s ec53842_526_1_4799 Bool.false (nat_lit 24) (ec53842_526_1_8542 s ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_3939 ec53842_526_1_2468 (ec53842_526_1_8516 s ec53842_526_1_2184 ec53842_526_1_563 (ec53842_526_1_8390 s) (ec53842_526_1_8522 s)) (ec53842_526_1_9503 s) ec53842_526_1_1820)) (ec53842_526_1_8540 s ec53842_526_1_4625 Bool.false (nat_lit 1638399) (ec53842_526_1_8541 s (ec53842_526_1_6678 s) (ec53842_526_1_6659 s) ec53842_526_1_3119 ec53842_526_1_2941 (ec53842_526_1_8516 s ec53842_526_1_981 (ec53842_526_1_6678 s) (ec53842_526_1_7351 s) (ec53842_526_1_9414 s)) (ec53842_526_1_8520 s ec53842_526_1_577 (ec53842_526_1_6659 s) (ec53842_526_1_6835 s) (ec53842_526_1_9433 s)) (ec53842_526_1_6625 s))))

private theorem ec53842_526_1_9941 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_6922 s p) (ec53842_526_1_6987 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3352 ec53842_526_1_3429) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8856 s p B (ec53842_526_1_6922 s p) (ec53842_526_1_6987 s p) ec53842_526_1_3352 ec53842_526_1_3429 (ec53842_526_1_8846 s p B ec53842_526_1_299 (ec53842_526_1_6922 s p) (ec53842_526_1_7454 s p) (ec53842_526_1_9661 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_452 (ec53842_526_1_6987 s p) (ec53842_526_1_7674 s p) (ec53842_526_1_9650 s p B))

private theorem ec53842_526_1_9946 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3352 ec53842_526_1_3429) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9941 s p B (ec53842_526_1_6967 s p)

private theorem ec53842_526_1_9976 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 351843720888319999999)) ec53842_526_1_4948) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8849 s p B ec53842_526_1_4948 Bool.true (nat_lit 351843720888319999999) (ec53842_526_1_9938 s genericMarker p B)

private theorem ec53842_526_1_9979 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_4811) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8849 s p B ec53842_526_1_4811 Bool.false (nat_lit 99) (ec53842_526_1_9946 s p B)

private theorem ec53842_526_1_9991 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6932 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6659 s) ec53842_526_1_1796) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4370 ec53842_526_1_5048) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8857 s p B (ec53842_526_1_6932 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6659 s) ec53842_526_1_1796) ec53842_526_1_4370 ec53842_526_1_5048 (ec53842_526_1_8846 s p B ec53842_526_1_2605 (ec53842_526_1_6932 s) (ec53842_526_1_8717 s p B) (ec53842_526_1_9280 s p B)) (ec53842_526_1_9774 s p B)

private theorem ec53842_526_1_9993 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3612 ec53842_526_1_3168) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8857 s p B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3612 ec53842_526_1_3168 (ec53842_526_1_8848 s p B ec53842_526_1_1638 ec53842_526_1_3565 (nat_lit 100) (ec53842_526_1_8846 s p B ec53842_526_1_927 ec53842_526_1_1638 (ec53842_526_1_7923 s p) (ec53842_526_1_9629 s p B))) (ec53842_526_1_8858 s p B (nat_lit 70) (ec53842_526_1_9687 s p B))

private theorem ec53842_526_1_9994 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3612 ec53842_526_1_3168) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9993 s p B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_526_1_9999 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_6064 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5026 ec53842_526_1_6064) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5026 ec53842_526_1_6064 Bool.true Bool.true (ec53842_526_1_9976 s genericMarker p B)

private theorem ec53842_526_1_10000 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_5106 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4848 ec53842_526_1_5106) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_4848 ec53842_526_1_5106 Bool.false Bool.false (ec53842_526_1_9979 s p B)

private theorem ec53842_526_1_10014 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_5939 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4872 ec53842_526_1_5939) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_4872 ec53842_526_1_5939 Bool.true Bool.false (ec53842_526_1_9994 s p B)

private theorem ec53842_526_1_10024 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_5726 ec53842_526_1_5767) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8480 s B ec53842_526_1_5726 ec53842_526_1_5767 Bool.true Bool.false (ec53842_526_1_8480 s B ec53842_526_1_4409 ec53842_526_1_5103 Bool.true Bool.false (ec53842_526_1_8469 s B ec53842_526_1_4321 Bool.true (nat_lit 524287) (ec53842_526_1_8472 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2850 ec53842_526_1_2585 (ec53842_526_1_8490 s B ec53842_526_1_1638 ec53842_526_1_2793 (nat_lit 100) (ec53842_526_1_8465 s B ec53842_526_1_188 ec53842_526_1_1638 ec53842_526_1_1859 (ec53842_526_1_9450 s B))) (ec53842_526_1_8534 s B (nat_lit 70) (ec53842_526_1_9491 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_526_1_8469 s B ec53842_526_1_5073 Bool.false (nat_lit 26214399) (ec53842_526_1_8479 s B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_3814 ec53842_526_1_3552 (ec53842_526_1_8465 s B ec53842_526_1_2034 (ec53842_526_1_6537 s) (ec53842_526_1_8226 s B) (ec53842_526_1_9010 s B)) (ec53842_526_1_8462 s B ec53842_526_1_1640 (ec53842_526_1_6760 s) (ec53842_526_1_7949 s B) (ec53842_526_1_9225 s B)) (ec53842_526_1_6623 s)))) (ec53842_526_1_8480 s B ec53842_526_1_4983 ec53842_526_1_4807 Bool.false Bool.false (ec53842_526_1_8469 s B ec53842_526_1_4931 Bool.false (nat_lit 1717986918399) (ec53842_526_1_8479 s B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3072 ec53842_526_1_3913 (ec53842_526_1_8490 s B (ec53842_526_1_6523 s) ec53842_526_1_2937 (nat_lit 25000) (ec53842_526_1_8465 s B ec53842_526_1_646 (ec53842_526_1_6523 s) ec53842_526_1_5117 (ec53842_526_1_9419 s B))) (ec53842_526_1_8462 s B ec53842_526_1_2194 (ec53842_526_1_6717 s) (ec53842_526_1_8270 s B) (ec53842_526_1_8461 s B)) (ec53842_526_1_6968 s))) (ec53842_526_1_8469 s B ec53842_526_1_4774 Bool.false (nat_lit 26214399) (ec53842_526_1_8487 s B (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) ec53842_526_1_3383 ec53842_526_1_3065 (ec53842_526_1_8465 s B ec53842_526_1_1423 (ec53842_526_1_6687 s) (ec53842_526_1_7675 s) (ec53842_526_1_9315 s B)) (ec53842_526_1_8484 s B (ec53842_526_1_6523 s) ec53842_526_1_3023 (nat_lit 5000) (ec53842_526_1_9436 s B)) (ec53842_526_1_6961 s))))

private theorem ec53842_526_1_10080 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5453 ec53842_526_1_5237) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5453 ec53842_526_1_5237 Bool.false Bool.false (ec53842_526_1_8849 s p B ec53842_526_1_5419 Bool.false (nat_lit 3276799) (ec53842_526_1_8852 s p B (ec53842_526_1_6537 s) (ec53842_526_1_6760 s) ec53842_526_1_4443 ec53842_526_1_4151 (ec53842_526_1_8846 s p B ec53842_526_1_2701 (ec53842_526_1_6537 s) (ec53842_526_1_8752 s p B) (ec53842_526_1_9158 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_2099 (ec53842_526_1_6760 s) (ec53842_526_1_8610 s p B) (ec53842_526_1_9516 s p B)) (ec53842_526_1_6623 s))) (ec53842_526_1_8849 s p B ec53842_526_1_5194 Bool.false (nat_lit 99) (ec53842_526_1_8856 s p B (ec53842_526_1_6956 s p) (ec53842_526_1_6922 s p) ec53842_526_1_4334 ec53842_526_1_3325 (ec53842_526_1_8846 s p B ec53842_526_1_2503 (ec53842_526_1_6956 s p) (ec53842_526_1_8688 s p B) (ec53842_526_1_9372 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_299 (ec53842_526_1_6922 s p) (ec53842_526_1_7454 s p) (ec53842_526_1_9661 s p B)) (ec53842_526_1_7512 s p)))

private theorem ec53842_526_1_10102 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_6116 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5999 ec53842_526_1_6116) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5999 ec53842_526_1_6116 Bool.false Bool.false (ec53842_526_1_10080 s p B)

private theorem ec53842_526_1_10112 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_5184 ec53842_526_1_5310) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8537 s ec53842_526_1_5184 ec53842_526_1_5310 Bool.true Bool.true (ec53842_526_1_8540 s ec53842_526_1_5142 Bool.true (nat_lit 24) (ec53842_526_1_8543 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6659 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6526 s) ec53842_526_1_512) ec53842_526_1_3131 ec53842_526_1_4323 (ec53842_526_1_8545 s (ec53842_526_1_6659 s) ec53842_526_1_3005 (nat_lit 65536) (ec53842_526_1_8516 s ec53842_526_1_577 (ec53842_526_1_6659 s) (ec53842_526_1_6835 s) (ec53842_526_1_9433 s))) (ec53842_526_1_8536 s (ec53842_526_1_6526 s) ec53842_526_1_512 ec53842_526_1_2843 ec53842_526_1_2598 (ec53842_526_1_9470 s) (ec53842_526_1_9511 s)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6526 s)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6626 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)))))) (ec53842_526_1_8540 s ec53842_526_1_5286 Bool.true (nat_lit 536870911999999) (ec53842_526_1_8543 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3389 ec53842_526_1_4529 (ec53842_526_1_8545 s (ec53842_526_1_6726 s) ec53842_526_1_3323 (nat_lit 65536) (ec53842_526_1_8516 s ec53842_526_1_1297 (ec53842_526_1_6726 s) (ec53842_526_1_7683 s) (ec53842_526_1_9360 s))) (ec53842_526_1_8536 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3256 ec53842_526_1_2598 (ec53842_526_1_8520 s ec53842_526_1_1060 (ec53842_526_1_6523 s) (ec53842_526_1_7584 s) (ec53842_526_1_9393 s)) (ec53842_526_1_9511 s)) (ec53842_526_1_7730 s genericMarker)))

private theorem ec53842_526_1_10128 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_5744 ec53842_526_1_5943) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8480 s B ec53842_526_1_5744 ec53842_526_1_5943 Bool.false Bool.true (ec53842_526_1_8480 s B ec53842_526_1_4945 ec53842_526_1_4755 Bool.false Bool.false (ec53842_526_1_8469 s B ec53842_526_1_4895 Bool.false (nat_lit 26214399) (ec53842_526_1_8487 s B (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) ec53842_526_1_3197 ec53842_526_1_3699 (ec53842_526_1_8465 s B ec53842_526_1_1218 (ec53842_526_1_6868 s) (ec53842_526_1_7356 s) (ec53842_526_1_9376 s B)) (ec53842_526_1_8462 s B ec53842_526_1_1872 (ec53842_526_1_6753 s) (ec53842_526_1_8147 s B) (ec53842_526_1_9119 s B)) (ec53842_526_1_8680 s))) (ec53842_526_1_8469 s B ec53842_526_1_4703 Bool.false (nat_lit 24) (ec53842_526_1_8475 s B ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_3387 ec53842_526_1_2825 (ec53842_526_1_8490 s B ec53842_526_1_1804 ec53842_526_1_3351 (nat_lit 1048576) (ec53842_526_1_8465 s B ec53842_526_1_1357 ec53842_526_1_1804 (ec53842_526_1_7621 s) (ec53842_526_1_9345 s B))) (ec53842_526_1_8462 s B ec53842_526_1_425 ec53842_526_1_3673 ec53842_526_1_3523 (ec53842_526_1_9435 s B)) ec53842_526_1_6110))) (ec53842_526_1_8480 s B ec53842_526_1_4783 ec53842_526_1_5543 Bool.false Bool.true (ec53842_526_1_8469 s B ec53842_526_1_4742 Bool.false (nat_lit 26214399) (ec53842_526_1_8475 s B ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_2624 ec53842_526_1_3617 (ec53842_526_1_8465 s B ec53842_526_1_83 ec53842_526_1_513 ec53842_526_1_883 (ec53842_526_1_9465 s B)) (ec53842_526_1_8462 s B ec53842_526_1_1791 (ec53842_526_1_6445 B) (ec53842_526_1_8053 s B) (ec53842_526_1_9170 s B)) (ec53842_526_1_6517 B hB))) (ec53842_526_1_8469 s B ec53842_526_1_5513 Bool.true (nat_lit 26214399) (ec53842_526_1_8472 s B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3952 ec53842_526_1_4787 (ec53842_526_1_8490 s B (ec53842_526_1_6717 s) ec53842_526_1_3889 (nat_lit 65536) (ec53842_526_1_8465 s B ec53842_526_1_2194 (ec53842_526_1_6717 s) (ec53842_526_1_8270 s B) (ec53842_526_1_8461 s B))) (ec53842_526_1_8468 s B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_3827 ec53842_526_1_2618 (ec53842_526_1_8462 s B ec53842_526_1_2034 (ec53842_526_1_6537 s) (ec53842_526_1_8226 s B) (ec53842_526_1_9010 s B)) (ec53842_526_1_9501 s B)) (ec53842_526_1_7181 s))))

private theorem ec53842_526_1_10134 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3355 ec53842_526_1_3682) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_3355 ec53842_526_1_3682 Bool.true Bool.false (ec53842_526_1_8849 s p B ec53842_526_1_3260 Bool.true (nat_lit 6490371073168534530033620873875973734329) (ec53842_526_1_8857 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3118 (ec53842_526_1_8853 s p B) (ec53842_526_1_9687 s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8849 s p B ec53842_526_1_3579 Bool.false (nat_lit 3276799) (ec53842_526_1_8852 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3476 (ec53842_526_1_8853 s p B) (ec53842_526_1_8847 s p B ec53842_526_1_717 ec53842_526_1_513 (ec53842_526_1_7860 s p) (ec53842_526_1_9640 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))

private theorem ec53842_526_1_10139 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) ec53842_526_1_6233 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_6192 ec53842_526_1_6233) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8480 s B ec53842_526_1_6192 ec53842_526_1_6233 Bool.true Bool.true (ec53842_526_1_10128 s B hB)

private theorem ec53842_526_1_10147 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_6113 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4925 ec53842_526_1_6113) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_4925 ec53842_526_1_6113 Bool.true Bool.true (ec53842_526_1_10134 s p B)

private theorem ec53842_526_1_10169 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6946 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6802 s B) ec53842_526_1_512) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4131 ec53842_526_1_5035) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8857 s p B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6946 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6802 s B) ec53842_526_1_512) ec53842_526_1_4131 ec53842_526_1_5035 (ec53842_526_1_8848 s p B (ec53842_526_1_6946 s B) ec53842_526_1_4098 (nat_lit 65536) (ec53842_526_1_8846 s p B ec53842_526_1_1992 (ec53842_526_1_6946 s B) (ec53842_526_1_8564 s p B) (ec53842_526_1_9533 s p B))) (ec53842_526_1_8850 s p B (ec53842_526_1_6802 s B) ec53842_526_1_512 ec53842_526_1_4022 ec53842_526_1_3233 (ec53842_526_1_9565 s p B) (ec53842_526_1_9695 s p B))

private theorem ec53842_526_1_10171 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4131 ec53842_526_1_5035) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10169 s p B ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6802 s B)).2.1 (ec53842_526_1_7616 s B hB))

private theorem ec53842_526_1_10182 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5657) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8849 s p B ec53842_526_1_5657 Bool.true (nat_lit 49) (ec53842_526_1_10171 s p B hB)

private theorem ec53842_526_1_10249 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3957 ec53842_526_1_4920) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8857 s p B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3957 ec53842_526_1_4920 (ec53842_526_1_8848 s p B (ec53842_526_1_6726 s) ec53842_526_1_3931 (nat_lit 65536) (ec53842_526_1_8846 s p B ec53842_526_1_1568 (ec53842_526_1_6726 s) (ec53842_526_1_8223 s p) (ec53842_526_1_9579 s p B))) (ec53842_526_1_9857 s p B)

private theorem ec53842_526_1_10250 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3957 ec53842_526_1_4920) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10249 s p B (ec53842_526_1_7730 s genericMarker)

private theorem ec53842_526_1_10262 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 5368709119999999)) ec53842_526_1_5593) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8849 s p B ec53842_526_1_5593 Bool.true (nat_lit 5368709119999999) (ec53842_526_1_10250 s genericMarker p B)

private theorem ec53842_526_1_10271 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_5790 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5609 ec53842_526_1_5790) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5609 ec53842_526_1_5790 Bool.true Bool.false (ec53842_526_1_10262 s genericMarker p B)

private theorem ec53842_526_1_10285 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add ec53842_526_1_5941 ec53842_526_1_5840) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8436 s p B ec53842_526_1_5941 ec53842_526_1_5840 Bool.true Bool.true (ec53842_526_1_8436 s p B ec53842_526_1_4781 ec53842_526_1_5541 Bool.false Bool.true (ec53842_526_1_8424 s p B ec53842_526_1_4727 Bool.false (nat_lit 1638399) (ec53842_526_1_8429 s p B ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_2627 ec53842_526_1_3649 (ec53842_526_1_8410 s p B ec53842_526_1_154 ec53842_526_1_513 ec53842_526_1_1004 (ec53842_526_1_9472 s p B)) (ec53842_526_1_8414 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8086 s p B) (ec53842_526_1_9169 s p B)) (ec53842_526_1_6517 B hB))) (ec53842_526_1_8424 s p B ec53842_526_1_5514 Bool.true (nat_lit 1638399) (ec53842_526_1_8431 s p B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_3987 ec53842_526_1_4790 (ec53842_526_1_8432 s p B (ec53842_526_1_6717 s) ec53842_526_1_3882 (nat_lit 65536) (ec53842_526_1_8410 s p B ec53842_526_1_2175 (ec53842_526_1_6717 s) (ec53842_526_1_8300 s p B) (ec53842_526_1_8411 s p B))) (ec53842_526_1_8418 s p B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_3825 ec53842_526_1_2659 (ec53842_526_1_8414 s p B ec53842_526_1_2090 (ec53842_526_1_6537 s) (ec53842_526_1_8249 s p B) (ec53842_526_1_8992 s p B)) (ec53842_526_1_9502 s p B)) (ec53842_526_1_7181 s)))) (ec53842_526_1_8436 s p B ec53842_526_1_4680 ec53842_526_1_5335 Bool.false Bool.true (ec53842_526_1_8424 s p B ec53842_526_1_4607 Bool.false (nat_lit 24) (ec53842_526_1_8429 s p B (ec53842_526_1_6554 p) (ec53842_526_1_6523 s) ec53842_526_1_2891 ec53842_526_1_3213 (ec53842_526_1_8410 s p B ec53842_526_1_399 (ec53842_526_1_6554 p) ec53842_526_1_3504 (ec53842_526_1_9444 s p B)) (ec53842_526_1_9406 s p B) (ec53842_526_1_7569 s p hp))) (ec53842_526_1_8424 s p B ec53842_526_1_5296 Bool.true (nat_lit 2684321791999974) (ec53842_526_1_8431 s p B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3454 ec53842_526_1_4528 (ec53842_526_1_8432 s p B (ec53842_526_1_6726 s) ec53842_526_1_3420 (nat_lit 65536) (ec53842_526_1_8410 s p B ec53842_526_1_1388 (ec53842_526_1_6726 s) (ec53842_526_1_7780 s p) (ec53842_526_1_9314 s p B))) (ec53842_526_1_8418 s p B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3213 ec53842_526_1_2659 (ec53842_526_1_9406 s p B) (ec53842_526_1_9502 s p B)) (ec53842_526_1_7730 s genericMarker))))

private theorem ec53842_526_1_10294 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) ec53842_526_1_6231 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add ec53842_526_1_6203 ec53842_526_1_6231) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8436 s p B ec53842_526_1_6203 ec53842_526_1_6231 Bool.true Bool.true (ec53842_526_1_10285 s genericMarker p hp B hB)

private theorem ec53842_526_1_10305 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5294 ec53842_526_1_5182) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5294 ec53842_526_1_5182 Bool.false Bool.false (ec53842_526_1_8849 s p B ec53842_526_1_5261 Bool.false (nat_lit 99) (ec53842_526_1_8852 s p B (ec53842_526_1_6802 s B) (ec53842_526_1_7024 s B) ec53842_526_1_4042 ec53842_526_1_3986 (ec53842_526_1_8846 s p B ec53842_526_1_1754 (ec53842_526_1_6802 s B) (ec53842_526_1_8492 s p B) (ec53842_526_1_9549 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_1665 (ec53842_526_1_7024 s B) (ec53842_526_1_8294 s p) (ec53842_526_1_9564 s p B)) (ec53842_526_1_6841 s B).2)) (ec53842_526_1_8849 s p B ec53842_526_1_5153 Bool.false (nat_lit 99) (ec53842_526_1_8856 s p B (ec53842_526_1_7266 s p) (ec53842_526_1_7346 s p) ec53842_526_1_3184 ec53842_526_1_4294 (ec53842_526_1_8846 s p B ec53842_526_1_31 (ec53842_526_1_7266 s p) ec53842_526_1_921 (ec53842_526_1_9669 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_2376 (ec53842_526_1_7346 s p) (ec53842_526_1_8653 s p B) (ec53842_526_1_9441 s p B)) (ec53842_526_1_7851 s p)))

private theorem ec53842_526_1_10387 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_5800 ec53842_526_1_5942) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8537 s ec53842_526_1_5800 ec53842_526_1_5942 Bool.false Bool.true (ec53842_526_1_8537 s ec53842_526_1_4906 ec53842_526_1_5024 Bool.false Bool.false (ec53842_526_1_8540 s ec53842_526_1_4871 Bool.false (nat_lit 107374182399) (ec53842_526_1_8541 s (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_3318 ec53842_526_1_3551 (ec53842_526_1_8545 s (ec53842_526_1_6523 s) ec53842_526_1_3259 (nat_lit 5000) (ec53842_526_1_8516 s ec53842_526_1_1060 (ec53842_526_1_6523 s) (ec53842_526_1_7584 s) (ec53842_526_1_9393 s))) (ec53842_526_1_8520 s ec53842_526_1_1693 (ec53842_526_1_6687 s) (ec53842_526_1_7968 s) (ec53842_526_1_9236 s)) (ec53842_526_1_6961 s))) (ec53842_526_1_8540 s ec53842_526_1_4971 Bool.false (nat_lit 107374182399) (ec53842_526_1_8541 s (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_3762 ec53842_526_1_3431 (ec53842_526_1_8516 s ec53842_526_1_1913 (ec53842_526_1_6753 s) (ec53842_526_1_8201 s) (ec53842_526_1_9124 s)) (ec53842_526_1_8520 s ec53842_526_1_1417 (ec53842_526_1_6868 s) (ec53842_526_1_7812 s) (ec53842_526_1_9329 s)) (ec53842_526_1_8680 s)))) (ec53842_526_1_10112 s genericMarker)

private theorem ec53842_526_1_10389 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_6021 ec53842_526_1_5902) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8480 s B ec53842_526_1_6021 ec53842_526_1_5902 Bool.true Bool.true (ec53842_526_1_8480 s B ec53842_526_1_5234 ec53842_526_1_5558 Bool.true Bool.false (ec53842_526_1_8469 s B ec53842_526_1_5201 Bool.true (nat_lit 42949541887999974) (ec53842_526_1_8472 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3199 ec53842_526_1_4396 (ec53842_526_1_8490 s B (ec53842_526_1_6726 s) ec53842_526_1_3076 (nat_lit 65536) (ec53842_526_1_8465 s B ec53842_526_1_961 (ec53842_526_1_6726 s) (ec53842_526_1_6880 s) (ec53842_526_1_9401 s B))) (ec53842_526_1_8468 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3023 ec53842_526_1_2618 (ec53842_526_1_9436 s B) (ec53842_526_1_9501 s B)) (ec53842_526_1_7730 s genericMarker))) (ec53842_526_1_8469 s B ec53842_526_1_5533 Bool.false (nat_lit 26214399) (ec53842_526_1_8479 s B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_5017 ec53842_526_1_3480 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8458 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_3568 ec53842_526_1_3635 (ec53842_526_1_8465 s B ec53842_526_1_1640 (ec53842_526_1_6760 s) (ec53842_526_1_7949 s B) (ec53842_526_1_9225 s B)) (ec53842_526_1_8465 s B ec53842_526_1_1791 (ec53842_526_1_6445 B) (ec53842_526_1_8053 s B) (ec53842_526_1_9170 s B))) (ec53842_526_1_8462 s B ec53842_526_1_1590 (ec53842_526_1_6946 s B) (ec53842_526_1_7792 s) (ec53842_526_1_9275 s B)) (ec53842_526_1_7667 s B hB)))) (ec53842_526_1_8480 s B ec53842_526_1_5503 ec53842_526_1_4542 Bool.false Bool.true (ec53842_526_1_8469 s B ec53842_526_1_5484 Bool.false (nat_lit 26214399) (ec53842_526_1_8487 s B (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) ec53842_526_1_3761 ec53842_526_1_4826 (ec53842_526_1_8465 s B ec53842_526_1_1872 (ec53842_526_1_6753 s) (ec53842_526_1_8147 s B) (ec53842_526_1_9119 s B)) (ec53842_526_1_8468 s B ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_3292 ec53842_526_1_3428 (ec53842_526_1_8462 s B ec53842_526_1_1357 ec53842_526_1_1804 (ec53842_526_1_7621 s) (ec53842_526_1_9345 s B)) (ec53842_526_1_8462 s B ec53842_526_1_1423 (ec53842_526_1_6687 s) (ec53842_526_1_7675 s) (ec53842_526_1_9315 s B))) (ec53842_526_1_7848 s genericMarker))) (ec53842_526_1_8469 s B ec53842_526_1_4469 Bool.true (nat_lit 2814741177171966361599) (ec53842_526_1_8472 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2591 ec53842_526_1_3064 (ec53842_526_1_8490 s B ec53842_526_1_335 ec53842_526_1_2540 (nat_lit 18446744073709551616) (ec53842_526_1_8465 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 207691240516092870145196279868536487936100)) (ec53842_526_1_9479 s B))) (ec53842_526_1_8462 s B ec53842_526_1_961 (ec53842_526_1_6726 s) (ec53842_526_1_6880 s) (ec53842_526_1_9401 s B)) (ec53842_526_1_9259 s genericMarker))))

private theorem ec53842_526_1_10390 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) ec53842_526_1_6226 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6200 ec53842_526_1_6226) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8537 s ec53842_526_1_6200 ec53842_526_1_6226 Bool.true Bool.true (ec53842_526_1_10387 s genericMarker)

private theorem ec53842_526_1_10402 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add ec53842_526_1_6016 ec53842_526_1_5900) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8436 s p B ec53842_526_1_6016 ec53842_526_1_5900 Bool.true Bool.true (ec53842_526_1_8436 s p B ec53842_526_1_5561 ec53842_526_1_5207 Bool.false Bool.true (ec53842_526_1_8424 s p B ec53842_526_1_5532 Bool.false (nat_lit 1638399) (ec53842_526_1_8426 s p B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_4997 ec53842_526_1_3464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8408 s p B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_3590 ec53842_526_1_3642 (ec53842_526_1_8410 s p B ec53842_526_1_1661 (ec53842_526_1_6760 s) (ec53842_526_1_7979 s p B) (ec53842_526_1_9221 s p B)) (ec53842_526_1_8410 s p B ec53842_526_1_1761 (ec53842_526_1_6445 B) (ec53842_526_1_8086 s p B) (ec53842_526_1_9169 s p B))) (ec53842_526_1_8414 s p B ec53842_526_1_1564 (ec53842_526_1_6946 s B) (ec53842_526_1_7885 s p) (ec53842_526_1_9274 s p B)) (ec53842_526_1_7667 s B hB))) (ec53842_526_1_8424 s p B ec53842_526_1_5168 Bool.true (nat_lit 24) (ec53842_526_1_8431 s p B (ec53842_526_1_6935 p) (ec53842_526_1_6799 p) ec53842_526_1_3250 ec53842_526_1_4310 (ec53842_526_1_8432 s p B (ec53842_526_1_6762 p) ec53842_526_1_3099 (nat_lit 65536) (ec53842_526_1_8410 s p B ec53842_526_1_799 (ec53842_526_1_6762 p) (ec53842_526_1_7451 s p) (ec53842_526_1_9407 s p B))) (ec53842_526_1_8418 s p B (ec53842_526_1_6554 p) ec53842_526_1_512 ec53842_526_1_2845 ec53842_526_1_2659 (ec53842_526_1_8414 s p B ec53842_526_1_399 (ec53842_526_1_6554 p) ec53842_526_1_3504 (ec53842_526_1_9444 s p B)) (ec53842_526_1_9502 s p B)) (ec53842_526_1_7705 p)))) (ec53842_526_1_8436 s p B ec53842_526_1_5456 ec53842_526_1_4677 Bool.false Bool.true (ec53842_526_1_8424 s p B ec53842_526_1_5423 Bool.false (nat_lit 1638399) (ec53842_526_1_8430 s p B (ec53842_526_1_7130 s p) (ec53842_526_1_7189 s p) ec53842_526_1_3732 ec53842_526_1_4736 (ec53842_526_1_8410 s p B ec53842_526_1_1907 (ec53842_526_1_7130 s p) (ec53842_526_1_8142 s p B) (ec53842_526_1_9117 s p B)) (ec53842_526_1_8418 s p B (ec53842_526_1_6762 p) (ec53842_526_1_6649 s) ec53842_526_1_3084 ec53842_526_1_3278 (ec53842_526_1_8414 s p B ec53842_526_1_799 (ec53842_526_1_6762 p) (ec53842_526_1_7451 s p) (ec53842_526_1_9407 s p B)) (ec53842_526_1_8414 s p B ec53842_526_1_1241 (ec53842_526_1_6649 s) (ec53842_526_1_7679 s p) (ec53842_526_1_9346 s p B))) (ec53842_526_1_7328 s p (ec53842_526_1_7668 s p (ec53842_526_1_6926 s (ec53842_526_1_7363 s genericMarker)))))) (ec53842_526_1_8424 s p B ec53842_526_1_4616 Bool.true (nat_lit 175919712960510361599) (ec53842_526_1_8431 s p B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2601 ec53842_526_1_3423 (ec53842_526_1_8432 s p B ec53842_526_1_335 ec53842_526_1_2548 (nat_lit 18446744073709551616) (ec53842_526_1_8410 s p B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12980583690011919650772781861921947648100)) (ec53842_526_1_9483 s p B))) (ec53842_526_1_8414 s p B ec53842_526_1_1388 (ec53842_526_1_6726 s) (ec53842_526_1_7780 s p) (ec53842_526_1_9314 s p B)) (ec53842_526_1_9259 s genericMarker))))

private theorem ec53842_526_1_10463 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6037 ec53842_526_1_5811) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8537 s ec53842_526_1_6037 ec53842_526_1_5811 Bool.true Bool.true (ec53842_526_1_8537 s ec53842_526_1_5313 ec53842_526_1_5572 Bool.true Bool.false (ec53842_526_1_8540 s ec53842_526_1_5275 Bool.true (nat_lit 1638399) (ec53842_526_1_8543 s (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) ec53842_526_1_3445 ec53842_526_1_4465 (ec53842_526_1_8545 s (ec53842_526_1_6868 s) ec53842_526_1_3405 (nat_lit 65536) (ec53842_526_1_8516 s ec53842_526_1_1417 (ec53842_526_1_6868 s) (ec53842_526_1_7812 s) (ec53842_526_1_9329 s))) (ec53842_526_1_8536 s (ec53842_526_1_6678 s) ec53842_526_1_512 ec53842_526_1_3129 ec53842_526_1_2598 (ec53842_526_1_8520 s ec53842_526_1_981 (ec53842_526_1_6678 s) (ec53842_526_1_7351 s) (ec53842_526_1_9414 s)) (ec53842_526_1_9511 s)) (ec53842_526_1_7554 s))) (ec53842_526_1_8540 s ec53842_526_1_5547 Bool.false (nat_lit 107374182399) (ec53842_526_1_8541 s (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_4928 ec53842_526_1_3773 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8531 s) ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_3499 ec53842_526_1_3545 (ec53842_526_1_8516 s ec53842_526_1_1565 ec53842_526_1_1804 (ec53842_526_1_7945 s) (ec53842_526_1_9290 s)) (ec53842_526_1_8516 s ec53842_526_1_1693 (ec53842_526_1_6687 s) (ec53842_526_1_7968 s) (ec53842_526_1_9236 s))) (ec53842_526_1_8520 s ec53842_526_1_1913 (ec53842_526_1_6753 s) (ec53842_526_1_8201 s) (ec53842_526_1_9124 s)) (ec53842_526_1_7848 s genericMarker)))) (ec53842_526_1_9859 s genericMarker)

private theorem ec53842_526_1_10488 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_5559 ec53842_526_1_6152) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8480 s B ec53842_526_1_5559 ec53842_526_1_6152 Bool.true Bool.true (ec53842_526_1_8480 s B ec53842_526_1_4578 ec53842_526_1_4445 Bool.true Bool.true (ec53842_526_1_8469 s B ec53842_526_1_4507 Bool.true (nat_lit 24) (ec53842_526_1_8472 s B ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2910 ec53842_526_1_3023 (ec53842_526_1_8465 s B ec53842_526_1_425 ec53842_526_1_3673 ec53842_526_1_3523 (ec53842_526_1_9435 s B)) (ec53842_526_1_9436 s B) (ec53842_526_1_7390 s genericMarker))) (ec53842_526_1_8480 s B ec53842_526_1_2819 ec53842_526_1_2929 Bool.true Bool.false (ec53842_526_1_8469 s B ec53842_526_1_2660 Bool.true (nat_lit 51922810129023217488448426976331631165439) (ec53842_526_1_8472 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2547 (ec53842_526_1_8478 s B) (ec53842_526_1_9491 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8469 s B ec53842_526_1_2746 Bool.false (nat_lit 26214399) (ec53842_526_1_8479 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2626 (ec53842_526_1_8478 s B) (ec53842_526_1_8462 s B ec53842_526_1_83 ec53842_526_1_513 ec53842_526_1_883 (ec53842_526_1_9465 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))))) (ec53842_526_1_10024 s B)

private theorem ec53842_526_1_10491 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) ec53842_526_1_6322 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_6248 ec53842_526_1_6322) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) ↦ ec53842_526_1_8480 s B ec53842_526_1_6248 ec53842_526_1_6322 Bool.true Bool.true (ec53842_526_1_10488 s genericMarker B)

private theorem ec53842_526_1_10517 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_5504 ec53842_526_1_6199) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) ↦ ec53842_526_1_9755 s (ec53842_526_1_9940 s)

private theorem ec53842_526_1_10523 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4848 ec53842_526_1_5106) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10000 s p B (ec53842_526_1_8849 s p B ec53842_526_1_5079 Bool.false (nat_lit 99) (ec53842_526_1_8856 s p B (ec53842_526_1_6659 s) (ec53842_526_1_6678 s) ec53842_526_1_3631 ec53842_526_1_3724 (ec53842_526_1_8846 s p B ec53842_526_1_1065 (ec53842_526_1_6659 s) (ec53842_526_1_7953 s p) (ec53842_526_1_9615 s p B)) (ec53842_526_1_8847 s p B ec53842_526_1_1304 (ec53842_526_1_6678 s) (ec53842_526_1_8041 s p) (ec53842_526_1_9603 s p B)) (ec53842_526_1_6625 s)))

private theorem ec53842_526_1_10525 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) ec53842_526_1_6323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6266 ec53842_526_1_6323) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_8537 s ec53842_526_1_6266 ec53842_526_1_6323 Bool.true Bool.true (ec53842_526_1_10517 s)

private theorem ec53842_526_1_10624 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5609 ec53842_526_1_5790) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10271 s genericMarker p B (ec53842_526_1_8849 s p B ec53842_526_1_5780 Bool.false (nat_lit 3276799) (ec53842_526_1_8852 s p B (ec53842_526_1_7044 s B) (ec53842_526_1_6946 s B) ec53842_526_1_5364 ec53842_526_1_4076 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8844 s p B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_4180 ec53842_526_1_4210 (ec53842_526_1_8846 s p B ec53842_526_1_2099 (ec53842_526_1_6760 s) (ec53842_526_1_8610 s p B) (ec53842_526_1_9516 s p B)) (ec53842_526_1_8846 s p B ec53842_526_1_2178 (ec53842_526_1_6445 B) (ec53842_526_1_8630 s p B) (ec53842_526_1_9486 s p B))) (ec53842_526_1_8847 s p B ec53842_526_1_1992 (ec53842_526_1_6946 s B) (ec53842_526_1_8564 s p B) (ec53842_526_1_9533 s p B)) (ec53842_526_1_7667 s B hB)))

private theorem ec53842_526_1_10670 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5398 ec53842_526_1_5812) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5398 ec53842_526_1_5812 Bool.false Bool.false (ec53842_526_1_8849 s p B ec53842_526_1_5376 Bool.false (nat_lit 214748364799) (ec53842_526_1_8852 s p B (ec53842_526_1_6724 s) (ec53842_526_1_6717 s) ec53842_526_1_3904 ec53842_526_1_4526 (ec53842_526_1_8848 s p B (ec53842_526_1_6523 s) ec53842_526_1_3830 (nat_lit 25000) (ec53842_526_1_8846 s p B ec53842_526_1_1390 (ec53842_526_1_6523 s) (ec53842_526_1_8164 s p) (ec53842_526_1_9592 s p B))) (ec53842_526_1_8847 s p B ec53842_526_1_2863 (ec53842_526_1_6717 s) (ec53842_526_1_8777 s p B) (ec53842_526_1_8843 s p B)) (ec53842_526_1_6968 s))) (ec53842_526_1_10523 s p B)

private theorem ec53842_526_1_10689 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4872 ec53842_526_1_5939) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10014 s p B (ec53842_526_1_10305 s p B)

private theorem ec53842_526_1_10732 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_6192 ec53842_526_1_6233) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10139 s B hB (ec53842_526_1_10389 s genericMarker B hB)

private theorem ec53842_526_1_10761 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5791 ec53842_526_1_6141) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5791 ec53842_526_1_6141 Bool.true Bool.true (ec53842_526_1_8849 s p B ec53842_526_1_5781 Bool.true (nat_lit 3276799) (ec53842_526_1_8857 s p B (ec53842_526_1_6877 s) (ec53842_526_1_6668 s) ec53842_526_1_4554 ec53842_526_1_5212 (ec53842_526_1_8848 s p B (ec53842_526_1_6717 s) ec53842_526_1_4518 (nat_lit 65536) (ec53842_526_1_8846 s p B ec53842_526_1_2863 (ec53842_526_1_6717 s) (ec53842_526_1_8777 s p B) (ec53842_526_1_8843 s p B))) (ec53842_526_1_8850 s p B (ec53842_526_1_6537 s) ec53842_526_1_512 ec53842_526_1_4458 ec53842_526_1_3233 (ec53842_526_1_8847 s p B ec53842_526_1_2701 (ec53842_526_1_6537 s) (ec53842_526_1_8752 s p B) (ec53842_526_1_9158 s p B)) (ec53842_526_1_9695 s p B)) (ec53842_526_1_7181 s))) (ec53842_526_1_10624 s genericMarker p B hB)

private theorem ec53842_526_1_10774 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add ec53842_526_1_6203 ec53842_526_1_6231) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10294 s genericMarker p hp B hB (ec53842_526_1_10402 s genericMarker p B hB)

private theorem ec53842_526_1_10809 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6200 ec53842_526_1_6226) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_10390 s genericMarker (ec53842_526_1_10463 s genericMarker)

private theorem ec53842_526_1_10816 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5999 ec53842_526_1_6116) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10102 s p B (ec53842_526_1_10670 s p B)

private theorem ec53842_526_1_10823 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4925 ec53842_526_1_6113) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10147 s p B (ec53842_526_1_10689 s p B)

private theorem ec53842_526_1_10824 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_6269 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_6193 ec53842_526_1_6269) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_6193 ec53842_526_1_6269 Bool.true Bool.false (ec53842_526_1_10823 s p B)

private theorem ec53842_526_1_10903 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8458 s B) (Nat.add ec53842_526_1_6248 ec53842_526_1_6322) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10491 s genericMarker B (ec53842_526_1_10732 s genericMarker B hB)

private theorem ec53842_526_1_10926 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (ec53842_526_1_7011 s) (ec53842_526_1_6946 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 207691240516092870145196279868536487936100) ec53842_526_1_2420 (ec53842_526_1_8415 s B) (Nat.add ec53842_526_1_6248 ec53842_526_1_6322) (ec53842_526_1_7011 s) (ec53842_526_1_6946 s B) (Nat.add ec53842_526_1_3217 ec53842_526_1_2841) (ec53842_526_1_2434 ec53842_526_1_1590) (ec53842_526_1_8468 s B (ec53842_526_1_6868 s) ec53842_526_1_1778 ec53842_526_1_3217 ec53842_526_1_2841 (ec53842_526_1_8462 s B ec53842_526_1_1218 (ec53842_526_1_6868 s) (ec53842_526_1_7356 s) (ec53842_526_1_9376 s B)) (ec53842_526_1_8484 s B ec53842_526_1_1638 ec53842_526_1_2725 (nat_lit 2) (ec53842_526_1_8462 s B ec53842_526_1_188 ec53842_526_1_1638 ec53842_526_1_1859 (ec53842_526_1_9450 s B)))) (ec53842_526_1_8465 s B ec53842_526_1_1590 (ec53842_526_1_6946 s B) (ec53842_526_1_7792 s) (ec53842_526_1_9275 s B)) (nat_lit 26214399) (@Eq.refl Bool Bool.true) (ec53842_526_1_10903 s genericMarker B hB)

private theorem ec53842_526_1_10928 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6827 s B (ec53842_526_1_6812 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_526_1_6827 s B (ec53842_526_1_6812 s)) (ec53842_526_1_6946 s B) (ec53842_526_1_7011 s) (ec53842_526_1_6834 s B (ec53842_526_1_6678 s) (ec53842_526_1_7375 s B hB)) (ec53842_526_1_10926 s genericMarker B hB)

private theorem ec53842_526_1_10929 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (ec53842_526_1_6812 s) (ec53842_526_1_6802 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6802 s B) (ec53842_526_1_6812 s) (ec53842_526_1_10928 s genericMarker B hB)

private theorem ec53842_526_1_10937 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8531 s) (Nat.add ec53842_526_1_6266 ec53842_526_1_6323) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_10525 s (ec53842_526_1_10809 s genericMarker)

private theorem ec53842_526_1_10942 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6526 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 2596148429267413814405987803026017485300) ec53842_526_1_2340 (ec53842_526_1_8459 s) (Nat.add ec53842_526_1_6266 ec53842_526_1_6323) (ec53842_526_1_6747 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6526 s)) (ec53842_526_1_2450 ec53842_526_1_1745) (Nat.mul (nat_lit 2) ec53842_526_1_2829) (ec53842_526_1_8520 s ec53842_526_1_1745 (ec53842_526_1_6747 s) (ec53842_526_1_8093 s) (ec53842_526_1_9183 s)) (ec53842_526_1_8545 s (ec53842_526_1_6526 s) ec53842_526_1_2829 (nat_lit 2) (ec53842_526_1_8516 s ec53842_526_1_428 (ec53842_526_1_6526 s) ec53842_526_1_3508 (ec53842_526_1_9453 s))) (nat_lit 24) (@Eq.refl Bool Bool.true) (ec53842_526_1_10937 s genericMarker)

private theorem ec53842_526_1_10944 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_526_1_6526 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_318 (ec53842_526_1_6747 s) (ec53842_526_1_6526 s) (ec53842_526_1_9220 s) (ec53842_526_1_10942 s genericMarker)

private theorem ec53842_526_1_10965 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_3833 ec53842_526_1_4022) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8857 s p B (ec53842_526_1_6812 s) (ec53842_526_1_6802 s B) ec53842_526_1_3833 ec53842_526_1_4022 (ec53842_526_1_8848 s p B (ec53842_526_1_6678 s) ec53842_526_1_3767 (nat_lit 4) (ec53842_526_1_8846 s p B ec53842_526_1_1304 (ec53842_526_1_6678 s) (ec53842_526_1_8041 s p) (ec53842_526_1_9603 s p B))) (ec53842_526_1_9565 s p B) (ec53842_526_1_10929 s genericMarker B hB)

private theorem ec53842_526_1_10966 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 24)) ec53842_526_1_5213) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8849 s p B ec53842_526_1_5213 Bool.true (nat_lit 24) (ec53842_526_1_10965 s genericMarker p B hB)

private theorem ec53842_526_1_10968 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_5716 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5248 ec53842_526_1_5716) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8855 s p B ec53842_526_1_5248 ec53842_526_1_5716 Bool.true Bool.true (ec53842_526_1_10966 s genericMarker p B hB)

private theorem ec53842_526_1_10990 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_4370 ec53842_526_1_5048) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9991 s p B (ec53842_526_1_10944 s genericMarker)

private theorem ec53842_526_1_10991 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_5702) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8849 s p B ec53842_526_1_5702 Bool.true (nat_lit 99) (ec53842_526_1_10990 s genericMarker p B)

private theorem ec53842_526_1_10997 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_6193 ec53842_526_1_6269) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_10824 s p B (ec53842_526_1_10816 s p B)

private theorem ec53842_526_1_10999 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) ec53842_526_1_6363 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_6335 ec53842_526_1_6363) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B ec53842_526_1_6335 ec53842_526_1_6363 Bool.true Bool.true (ec53842_526_1_10997 s p B)

private theorem ec53842_526_1_11090 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5248 ec53842_526_1_5716) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_10968 s genericMarker p B hB (ec53842_526_1_10991 s genericMarker p B)

private theorem ec53842_526_1_11095 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add ec53842_526_1_5026 ec53842_526_1_6064) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_9999 s genericMarker p B (ec53842_526_1_11090 s genericMarker p B hB)

private theorem ec53842_526_1_11279 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6802 s B)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_6899 s B

private theorem ec53842_526_1_11280 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2949 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8846 s p B

private theorem ec53842_526_1_11281 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25961484292674138144059878005349298999600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25961484292674138144059878005349298999600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25961484292674138144059878005349298999600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2949 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8847 s p B

private theorem ec53842_526_1_11282 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8849 s p B

private theorem ec53842_526_1_11283 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8424 s p B

private theorem ec53842_526_1_11284 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8414 s p B

private theorem ec53842_526_1_11285 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8425 s p B

private theorem ec53842_526_1_11286 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) ec53842_526_1_399 ec53842_526_1_3504 :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9457 s p B

private theorem ec53842_526_1_11287 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12980583690011919650772781861921947648100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12980583690011919650772781861921947648100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12980583690011919650772781861921947648100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2335 d) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8410 s p B

private theorem ec53842_526_1_11288 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8436 s p B

private theorem ec53842_526_1_11289 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8844 s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8855 s p B

private theorem ec53842_526_1_11290 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12980583690011919650772781861921947648100) ec53842_526_1_2335 (ec53842_526_1_8395 s p B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2335 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_9495 s p B

private theorem ec53842_526_1_11291 :
    ∀ (s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8408 s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8408 s p B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_526_1_8431 s p B

private theorem ec53842_526_1_11292 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), Not (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11270 s B) (ec53842_526_1_11275 s p) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (h : Not (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_11275 s p) (ec53842_526_1_11270 s B) h

private theorem ec53842_526_1_11293 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B))) ↦ ec53842_526_1_2534 (ec53842_526_1_8395 s p B) (Nat.add ec53842_526_1_6288 ec53842_526_1_6326) (ec53842_526_1_11288 s p B ec53842_526_1_6288 ec53842_526_1_6326 Bool.true Bool.true (ec53842_526_1_11288 s p B ec53842_526_1_6029 ec53842_526_1_6172 Bool.true Bool.false (ec53842_526_1_11288 s p B ec53842_526_1_5619 ec53842_526_1_5146 Bool.true Bool.true (ec53842_526_1_11288 s p B ec53842_526_1_5332 ec53842_526_1_2803 Bool.false Bool.true (ec53842_526_1_11283 s p B ec53842_526_1_5306 Bool.false (nat_lit 1638399) (ec53842_526_1_8429 s p B (ec53842_526_1_11272 s B) (ec53842_526_1_7205 s p) ec53842_526_1_3492 ec53842_526_1_4513 (ec53842_526_1_11287 s p B ec53842_526_1_1564 (ec53842_526_1_11272 s B) (ec53842_526_1_7885 s p) (ec53842_526_1_9274 s p B)) (ec53842_526_1_8418 s p B (ec53842_526_1_11269 s p) ec53842_526_1_1778 ec53842_526_1_2960 ec53842_526_1_2859 (ec53842_526_1_11284 s p B ec53842_526_1_746 (ec53842_526_1_11269 s p) (ec53842_526_1_6768 p) (ec53842_526_1_9428 s p B)) (ec53842_526_1_8422 s p B ec53842_526_1_1638 ec53842_526_1_2766 (nat_lit 2) (ec53842_526_1_11284 s p B ec53842_526_1_278 ec53842_526_1_1638 ec53842_526_1_1843 (ec53842_526_1_11286 s p B)))) (ec53842_526_1_7717 s p B hB (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 25961484292674138144059878005349298999600) ec53842_526_1_2949 (ec53842_526_1_8816 s p B) (Nat.add ec53842_526_1_6335 ec53842_526_1_6363) (ec53842_526_1_6802 s B) (ec53842_526_1_7118 s p) ec53842_526_1_4022 (Nat.mul (nat_lit 4) ec53842_526_1_3416) (ec53842_526_1_9565 s p B) (ec53842_526_1_8848 s p B (ec53842_526_1_11276 s p) ec53842_526_1_3416 (nat_lit 4) (ec53842_526_1_11280 s p B ec53842_526_1_452 (ec53842_526_1_11276 s p) (ec53842_526_1_7674 s p) (ec53842_526_1_9650 s p B))) (nat_lit 24) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10999 s p B (ec53842_526_1_11289 s p B ec53842_526_1_6310 ec53842_526_1_6312 Bool.true Bool.true (ec53842_526_1_11289 s p B ec53842_526_1_5897 ec53842_526_1_6256 Bool.true Bool.true (ec53842_526_1_11289 s p B ec53842_526_1_5229 ec53842_526_1_5058 Bool.false Bool.true (ec53842_526_1_11282 s p B ec53842_526_1_5199 Bool.false (nat_lit 3276799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8844 s p B) ec53842_526_1_513 (ec53842_526_1_6445 B) ec53842_526_1_3447 ec53842_526_1_4224 (ec53842_526_1_11280 s p B ec53842_526_1_717 ec53842_526_1_513 (ec53842_526_1_7860 s p) (ec53842_526_1_9640 s p B)) (ec53842_526_1_11281 s p B ec53842_526_1_2178 (ec53842_526_1_6445 B) (ec53842_526_1_8630 s p B) (ec53842_526_1_9486 s p B)) (ec53842_526_1_6517 B hB))) (ec53842_526_1_11282 s p B ec53842_526_1_4994 Bool.true (nat_lit 99) (ec53842_526_1_8857 s p B (ec53842_526_1_11278 s B) (ec53842_526_1_11274 s p) ec53842_526_1_3991 ec53842_526_1_3186 (ec53842_526_1_11280 s p B ec53842_526_1_1665 (ec53842_526_1_11278 s B) (ec53842_526_1_8294 s p) (ec53842_526_1_9564 s p B)) (ec53842_526_1_11281 s p B ec53842_526_1_31 (ec53842_526_1_11274 s p) ec53842_526_1_921 (ec53842_526_1_9669 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_526_1_11270 s B) (ec53842_526_1_11275 s p) (ec53842_526_1_11292 s p B h) (ec53842_526_1_11279 s B))))) (ec53842_526_1_10761 s genericMarker p B hB)) (ec53842_526_1_11289 s p B ec53842_526_1_6159 ec53842_526_1_6174 Bool.true Bool.true (ec53842_526_1_11289 s p B ec53842_526_1_5862 ec53842_526_1_5672 Bool.false Bool.true (ec53842_526_1_11282 s p B ec53842_526_1_5850 Bool.false (nat_lit 99) (ec53842_526_1_8856 s p B (ec53842_526_1_11273 s p) (ec53842_526_1_7430 s p) ec53842_526_1_4262 ec53842_526_1_5462 (ec53842_526_1_11280 s p B ec53842_526_1_2376 (ec53842_526_1_11273 s p) (ec53842_526_1_8653 s p B) (ec53842_526_1_9441 s p B)) (ec53842_526_1_8850 s p B (ec53842_526_1_11271 s p) (ec53842_526_1_6932 s) ec53842_526_1_4319 ec53842_526_1_4407 (ec53842_526_1_11281 s p B ec53842_526_1_2503 (ec53842_526_1_11271 s p) (ec53842_526_1_8688 s p B) (ec53842_526_1_9372 s p B)) (ec53842_526_1_11281 s p B ec53842_526_1_2605 (ec53842_526_1_6932 s) (ec53842_526_1_8717 s p B) (ec53842_526_1_9280 s p B))) (ec53842_526_1_7499 s p (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11275 s p) (ec53842_526_1_11277 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11270 s B) (ec53842_526_1_11275 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11270 s B) (ec53842_526_1_11279 s B)) (ec53842_526_1_11292 s p B h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_526_1_11275 s p) (ec53842_526_1_11277 s p) (ec53842_526_1_7150 s p)))))) (ec53842_526_1_10182 s p B hB)) (ec53842_526_1_11095 s genericMarker p B hB)))))))) (ec53842_526_1_11283 s p B ec53842_526_1_2615 Bool.true (nat_lit 3245145922502979909702557658971843133439) (ec53842_526_1_11291 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2516 (ec53842_526_1_11285 s p B) (ec53842_526_1_11290 s p B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_526_1_11288 s p B ec53842_526_1_2919 ec53842_526_1_4424 Bool.false Bool.true (ec53842_526_1_11283 s p B ec53842_526_1_2775 Bool.false (nat_lit 1638399) (ec53842_526_1_8426 s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_2686 (ec53842_526_1_11285 s p B) (ec53842_526_1_11284 s p B ec53842_526_1_154 ec53842_526_1_513 ec53842_526_1_1004 (ec53842_526_1_9472 s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_526_1_11283 s p B ec53842_526_1_4325 Bool.true (nat_lit 32767) (ec53842_526_1_11291 s p B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2821 ec53842_526_1_2669 (ec53842_526_1_8432 s p B ec53842_526_1_1638 ec53842_526_1_2749 (nat_lit 100) (ec53842_526_1_11287 s p B ec53842_526_1_278 ec53842_526_1_1638 ec53842_526_1_1843 (ec53842_526_1_11286 s p B))) (ec53842_526_1_8460 s p B (nat_lit 70) (ec53842_526_1_11290 s p B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)))) (ec53842_526_1_9771 s p B)) (ec53842_526_1_10774 s genericMarker p hp B hB)) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11294 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7235 s p (ec53842_526_1_6844 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B)) (ec53842_526_1_11293 s genericMarker p hp B hB)

private theorem ec53842_526_1_11295_s841_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6757 s p B (ec53842_526_1_6715 s p B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_6757 s p B (ec53842_526_1_6715 s p B)) (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B)) (@id (@Eq Prop (ec53842_526_1_6757 s p B (ec53842_526_1_6715 s p B)) (ec53842_526_1_7235 s p (ec53842_526_1_6844 s B))) (@ec53842_526_1_117 (ec53842_526_1_6757 s p B) (ec53842_526_1_7235 s p) (ec53842_526_1_6715 s p B) (ec53842_526_1_6844 s B) (@ec53842_526_1_178 (ec53842_526_1_6648 s p B) (ec53842_526_1_7187 s p) ec53842_526_1_16 (ec53842_526_1_8148 s p B)) (@ec53842_526_1_91 (ec53842_526_1_6550 s p B) (ec53842_526_1_6802 s B) Real.exp (ec53842_526_1_6441 s B)))) (ec53842_526_1_11294 s genericMarker p hp B hB)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11295_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11295_s841_oai
