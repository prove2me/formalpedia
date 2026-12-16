-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23531_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:51:43.15172+00:00
-- url     : https://prove2.me/submissions/39cf0a8e-c13a-4e7c-b169-7f772d3269e1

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
local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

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

theorem nat_ceil (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ (⌈x⌉₊ : ℝ) < (max x 0) +ₗ 1 ∧
    (x ≤ 0 → (⌈x⌉₊ : ℝ) = 0) := by
  refine ⟨Nat.le_ceil _, ?_, fun h => by simp [Nat.ceil_eq_zero.mpr h]⟩
  rcases le_total x 0 with h|h
  · simp [Nat.ceil_eq_zero.mpr h, max_eq_right h, RealTerm.add]
  · rw [max_eq_left h]; exact Nat.ceil_lt_add_one h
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

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_333 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_458 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec53842_1252_1_520 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  ec53842_1252_1_333 (nat_lit 0)

private theorem ec53842_1252_1_564 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_1252_1_520 (nat_lit 0)

private theorem ec53842_1252_1_587 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec53842_1252_1_520 (nat_lit 64)

private theorem ec53842_1252_1_588 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec53842_1252_1_368 (nat_lit 8)

private theorem ec53842_1252_1_593 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_368 (nat_lit 1)

private theorem ec53842_1252_1_601 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_458 (nat_lit 1)

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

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

private theorem ec53842_1252_1_910 :
    ∀ (y : Real), @LE.le Real Real.instLE ec53842_1252_1_576 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec53842_1252_1_576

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

private theorem ec53842_1252_1_1321 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 → @LE.le Real Real.instLE ec53842_1252_1_859 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859

private theorem ec53842_1252_1_1366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_1252_1_1123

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

private theorem ec53842_1252_1_1639 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_1252_1_1123 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1665 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_1252_1_1221), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 s ec53842_1252_1_1221 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec53842_1252_1_1221

private theorem ec53842_1252_1_1675 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1680 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1704 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) ec53842_1252_1_1066), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 s ec53842_1252_1_1066 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8388872) ec53842_1252_1_1066

private theorem ec53842_1252_1_1737 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s ec53842_1252_1_1123 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1756 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_1252_1_1123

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

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_2414 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

private theorem ec53842_1252_1_2425 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s ec53842_1252_1_2246 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

private theorem ec53842_1252_1_2479 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

private theorem ec53842_1252_1_2483 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

private theorem ec53842_1252_1_2490 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246

private theorem ec53842_1252_1_2930 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_2973 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3019 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2771 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3060 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s ec53842_1252_1_2771 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_3923 :
    @LE.le Real Real.instLE ec53842_1252_1_3781 ec53842_1252_1_3781 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_1252_1_3781

private theorem ec53842_1252_1_3967 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 n x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec53842_1252_1_3781

private theorem ec53842_1252_1_3972 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec53842_1252_1_3781

private theorem ec53842_1252_1_3977 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2752 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_1252_1_3985 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 → @LT.lt Real Real.instLT ec53842_1252_1_3781 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781

private theorem ec53842_1252_1_3987 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_1252_1_3781 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_1252_1_3781) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_1252_1_3781) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_1252_1_3781 (nat_lit 1048576)

private theorem ec53842_1252_1_3999 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 2)

private theorem ec53842_1252_1_4066 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 1)

private theorem ec53842_1252_1_4069 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 1)

private theorem ec53842_1252_1_4084 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 0)

private theorem ec53842_1252_1_4130 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 2)

private theorem ec53842_1252_1_4133 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 0)

private theorem ec53842_1252_1_4544 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

private theorem ec53842_1252_1_4591 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

private theorem ec53842_1252_1_4638 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s ec53842_1252_1_4463 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

private theorem ec53842_1252_1_4650 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 ec53842_1252_1_3781 → @LT.lt Real Real.instLT ec53842_1252_1_3781 c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  ec53842_1252_1_1290 ec53842_1252_1_3781

private theorem ec53842_1252_1_4658 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4463 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463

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

private theorem ec53842_1252_1_5036 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5039 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_502 ec53842_1252_1_4340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5160 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5637 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171 ec53842_1252_1_378 ec53842_1252_1_5171 :=
  ec53842_1252_1_803 ec53842_1252_1_5171

private theorem ec53842_1252_1_5720 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  ec53842_1252_1_789 ec53842_1252_1_5171

private theorem ec53842_1252_1_5734 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  ec53842_1252_1_755 ec53842_1252_1_5171

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6147 :
    @LE.le Real Real.instLE ec53842_1252_1_2752 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_6167 :
    @LE.le Real Real.instLE ec53842_1252_1_576 ec53842_1252_1_2752 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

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

private theorem ec53842_1252_1_6595 :
    ∀ (c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c)

private theorem ec53842_1252_1_7358 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 ec53842_1252_1_708 ec53842_1252_1_6868 :=
  ec53842_1252_1_1307 ec53842_1252_1_6868

private theorem ec53842_1252_1_7397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 d t :=
  ec53842_1252_1_1109 ec53842_1252_1_6868

private theorem ec53842_1252_1_7403 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  ec53842_1252_1_1201 ec53842_1252_1_6868

private theorem ec53842_1252_1_7412 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  ec53842_1252_1_1117 ec53842_1252_1_6868

private theorem ec53842_1252_1_7433 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7369 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7369 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7369 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_7369

private theorem ec53842_1252_1_7437 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7369 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7369 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_7369

private theorem ec53842_1252_1_7656 :
    ∀ (i : Nat), ec53842_1252_1_4509 i → ec53842_1252_1_4509 i :=
  @ec53842_1252_1_429 ec53842_1252_1_4509 ec53842_1252_1_5028

private theorem ec53842_1252_1_7690 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_7702 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_7711 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) ec53842_1252_1_378 (ec53842_1252_1_7404 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_7404 c)

private theorem ec53842_1252_1_7811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 :=
  ec53842_1252_1_976 ec53842_1252_1_2752 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_1252_1_6167

private theorem ec53842_1252_1_8659 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1201 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8663 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) d t :=
  fun (c : Nat) ↦ ec53842_1252_1_1109 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8677 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1117 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8679 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_708 (ec53842_1252_1_8414 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_1307 (ec53842_1252_1_8414 c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8692 :
    ∀ (c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_8670 c)

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8713 :
    ∀ (c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_8670 c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_8670 c) (Nat.add k l) Bool.false :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_8670 c)

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_9270 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_2622) ec53842_1252_1_3781 :=
  (ec53842_1252_1_3987 ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_1252_1_3781 ec53842_1252_1_960 ec53842_1252_1_2835 ec53842_1252_1_3923)).1

private theorem ec53842_1252_1_9394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171 ec53842_1252_1_85 ec53842_1252_1_1697 :=
  ec53842_1252_1_826 ec53842_1252_1_5171 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637

private theorem ec53842_1252_1_10077 :
    ∀ (c : Nat), @LE.le Real Real.instLE ec53842_1252_1_3781 (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_6539 c ec53842_1252_1_3781 (ec53842_1252_1_4147 c) (ec53842_1252_1_6537 c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 ec53842_1252_1_346 ec53842_1252_1_4299 :=
  ec53842_1252_1_7397 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358

private theorem ec53842_1252_1_10580 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_7404 c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_7404 c) ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_10964 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (c : Nat) ↦ ec53842_1252_1_8663 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)

private theorem ec53842_1252_1_10994 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 ec53842_1252_1_30 ec53842_1252_1_1371 :=
  ec53842_1252_1_7397 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432

private theorem ec53842_1252_1_11239 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_8414 c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (c : Nat) ↦ ec53842_1252_1_8663 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c)

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11611 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 (ec53842_1252_1_794 ec53842_1252_1_5171 ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_5684) (ec53842_1252_1_5734 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5684 ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5684 ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5684 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5684) (ec53842_1252_1_5720 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9394) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5684 ec53842_1252_1_965 ec53842_1252_1_3781 ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5684 ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_5734 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9394)) (ec53842_1252_1_5720 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637) (ec53842_1252_1_3987 ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_1252_1_3781 ec53842_1252_1_960 ec53842_1252_1_2835 ec53842_1252_1_3923)).1)))

private theorem ec53842_1252_1_11666 :
    ∀ (c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) (ec53842_1252_1_794 (ec53842_1252_1_7404 c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_6461 c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_7712 c)) (ec53842_1252_1_7702 c ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_7712 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_7712 c)) (ec53842_1252_1_7690 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10580 c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_965 (ec53842_1252_1_6461 c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7712 c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_7702 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_10580 c))) (ec53842_1252_1_7690 c ec53842_1252_1_85 (ec53842_1252_1_6461 c) ec53842_1252_1_1697 (ec53842_1252_1_7711 c)) (ec53842_1252_1_6569 c ec53842_1252_1_576 (ec53842_1252_1_6539 c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_10077 c))).1)))

private theorem ec53842_1252_1_11685 :
    @LE.le Real Real.instLE ec53842_1252_1_914 ec53842_1252_1_3781 :=
  ec53842_1252_1_1061 ec53842_1252_1_6868 ec53842_1252_1_5748 ec53842_1252_1_914 ec53842_1252_1_3781 ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_7369 ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_7403 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_1252_1_10994)) (ec53842_1252_1_7412 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_7369 ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_7369 ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_7433 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_7437 ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_7412 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_1252_1_10994)) (ec53842_1252_1_7403 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432) ec53842_1252_1_6107)) (ec53842_1252_1_7433 ec53842_1252_1_2894 ec53842_1252_1_3781 ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_7437 ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_7412 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432)) (ec53842_1252_1_7403 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358) ec53842_1252_1_9270))

private theorem ec53842_1252_1_11730 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_239 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_3999 (ec53842_1252_1_239 k)

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11771 :
    ∀ (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d ec53842_1252_1_513)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513)) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d ec53842_1252_1_513

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11843 :
    ∀ (s : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (ec53842_1252_1_239 s) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11893 :
    ∀ (k : Nat), ec53842_1252_1_3996 (ec53842_1252_1_239 k) → ec53842_1252_1_3996 (ec53842_1252_1_239 k) :=
  fun (k : Nat) ↦ @id (ec53842_1252_1_3996 (ec53842_1252_1_239 k))

private theorem ec53842_1252_1_11918 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_239 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11831 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11941 :
    ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) :=
  fun (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11778 d)).2

private theorem ec53842_1252_1_11945 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_576 (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_994 (ec53842_1252_1_11873 d)

private theorem ec53842_1252_1_11946 :
    ∀ (s : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_11868 s) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_11989 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_11842 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_4066 (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12001 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4130 (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12003 :
    ∀ (k d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_11778 d) k)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) k) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_11778 d) k

private theorem ec53842_1252_1_12027 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_11868 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  fun (s : Nat) ↦ ec53842_1252_1_588 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12052 :
    ∀ (s : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_11923 s) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12053 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).2

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12078 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_11842 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_12167 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11873 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1812 (ec53842_1252_1_11873 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12186 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12214 :
    ∀ (k s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12300 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11842 k)).2.1

private theorem ec53842_1252_1_12311 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (ec53842_1252_1_12130 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4069 (ec53842_1252_1_12130 k)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12326 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12130 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_4084 (ec53842_1252_1_12130 k)

private theorem ec53842_1252_1_12335 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LE.le Real Real.instLE (ec53842_1252_1_11873 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast k) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_1252_1_11873 d) k).2

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12356 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_587 (ec53842_1252_1_12130 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12362 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12130 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12385 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11998 k d)) (@Nat.cast Real Real.instNatCast s) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_1252_1_11998 k d) s hs

private theorem ec53842_1252_1_12387 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).1

private theorem ec53842_1252_1_12401 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12130 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_12130 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_12405 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_859 (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1321 (ec53842_1252_1_12212 d) ec53842_1252_1_1806

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12427 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12212 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1799 (ec53842_1252_1_12212 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12473 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).2.1

private theorem ec53842_1252_1_12476 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_507 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12478 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_536 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12504 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (ec53842_1252_1_12400 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4133 (ec53842_1252_1_12400 k)

private theorem ec53842_1252_1_12517 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11923 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11923 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_11923 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_593 (ec53842_1252_1_11923 s) (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12536 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12476 s).1

private theorem ec53842_1252_1_12559 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12478 s).1

private theorem ec53842_1252_1_12570 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_456)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_456 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_456 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_1252_1_12574 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12476 s).2.1

private theorem ec53842_1252_1_12580 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12478 s).2.1

private theorem ec53842_1252_1_12587 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1439 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12591 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1590 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12599 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1414 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12615 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))))))) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)

private theorem ec53842_1252_1_12632 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12400 k) → @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4650 (ec53842_1252_1_12400 k) ec53842_1252_1_11685

private theorem ec53842_1252_1_12634 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12514 d)

private theorem ec53842_1252_1_12651 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) ec53842_1252_1_744 (ec53842_1252_1_12514 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12514 d)

private theorem ec53842_1252_1_12658 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12514 d)

private theorem ec53842_1252_1_12660 :
    ∀ (k d s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12671 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12514 d)

private theorem ec53842_1252_1_12682 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1665 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12691 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).1

private theorem ec53842_1252_1_12715 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1704 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12716 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1758 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12749 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12638 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12638 d)

private theorem ec53842_1252_1_12752 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_11923 s) (ec53842_1252_1_12113 s) → False) → @LT.lt Real Real.instLT (ec53842_1252_1_12113 s) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_12052 s (ec53842_1252_1_12113 s)

private theorem ec53842_1252_1_12763 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12638 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12638 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12638 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12638 d)

private theorem ec53842_1252_1_12772 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1530 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12790 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1675 (ec53842_1252_1_12607 k)

private theorem ec53842_1252_1_12799 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12623 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12623 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12623 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12623 d)

private theorem ec53842_1252_1_12809 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12623 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12623 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12623 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12623 d)

private theorem ec53842_1252_1_12826 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12768 d)

private theorem ec53842_1252_1_12832 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12768 d)

private theorem ec53842_1252_1_12843 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12861 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12481 k d) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12481 k d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12481 k d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_12481 k d)).2.1

private theorem ec53842_1252_1_12864 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12868 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) ec53842_1252_1_744 (ec53842_1252_1_12768 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12768 d)

private theorem ec53842_1252_1_12869 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12870 :
    ∀ (k d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12615 k d).2.2.2.2

private theorem ec53842_1252_1_12879 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12785 k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add k_1 l) Bool.false :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12785 k)

private theorem ec53842_1252_1_12893 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12768 d)

private theorem ec53842_1252_1_12899 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1475 (ec53842_1252_1_12875 d)

private theorem ec53842_1252_1_12912 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1635 (ec53842_1252_1_12875 d)

private theorem ec53842_1252_1_12928 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12827 d)

private theorem ec53842_1252_1_12938 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1472 (ec53842_1252_1_12875 d)

private theorem ec53842_1252_1_12960 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12827 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12827 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12827 d)

private theorem ec53842_1252_1_12974 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1181 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1556 (ec53842_1252_1_12875 d)

private theorem ec53842_1252_1_12993 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12827 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12827 d)

private theorem ec53842_1252_1_12997 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11923 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11923 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 15000))).1

private theorem ec53842_1252_1_12998 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).2.1 (ec53842_1252_1_11996 s).1

private theorem ec53842_1252_1_13003 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d)

private theorem ec53842_1252_1_13065 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12898 d)

private theorem ec53842_1252_1_13100 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12898 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12898 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12898 d)

private theorem ec53842_1252_1_13111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11730 k (ec53842_1252_1_11893 k (ec53842_1252_1_7656 k (ec53842_1252_1_11848 ι ec_h0 C c S k genericMarker).2.2))

private theorem ec53842_1252_1_13138 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1756 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13151 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1680 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13167 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1737 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13174 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1366 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13182 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules k).1

private theorem ec53842_1252_1_13188 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12870 k d).2.2.2.2.2.2.1

private theorem ec53842_1252_1_13189 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13202 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13206 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13217 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13226 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13227 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_3864 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_2343 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_3864 ec53842_1252_1_2343) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_3864 ec53842_1252_1_2343 Bool.true Bool.true

private theorem ec53842_1252_1_13232 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_6653 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_6653 c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c) k (ec53842_1252_1_11933 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13319 :
    ∀ (k d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13329 :
    ∀ (k d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12077 k d) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) :=
  fun (k d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_239 s) (ec53842_1252_1_12385 k d s hs)

private theorem ec53842_1252_1_13331 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12400 k) ec53842_1252_1_3983) → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945) (ec53842_1252_1_12400 k) ec53842_1252_1_3983

private theorem ec53842_1252_1_13363 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11989 k (ec53842_1252_1_13111 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13397 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_1252_1_3399) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_3399 Bool.true (nat_lit 9)

private theorem ec53842_1252_1_13404 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12077 k d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12116 k d)) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_12077 k d) (ec53842_1252_1_12116 k d) (ec53842_1252_1_12003 k d)

private theorem ec53842_1252_1_13425 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3797 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_2559 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_3797 ec53842_1252_1_2559) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_3797 ec53842_1252_1_2559 Bool.true Bool.true

private theorem ec53842_1252_1_13513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6548 c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13232 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13715 :
    ∀ (s : Nat), (ec53842_1252_1_11986 s (ec53842_1252_1_12113 s) → @LE.le Real Real.instLE (ec53842_1252_1_12175 s) (ec53842_1252_1_12403 s)) → @LT.lt Real Real.instLT (ec53842_1252_1_12403 s) (ec53842_1252_1_12175 s) → ec53842_1252_1_11986 s (ec53842_1252_1_12113 s) → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_11986 s (ec53842_1252_1_12113 s)) (ec53842_1252_1_12175 s) (ec53842_1252_1_12403 s)

private theorem ec53842_1252_1_13756 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6595 c (ec53842_1252_1_239 k) (ec53842_1252_1_11666 c) (ec53842_1252_1_6584 c (nat_lit 3) (ec53842_1252_1_239 k) (ec53842_1252_1_13232 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_13810 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_6461 c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6548 c (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13513 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6584 c (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13513 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13848 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) ec53842_1252_1_519 (ec53842_1252_1_12217 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12658 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)

private theorem ec53842_1252_1_13879 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_769 (ec53842_1252_1_12176 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12587 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12176 d) (ec53842_1252_1_12682 d)

private theorem ec53842_1252_1_13948 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_698 ec53842_1252_1_5611 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)

private theorem ec53842_1252_1_13954 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2246 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2483 (ec53842_1252_1_13945 k s)

private theorem ec53842_1252_1_13959 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) d t :=
  fun (k s : Nat) ↦ ec53842_1252_1_2490 (ec53842_1252_1_13945 k s)

private theorem ec53842_1252_1_13969 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14458752802590964930269699481200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14458752802590964930269699481200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14458752802590964930269699481200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2246 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2414 (ec53842_1252_1_13945 k s)

private theorem ec53842_1252_1_13979 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_2425 (ec53842_1252_1_13945 k s)

private theorem ec53842_1252_1_14004 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14006 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14009 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14010 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14021 :
    ∀ (k s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14026 :
    ∀ (k s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13973 k s)

private theorem ec53842_1252_1_14105 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) ec53842_1252_1_519 (ec53842_1252_1_12582 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12826 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)

private theorem ec53842_1252_1_14109 :
    ∀ (k s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) ec53842_1252_1_576 ec53842_1252_1_2453 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13973 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_2453) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14009 k s ec53842_1252_1_576 ec53842_1252_1_2453

private theorem ec53842_1252_1_14166 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_647 (ec53842_1252_1_12722 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12899 d ec53842_1252_1_647 ec53842_1252_1_2752 (ec53842_1252_1_12722 d) (ec53842_1252_1_12938 d)

private theorem ec53842_1252_1_14276 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) ec53842_1252_1_62 ec53842_1252_1_3125 :=
  fun (d : Nat) ↦ ec53842_1252_1_12658 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)

private theorem ec53842_1252_1_14292 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2312 d) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)

private theorem ec53842_1252_1_14296 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_715 (ec53842_1252_1_12984 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)

private theorem ec53842_1252_1_14298 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) d t :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)

private theorem ec53842_1252_1_14300 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629174771724000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629174771724000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629174771724000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2312 d) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)

private theorem ec53842_1252_1_14302 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)

private theorem ec53842_1252_1_14303 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_387 ec53842_1252_1_4307 :=
  fun (d : Nat) ↦ ec53842_1252_1_12587 d ec53842_1252_1_387 (ec53842_1252_1_11873 d) ec53842_1252_1_4307 (ec53842_1252_1_13879 d)

private theorem ec53842_1252_1_14312 :
    ∀ (k s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14315 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14316 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14328 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_493 ec53842_1252_1_3128 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)

private theorem ec53842_1252_1_14336 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14346 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14349 :
    ∀ (k s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_14291 k s)

private theorem ec53842_1252_1_14384 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6595 c (ec53842_1252_1_12169 k) (ec53842_1252_1_11666 c) (ec53842_1252_1_6584 c (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13810 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14390 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_6461 c) (ec53842_1252_1_12414 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_6584 c (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_6548 c (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13810 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14396 :
    ∀ (k s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) ec53842_1252_1_576 ec53842_1252_1_2397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14291 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_2397) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14336 k s ec53842_1252_1_576 ec53842_1252_1_2397

private theorem ec53842_1252_1_14428 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_6595 c (ec53842_1252_1_11895 k) (ec53842_1252_1_11666 c) (ec53842_1252_1_13820 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14639 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_150 ec53842_1252_1_1392 :=
  fun (d : Nat) ↦ ec53842_1252_1_12587 d ec53842_1252_1_150 ec53842_1252_1_2622 ec53842_1252_1_1392 (ec53842_1252_1_14303 d)

private theorem ec53842_1252_1_14669 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) ec53842_1252_1_62 (ec53842_1252_1_12541 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12826 d ec53842_1252_1_62 ec53842_1252_1_859 (ec53842_1252_1_12541 d) (ec53842_1252_1_14105 d)

private theorem ec53842_1252_1_14681 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_144 ec53842_1252_1_1547 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)

private theorem ec53842_1252_1_14730 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_464 (ec53842_1252_1_12612 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12899 d ec53842_1252_1_464 ec53842_1252_1_859 (ec53842_1252_1_12612 d) (ec53842_1252_1_14166 d)

private theorem ec53842_1252_1_14778 :
    ∀ (k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) d_1 t :=
  fun (k d s : Nat) ↦ ec53842_1252_1_3060 (ec53842_1252_1_14768 k d s)

private theorem ec53842_1252_1_14781 :
    ∀ (k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2771 d_1) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_3019 (ec53842_1252_1_14768 k d s)

private theorem ec53842_1252_1_14786 :
    ∀ (k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 d_1) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_2930 (ec53842_1252_1_14768 k d s)

private theorem ec53842_1252_1_14787 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_3102 (ec53842_1252_1_14768 k d s)

private theorem ec53842_1252_1_14799 :
    ∀ (k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14800 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.false :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14802 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.true :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14803 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.false :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14817 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14818 :
    ∀ (k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14821 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14822 :
    ∀ (k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_14783 k d s)

private theorem ec53842_1252_1_14897 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_406 (ec53842_1252_1_12819 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)

private theorem ec53842_1252_1_14915 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1066 (nat_lit 1)) :=
  fun (k : Nat) ↦ ec53842_1252_1_12790 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k)

private theorem ec53842_1252_1_15051 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) ec53842_1252_1_4459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add ec53842_1252_1_2229 ec53842_1252_1_4459) (Bool.or Bool.true Bool.false) :=
  fun (d : Nat) ↦ ec53842_1252_1_12928 d ec53842_1252_1_2229 ec53842_1252_1_4459 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12827 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12993 d) (ec53842_1252_1_12832 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)) ec53842_1252_1_7811)

private theorem ec53842_1252_1_15113 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_69 (ec53842_1252_1_12502 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12899 d ec53842_1252_1_69 ec53842_1252_1_576 (ec53842_1252_1_12502 d) (ec53842_1252_1_14730 d)

private theorem ec53842_1252_1_15184 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_2057 (ec53842_1252_1_13703 k s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_2057 (ec53842_1252_1_12169 k) (ec53842_1252_1_13703 k s) (ec53842_1252_1_13979 k s)

private theorem ec53842_1252_1_15220 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_315 (ec53842_1252_1_12795 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15226 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 ec53842_1252_1_315) :=
  fun (k : Nat) ↦ ec53842_1252_1_13174 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15255 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) ec53842_1252_1_5733 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add ec53842_1252_1_1970 ec53842_1252_1_5733) (Bool.or Bool.false Bool.true) :=
  fun (d : Nat) ↦ ec53842_1252_1_12928 d ec53842_1252_1_1970 ec53842_1252_1_5733 Bool.false Bool.true (ec53842_1252_1_12960 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_12993 d) (ec53842_1252_1_12832 d ec53842_1252_1_62 ec53842_1252_1_859 (ec53842_1252_1_12541 d) (ec53842_1252_1_14105 d)) ec53842_1252_1_1806)

private theorem ec53842_1252_1_15289 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d)) ec53842_1252_1_6593 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12768 d) ec53842_1252_1_6593 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12212 d) (nat_lit 0) ec53842_1252_1_1097 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12827 d)) (ec53842_1252_1_12893 d (nat_lit 1) (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14669 d)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15290 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.mul (Nat.succ (nat_lit 2097087)) ec53842_1252_1_2080) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12869 k ec53842_1252_1_2080 Bool.true (nat_lit 2097087) (ec53842_1252_1_12843 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12785 k)) (ec53842_1252_1_14915 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15322 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_1945 (ec53842_1252_1_13967 k s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_1945 (ec53842_1252_1_12169 k) (ec53842_1252_1_13967 k s) (ec53842_1252_1_14302 k s)

private theorem ec53842_1252_1_15403 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_2041 ec53842_1252_1_2530) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12843 k ec53842_1252_1_914 (ec53842_1252_1_12400 k) ec53842_1252_1_2041 ec53842_1252_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_576 ec53842_1252_1_1752 (nat_lit 2097152) (ec53842_1252_1_12772 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k))) (ec53842_1252_1_12790 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k))

private theorem ec53842_1252_1_15429 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_1624 (ec53842_1252_1_13434 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_1624 (ec53842_1252_1_11895 k) (ec53842_1252_1_13434 s) (ec53842_1252_1_15184 k s)

private theorem ec53842_1252_1_15437 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_1252_1_2256) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_2256 Bool.true (nat_lit 20971071) (ec53842_1252_1_13202 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13176 k)) (ec53842_1252_1_15226 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15599 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_7957 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1592 (ec53842_1252_1_12607 k) ec53842_1252_1_7957 ec53842_1252_1_3983 (ec53842_1252_1_12400 k) ec53842_1252_1_3957 ec53842_1252_1_2484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_859 ec53842_1252_1_3056 ec53842_1252_1_1967 ec53842_1252_1_2517 (ec53842_1252_1_12790 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_2752 ec53842_1252_1_2168 (nat_lit 64) (ec53842_1252_1_12790 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)))) (ec53842_1252_1_12772 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15621 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2579 (ec53842_1252_1_14637 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2579 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14637 k d s) (ec53842_1252_1_14787 k d s)

private theorem ec53842_1252_1_15624 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_1770 (ec53842_1252_1_13724 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_1770 (ec53842_1252_1_11895 k) (ec53842_1252_1_13724 s) (ec53842_1252_1_15322 k s)

private theorem ec53842_1252_1_15629 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2246 ec53842_1252_1_1087) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13954 k s ec53842_1252_1_1087 (ec53842_1252_1_11878 s) (ec53842_1252_1_13153 s) (ec53842_1252_1_15429 k s)

private theorem ec53842_1252_1_15633 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_1087 (ec53842_1252_1_13153 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_1087 (ec53842_1252_1_11878 s) (ec53842_1252_1_13153 s) (ec53842_1252_1_15429 k s)

private theorem ec53842_1252_1_15733 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_3982 (ec53842_1252_1_12212 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add ec53842_1252_1_3464 ec53842_1252_1_1146) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12960 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3464 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12827 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1565 ec53842_1252_1_2333 (ec53842_1252_1_12893 d ec53842_1252_1_62 ec53842_1252_1_859 (ec53842_1252_1_12541 d) (ec53842_1252_1_14105 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12827 d) ec53842_1252_1_2752 ec53842_1252_1_1832 (nat_lit 1) (ec53842_1252_1_12893 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)))) (ec53842_1252_1_12832 d (nat_lit 1) (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14669 d))

private theorem ec53842_1252_1_15814 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_745 (ec53842_1252_1_12379 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_745 (ec53842_1252_1_12175 s) (ec53842_1252_1_12379 s) (ec53842_1252_1_15633 k s)

private theorem ec53842_1252_1_15865 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_5327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_5177 ec53842_1252_1_5327) (Bool.or Bool.false Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_5177 ec53842_1252_1_5327 Bool.false Bool.true (ec53842_1252_1_12864 k ec53842_1252_1_2221 ec53842_1252_1_3763 Bool.false Bool.false (ec53842_1252_1_12879 k ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1923 (nat_lit 0) (ec53842_1252_1_12772 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12785 k)) ec53842_1252_1_1813) (ec53842_1252_1_12869 k ec53842_1252_1_3538 Bool.false (nat_lit 63) (ec53842_1252_1_12879 k ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2183 ec53842_1252_1_1484 (ec53842_1252_1_12772 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)) (ec53842_1252_1_14915 k) ec53842_1252_1_6147)))

private theorem ec53842_1252_1_15866 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_1214 (ec53842_1252_1_13275 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_1214 (ec53842_1252_1_12120 s) (ec53842_1252_1_13275 s) (ec53842_1252_1_15624 k s)

private theorem ec53842_1252_1_15870 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_2241 ec53842_1252_1_1585) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13202 k ec53842_1252_1_914 (ec53842_1252_1_12414 k) ec53842_1252_1_2241 ec53842_1252_1_1585 (ec53842_1252_1_13226 k ec53842_1252_1_576 ec53842_1252_1_1894 (nat_lit 2097152) (ec53842_1252_1_13151 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k))) (ec53842_1252_1_13174 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k))

private theorem ec53842_1252_1_15923 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_470 ec53842_1252_1_4390 :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_470 (ec53842_1252_1_12209 s) ec53842_1252_1_4390 (ec53842_1252_1_15814 k s)

private theorem ec53842_1252_1_15941 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_8495 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1639 (ec53842_1252_1_13102 k) ec53842_1252_1_8495 ec53842_1252_1_3988 (ec53842_1252_1_12414 k) ec53842_1252_1_4213 ec53842_1252_1_1491 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2180 ec53842_1252_1_2590 (ec53842_1252_1_13174 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (ec53842_1252_1_13189 k ec53842_1252_1_2813 ec53842_1252_1_2467 (nat_lit 64) (ec53842_1252_1_13174 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)))) (ec53842_1252_1_13151 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15952 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2422 (ec53842_1252_1_14434 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2422 (ec53842_1252_1_12351 k d) (ec53842_1252_1_14434 k d s) (ec53842_1252_1_15621 k d s)

private theorem ec53842_1252_1_15956 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s) ec53842_1252_1_90 ec53842_1252_1_1591 :=
  fun (k s : Nat) ↦ ec53842_1252_1_13959 k s ec53842_1252_1_90 ec53842_1252_1_2813 ec53842_1252_1_1591 (ec53842_1252_1_15923 k s)

private theorem ec53842_1252_1_15960 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_746 (ec53842_1252_1_12630 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_746 (ec53842_1252_1_11878 s) (ec53842_1252_1_12630 s) (ec53842_1252_1_15866 k s)

private theorem ec53842_1252_1_15962 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2312 ec53842_1252_1_746) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14292 k s ec53842_1252_1_746 (ec53842_1252_1_11878 s) (ec53842_1252_1_12630 s) (ec53842_1252_1_15866 k s)

private theorem ec53842_1252_1_15995 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14458752802590964930269699481200) ec53842_1252_1_2246 (ec53842_1252_1_13945 k s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2246 (nat_lit 1)) :=
  fun (k s : Nat) ↦ ec53842_1252_1_13954 k s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14458752802590964930269699481200)) (ec53842_1252_1_15956 k s)

private theorem ec53842_1252_1_16024 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_419 ec53842_1252_1_4364 :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_419 (ec53842_1252_1_12209 s) ec53842_1252_1_4364 (ec53842_1252_1_15960 k s)

private theorem ec53842_1252_1_16048 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_5372 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_6039 ec53842_1252_1_5372) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_6039 ec53842_1252_1_5372 Bool.true Bool.true (ec53842_1252_1_13206 k ec53842_1252_1_2732 ec53842_1252_1_4512 Bool.false Bool.true (ec53842_1252_1_13217 k ec53842_1252_1_2377 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2245 (nat_lit 0) (ec53842_1252_1_13151 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13176 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13217 k ec53842_1252_1_4304 Bool.true (nat_lit 63) (ec53842_1252_1_13202 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2668 ec53842_1252_1_2302 (ec53842_1252_1_13226 k ec53842_1252_1_2813 ec53842_1252_1_2404 (nat_lit 10) (ec53842_1252_1_13151 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k))) (ec53842_1252_1_13189 k ec53842_1252_1_576 ec53842_1252_1_1907 (nat_lit 7) (ec53842_1252_1_15226 k)) ec53842_1252_1_11549)))

private theorem ec53842_1252_1_16073 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12514 d) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) (nat_lit 0) ec53842_1252_1_1565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12638 d)) (ec53842_1252_1_12634 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12763 d ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12638 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12749 d) (ec53842_1252_1_12671 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12763 d ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12638 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_12749 d) (ec53842_1252_1_12671 d (nat_lit 1) ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14276 d)) ec53842_1252_1_11554) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12638 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12638 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_12634 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)) (ec53842_1252_1_12634 d (nat_lit 1) ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14276 d))) (ec53842_1252_1_12671 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)) (ec53842_1252_1_11771 d))))

private theorem ec53842_1252_1_16080 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) ec53842_1252_1_114 ec53842_1252_1_1442 :=
  fun (k s : Nat) ↦ ec53842_1252_1_14298 k s ec53842_1252_1_114 ec53842_1252_1_2813 ec53842_1252_1_1442 (ec53842_1252_1_16024 k s)

private theorem ec53842_1252_1_16093 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2133 (ec53842_1252_1_14216 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2133 (ec53842_1252_1_12130 k) (ec53842_1252_1_14216 k d s) (ec53842_1252_1_15952 k d s)

private theorem ec53842_1252_1_16118 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13003 k d (ec53842_1252_1_12387 k d (ec53842_1252_1_16073 d)) (ec53842_1252_1_13319 k d)

private theorem ec53842_1252_1_16125 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2312 (nat_lit 1)) :=
  fun (k s : Nat) ↦ ec53842_1252_1_14292 k s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771724000)) (ec53842_1252_1_16080 k s)

private theorem ec53842_1252_1_16166 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 ec53842_1252_1_2078) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14786 k d s ec53842_1252_1_2078 (ec53842_1252_1_11842 k) (ec53842_1252_1_14128 k d s) (ec53842_1252_1_16093 k d s)

private theorem ec53842_1252_1_16167 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2078 (ec53842_1252_1_14128 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2078 (ec53842_1252_1_11842 k) (ec53842_1252_1_14128 k d s) (ec53842_1252_1_16093 k d s)

private theorem ec53842_1252_1_16178 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_12167 d (ec53842_1252_1_1568 (ec53842_1252_1_12523 d) ec53842_1252_1_8010 ec53842_1252_1_958 (ec53842_1252_1_11873 d) ec53842_1252_1_2022 ec53842_1252_1_2311 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12623 d) ec53842_1252_1_576 ec53842_1252_1_1698 (nat_lit 2) (ec53842_1252_1_12591 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14639 d))) (ec53842_1252_1_12599 d ec53842_1252_1_387 (ec53842_1252_1_11873 d) ec53842_1252_1_4307 (ec53842_1252_1_13879 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_12799 d ec53842_1252_1_2689 ec53842_1252_1_7032 Bool.false Bool.false (ec53842_1252_1_12809 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12623 d)) (ec53842_1252_1_12591 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12176 d) (ec53842_1252_1_12682 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12799 d ec53842_1252_1_3470 ec53842_1252_1_5304 Bool.false Bool.false (ec53842_1252_1_12809 d ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_2095 ec53842_1252_1_1963 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12623 d) ec53842_1252_1_576 ec53842_1252_1_1655 (nat_lit 2) (ec53842_1252_1_12599 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_1252_1_14639 d))) (ec53842_1252_1_12591 d ec53842_1252_1_150 ec53842_1252_1_2622 ec53842_1252_1_1392 (ec53842_1252_1_14303 d)) ec53842_1252_1_6107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12623 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_3869 ec53842_1252_1_2264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12623 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_2544 ec53842_1252_1_1990 (ec53842_1252_1_12599 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12176 d) (ec53842_1252_1_12682 d)) (ec53842_1252_1_12599 d ec53842_1252_1_150 ec53842_1252_1_2622 ec53842_1252_1_1392 (ec53842_1252_1_14303 d))) (ec53842_1252_1_12591 d ec53842_1252_1_387 (ec53842_1252_1_11873 d) ec53842_1252_1_4307 (ec53842_1252_1_13879 d)) (ec53842_1252_1_11771 d)))))

private theorem ec53842_1252_1_16215 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_1467 (ec53842_1252_1_13947 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_1467 (ec53842_1252_1_11852 s) (ec53842_1252_1_13947 k d) (ec53842_1252_1_16167 k d s)

private theorem ec53842_1252_1_16258 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_1055 (ec53842_1252_1_13576 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_1055 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13576 k d) (ec53842_1252_1_16215 k d s)

private theorem ec53842_1252_1_16300 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_681 (ec53842_1252_1_13022 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_681 (ec53842_1252_1_12446 d) (ec53842_1252_1_13022 k d) (ec53842_1252_1_16258 k d s)

private theorem ec53842_1252_1_16332 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_395 (ec53842_1252_1_12934 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_395 ec53842_1252_1_859 (ec53842_1252_1_12934 k d) (ec53842_1252_1_16300 k d s)

private theorem ec53842_1252_1_16353 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_279 ec53842_1252_1_1487 :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_279 (ec53842_1252_1_12769 k d) ec53842_1252_1_1487 (ec53842_1252_1_16332 k d s)

private theorem ec53842_1252_1_16372 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 (nat_lit 1)) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14786 k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316907814353778891874657632272)) (ec53842_1252_1_16353 k d s)

private theorem ec53842_1252_1_16395 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_3076) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_14783 k d s) ec53842_1252_1_576 ec53842_1252_1_3076 (nat_lit 1048576) (ec53842_1252_1_16372 k d s)

private theorem ec53842_1252_1_16449 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_14384 ι ec_h0 C c S k genericMarker)) (ec53842_1252_1_15941 k (ec53842_1252_1_16048 k (ec53842_1252_1_13425 k (ec53842_1252_1_13397 k (ec53842_1252_1_15870 k (ec53842_1252_1_1290 (ec53842_1252_1_6461 c) (ec53842_1252_1_12414 k) (ec53842_1252_1_1061 (ec53842_1252_1_8414 c) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_6461 c) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_8659 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11239 c))) (ec53842_1252_1_8677 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_8670 c) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_8713 c ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_8692 c ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_8677 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11239 c))) (ec53842_1252_1_8659 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c)) ec53842_1252_1_6107)) (ec53842_1252_1_8713 c ec53842_1252_1_2894 (ec53842_1252_1_6461 c) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_8692 c ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_8677 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10964 c))) (ec53842_1252_1_8659 c ec53842_1252_1_346 (ec53842_1252_1_6461 c) ec53842_1252_1_4299 (ec53842_1252_1_8679 c)) (ec53842_1252_1_6569 c ec53842_1252_1_2622 (ec53842_1252_1_6533 c ec53842_1252_1_960 ec53842_1252_1_2835 (ec53842_1252_1_10077 c))).1))) (ec53842_1252_1_14390 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15437 k)))))

private theorem ec53842_1252_1_17633 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_16118 k d

private theorem ec53842_1252_1_17642 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2579 (ec53842_1252_1_14637 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_15621 k d s

private theorem ec53842_1252_1_17643 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2078 (ec53842_1252_1_14128 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16167 k d s

private theorem ec53842_1252_1_17644 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_681 (ec53842_1252_1_13022 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16300 k d s

private theorem ec53842_1252_1_17645 :
    ∀ (k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2771 d_1) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14781 k d s

private theorem ec53842_1252_1_17647 :
    ∀ (k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14799 k d s

private theorem ec53842_1252_1_17648 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.true :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14802 k d s

private theorem ec53842_1252_1_17649 :
    ∀ (k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 d_1) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14786 k d s

private theorem ec53842_1252_1_17651 :
    ∀ (k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14818 k d s

private theorem ec53842_1252_1_17652 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_395 (ec53842_1252_1_12934 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16332 k d s

private theorem ec53842_1252_1_17653 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14817 k d s

private theorem ec53842_1252_1_17654 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.false :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14803 k d s

private theorem ec53842_1252_1_17655 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_3076) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16395 k d s

private theorem ec53842_1252_1_17656 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2422 (ec53842_1252_1_14434 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_15952 k d s

private theorem ec53842_1252_1_17657 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 ec53842_1252_1_2078) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16166 k d s

private theorem ec53842_1252_1_17658 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14821 k d s

private theorem ec53842_1252_1_17659 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14787 k d s

private theorem ec53842_1252_1_17660 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_1055 (ec53842_1252_1_13576 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16258 k d s

private theorem ec53842_1252_1_17661 :
    ∀ (k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14822 k d s

private theorem ec53842_1252_1_17662 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_1467 (ec53842_1252_1_13947 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_16215 k d s

private theorem ec53842_1252_1_17663 :
    ∀ (k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14783 k d s) (Nat.add k_1 l) Bool.false :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14800 k d s

private theorem ec53842_1252_1_17665 :
    ∀ (k s : Nat), Not (ec53842_1252_1_46 k s) → @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast s) (@Nat.cast Real Real.instNatCast k) :=
  fun (k s : Nat) (h : Not (ec53842_1252_1_46 k s)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe k s h).1

private theorem ec53842_1252_1_17666 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_13363 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_17667 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_46 k s) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_46 k s)) ↦ ec53842_1252_1_2973 (ec53842_1252_1_14768 k d s) ec53842_1252_1_11462 (ec53842_1252_1_17651 k d s ec53842_1252_1_10767 ec53842_1252_1_11244 Bool.true Bool.true (ec53842_1252_1_17651 k d s ec53842_1252_1_8114 ec53842_1252_1_9968 Bool.true Bool.false (ec53842_1252_1_17651 k d s ec53842_1252_1_6668 ec53842_1252_1_3565 Bool.true Bool.true (ec53842_1252_1_17648 k d s (ec53842_1252_1_11852 s) (ec53842_1252_1_11842 k) ec53842_1252_1_4105 ec53842_1252_1_4193 (ec53842_1252_1_17645 k d s ec53842_1252_1_1467 (ec53842_1252_1_11852 s) (ec53842_1252_1_17635 k d) (ec53842_1252_1_17643 k d s)) (ec53842_1252_1_17657 k d s) (ec53842_1252_1_11918 s (ec53842_1252_1_239 k) (ec53842_1252_1_17665 k s h) (ec53842_1252_1_12660 k d s (ec53842_1252_1_17633 k d) (ec53842_1252_1_12385 k d s hs)))) (ec53842_1252_1_17647 k d s ec53842_1252_1_3330 Bool.true (nat_lit 79226953588444722895649767423) (ec53842_1252_1_17648 k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_3076 (ec53842_1252_1_17658 k d s) (ec53842_1252_1_16372 k d s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_17651 k d s ec53842_1252_1_3969 ec53842_1252_1_9438 Bool.false Bool.false (ec53842_1252_1_17647 k d s ec53842_1252_1_3702 Bool.false (nat_lit 65535) (ec53842_1252_1_17663 k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_3503 (ec53842_1252_1_17658 k d s) (ec53842_1252_1_17649 k d s ec53842_1252_1_395 ec53842_1252_1_859 (ec53842_1252_1_17641 k d) (ec53842_1252_1_17644 k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_1252_1_17651 k d s ec53842_1252_1_6844 ec53842_1252_1_7388 Bool.false Bool.false (ec53842_1252_1_17663 k d s (ec53842_1252_1_17634 k d) (ec53842_1252_1_17638 k d) ec53842_1252_1_4549 ec53842_1252_1_3845 (ec53842_1252_1_17645 k d s ec53842_1252_1_2422 (ec53842_1252_1_17634 k d) (ec53842_1252_1_17646 k d s) (ec53842_1252_1_17642 k d s)) (ec53842_1252_1_17649 k d s ec53842_1252_1_1055 (ec53842_1252_1_17638 k d) (ec53842_1252_1_17639 k d) (ec53842_1252_1_17662 k d s)) (ec53842_1252_1_13404 k d)) (ec53842_1252_1_17663 k d s (ec53842_1252_1_17637 k d) (ec53842_1252_1_17634 k d) ec53842_1252_1_4826 ec53842_1252_1_4593 (ec53842_1252_1_17645 k d s ec53842_1252_1_2579 (ec53842_1252_1_17637 k d) (ec53842_1252_1_17650 k d s) (ec53842_1252_1_17659 k d s)) (ec53842_1252_1_17649 k d s ec53842_1252_1_2422 (ec53842_1252_1_17634 k d) (ec53842_1252_1_17646 k d s) (ec53842_1252_1_17642 k d s)) (ec53842_1252_1_12473 k d))))) (ec53842_1252_1_17651 k d s ec53842_1252_1_10664 ec53842_1252_1_10342 Bool.true Bool.true (ec53842_1252_1_17651 k d s ec53842_1252_1_8303 ec53842_1252_1_9557 Bool.true Bool.true (ec53842_1252_1_17647 k d s ec53842_1252_1_8180 Bool.true (nat_lit 65534) (ec53842_1252_1_17648 k d s (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_4670 ec53842_1252_1_6207 (ec53842_1252_1_17661 k d s (ec53842_1252_1_12130 k) ec53842_1252_1_4362 (nat_lit 65536) (ec53842_1252_1_17645 k d s ec53842_1252_1_2133 (ec53842_1252_1_12130 k) (ec53842_1252_1_17664 k d s) (ec53842_1252_1_17656 k d s))) (ec53842_1252_1_17653 k d s (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_4193 ec53842_1252_1_3257 (ec53842_1252_1_17657 k d s) (ec53842_1252_1_17655 k d s)) (ec53842_1252_1_12300 k (ec53842_1252_1_12186 k (ec53842_1252_1_12078 k (ec53842_1252_1_12001 k (ec53842_1252_1_13111 ι ec_h0 C c S k genericMarker))))))) (ec53842_1252_1_17651 k d s ec53842_1252_1_6469 ec53842_1252_1_7956 Bool.false Bool.true (ec53842_1252_1_17654 k d s (ec53842_1252_1_17638 k d) (ec53842_1252_1_11852 s) ec53842_1252_1_3949 ec53842_1252_1_3998 (ec53842_1252_1_17645 k d s ec53842_1252_1_1055 (ec53842_1252_1_17638 k d) (ec53842_1252_1_17639 k d) (ec53842_1252_1_17662 k d s)) (ec53842_1252_1_17649 k d s ec53842_1252_1_1467 (ec53842_1252_1_11852 s) (ec53842_1252_1_17635 k d) (ec53842_1252_1_17643 k d s)) (ec53842_1252_1_13329 k d s hs (ec53842_1252_1_17633 k d))) (ec53842_1252_1_17648 k d s (ec53842_1252_1_12973 k d) (ec53842_1252_1_12724 k d) ec53842_1252_1_3453 ec53842_1252_1_6615 (ec53842_1252_1_17661 k d s (ec53842_1252_1_17640 k d) ec53842_1252_1_3188 (nat_lit 65536) (ec53842_1252_1_17645 k d s ec53842_1252_1_279 (ec53842_1252_1_17640 k d) ec53842_1252_1_1487 (ec53842_1252_1_17652 k d s))) (ec53842_1252_1_17653 k d s (ec53842_1252_1_17637 k d) ec53842_1252_1_965 ec53842_1252_1_4733 ec53842_1252_1_3257 (ec53842_1252_1_17649 k d s ec53842_1252_1_2579 (ec53842_1252_1_17637 k d) (ec53842_1252_1_17650 k d s) (ec53842_1252_1_17659 k d s)) (ec53842_1252_1_17655 k d s)) (ec53842_1252_1_12861 k d (ec53842_1252_1_13182 k d (ec53842_1252_1_12405 d (ec53842_1252_1_11945 d (ec53842_1252_1_11941 d (ec53842_1252_1_16073 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))) (ec53842_1252_1_17651 k d s ec53842_1252_1_6540 ec53842_1252_1_9465 Bool.true Bool.false (ec53842_1252_1_17647 k d s ec53842_1252_1_6376 Bool.true (nat_lit 4294901759) (ec53842_1252_1_17648 k d s ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_3283 ec53842_1252_1_4477 (ec53842_1252_1_17661 k d s ec53842_1252_1_576 ec53842_1252_1_3050 (nat_lit 18446744073709551616) (ec53842_1252_1_17645 k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316907814353778891874657632272)) (ec53842_1252_1_16353 k d s))) (ec53842_1252_1_17649 k d s ec53842_1252_1_2133 (ec53842_1252_1_12130 k) (ec53842_1252_1_17664 k d s) (ec53842_1252_1_17656 k d s)) (ec53842_1252_1_12362 k (ec53842_1252_1_13331 k (ec53842_1252_1_12356 k (ec53842_1252_1_12401 k (ec53842_1252_1_12311 k (ec53842_1252_1_17666 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15599 k (ec53842_1252_1_15865 k (ec53842_1252_1_13227 k (ec53842_1252_1_15403 k (ec53842_1252_1_12632 k (ec53842_1252_1_12504 k (ec53842_1252_1_12326 k (ec53842_1252_1_17666 ι ec_h0 C c S k genericMarker))))) (ec53842_1252_1_15290 k)))))))) (ec53842_1252_1_17651 k d s ec53842_1252_1_7946 ec53842_1252_1_6150 Bool.false Bool.false (ec53842_1252_1_17647 k d s ec53842_1252_1_7871 Bool.false (nat_lit 65535) (ec53842_1252_1_17663 k d s (ec53842_1252_1_12902 k d) (ec53842_1252_1_17640 k d) ec53842_1252_1_6447 ec53842_1252_1_3226 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14783 k d s) (ec53842_1252_1_11842 k) (ec53842_1252_1_12446 d) ec53842_1252_1_4247 ec53842_1252_1_3725 (ec53842_1252_1_17645 k d s ec53842_1252_1_2078 (ec53842_1252_1_11842 k) (ec53842_1252_1_14128 k d s) (ec53842_1252_1_16093 k d s)) (ec53842_1252_1_17645 k d s ec53842_1252_1_681 (ec53842_1252_1_12446 d) (ec53842_1252_1_17636 k d) (ec53842_1252_1_17660 k d s))) (ec53842_1252_1_17649 k d s ec53842_1252_1_279 (ec53842_1252_1_17640 k d) ec53842_1252_1_1487 (ec53842_1252_1_17652 k d s)) (ec53842_1252_1_13188 k d (ec53842_1252_1_12691 k d (ec53842_1252_1_11843 s (ec53842_1252_1_239 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules s).1 (ec53842_1252_1_17665 k s h)) (ec53842_1252_1_15289 d (ec53842_1252_1_15255 d (ec53842_1252_1_15051 d (ec53842_1252_1_15733 d (ec53842_1252_1_16178 d))))))))) (ec53842_1252_1_17647 k d s ec53842_1252_1_5958 Bool.false (nat_lit 65535) (ec53842_1252_1_17654 k d s ec53842_1252_1_859 (ec53842_1252_1_12446 d) ec53842_1252_1_3515 ec53842_1252_1_3709 (ec53842_1252_1_17645 k d s ec53842_1252_1_395 ec53842_1252_1_859 (ec53842_1252_1_17641 k d) (ec53842_1252_1_17644 k d s)) (ec53842_1252_1_17649 k d s ec53842_1252_1_681 (ec53842_1252_1_12446 d) (ec53842_1252_1_17636 k d) (ec53842_1252_1_17660 k d s)) (ec53842_1252_1_12427 d (ec53842_1252_1_1444 (ec53842_1252_1_12875 d) ec53842_1252_1_8100 ec53842_1252_1_576 (ec53842_1252_1_12212 d) ec53842_1252_1_2055 ec53842_1252_1_1747 (ec53842_1252_1_12912 d ec53842_1252_1_69 ec53842_1252_1_576 (ec53842_1252_1_12502 d) (ec53842_1252_1_14730 d)) (ec53842_1252_1_12974 d (nat_lit 1) (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_15113 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_13065 d ec53842_1252_1_2552 ec53842_1252_1_7319 Bool.false Bool.false (ec53842_1252_1_13100 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_859 (nat_lit 0) ec53842_1252_1_2223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_12898 d)) (ec53842_1252_1_12912 d ec53842_1252_1_464 ec53842_1252_1_859 (ec53842_1252_1_12612 d) (ec53842_1252_1_14166 d)) ec53842_1252_1_1806) (ec53842_1252_1_13065 d ec53842_1252_1_3856 ec53842_1252_1_5254 Bool.false Bool.false (ec53842_1252_1_13100 d ec53842_1252_1_576 ec53842_1252_1_2752 ec53842_1252_1_1931 ec53842_1252_1_2412 (ec53842_1252_1_12974 d ec53842_1252_1_69 ec53842_1252_1_576 (ec53842_1252_1_12502 d) (ec53842_1252_1_14730 d)) (ec53842_1252_1_12912 d ec53842_1252_1_647 ec53842_1252_1_2752 (ec53842_1252_1_12722 d) (ec53842_1252_1_12938 d)) ec53842_1252_1_6167) (ec53842_1252_1_13100 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_4283 ec53842_1252_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12898 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_2334 ec53842_1252_1_2717 (ec53842_1252_1_12974 d ec53842_1252_1_464 ec53842_1252_1_859 (ec53842_1252_1_12612 d) (ec53842_1252_1_14166 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12898 d) ec53842_1252_1_2752 ec53842_1252_1_2427 (nat_lit 1) (ec53842_1252_1_12974 d ec53842_1252_1_647 ec53842_1252_1_2752 (ec53842_1252_1_12722 d) (ec53842_1252_1_12938 d)))) (ec53842_1252_1_12912 d (nat_lit 1) (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_15113 d)) (ec53842_1252_1_16178 d)))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_17668 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_46 k s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ @Classical.byContradiction (ec53842_1252_1_46 k s) (ec53842_1252_1_17667 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17669 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast k) (@Nat.cast Real Real.instNatCast s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe k s (ec53842_1252_1_17668 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17671 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_1252_1_239 k) (ec53842_1252_1_239 s) (ec53842_1252_1_17669 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17704 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12214 k s (ec53842_1252_1_13756 ι ec_h0 C c S k genericMarker) (ec53842_1252_1_17669 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17709 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17671 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_13756 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17735 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12559 s (ec53842_1252_1_17704 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17741 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12536 s (ec53842_1252_1_17704 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17782 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11923 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_11923 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_1252_1_11868 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12517 s (ec53842_1252_1_17741 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17784 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11881 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_11868 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec53842_1252_1_11881 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12027 s (ec53842_1252_1_11881 s) (ec53842_1252_1_17735 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17851 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12459 s) (ec53842_1252_1_12209 s) → ec53842_1252_1_11966 s (ec53842_1252_1_12193 s) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_11966 s (ec53842_1252_1_12193 s)) (ec53842_1252_1_12209 s) (ec53842_1252_1_12459 s) (ec53842_1252_1_17784 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17852 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12403 s) (ec53842_1252_1_12175 s) → ec53842_1252_1_11986 s (ec53842_1252_1_12113 s) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_13715 s (ec53842_1252_1_17782 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17900 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add ec53842_1252_1_3403 ec53842_1252_1_3339) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13973 k s) (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_3403 ec53842_1252_1_3339 (ec53842_1252_1_13969 k s ec53842_1252_1_1624 (ec53842_1252_1_11895 k) (ec53842_1252_1_13434 s) (ec53842_1252_1_15184 k s)) (ec53842_1252_1_15629 k s) (ec53842_1252_1_17709 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.mul (Nat.succ (nat_lit 2989999)) ec53842_1252_1_5697) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14021 k s ec53842_1252_1_5697 Bool.false (nat_lit 2989999) (ec53842_1252_1_17900 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add ec53842_1252_1_3537 ec53842_1252_1_2981) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14291 k s) (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_3537 ec53842_1252_1_2981 (ec53842_1252_1_14300 k s ec53842_1252_1_1770 (ec53842_1252_1_11895 k) (ec53842_1252_1_13724 s) (ec53842_1252_1_15322 k s)) (ec53842_1252_1_15962 k s) (ec53842_1252_1_17709 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17930 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.mul (Nat.succ (nat_lit 249)) ec53842_1252_1_5511) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14349 k s ec53842_1252_1_5511 Bool.false (nat_lit 249) (ec53842_1252_1_17920 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17976 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add ec53842_1252_1_5625 ec53842_1252_1_5893) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14026 k s ec53842_1252_1_5625 ec53842_1252_1_5893 Bool.false Bool.false (ec53842_1252_1_14021 k s ec53842_1252_1_5439 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_13973 k s) (ec53842_1252_1_12209 s) (ec53842_1252_1_12131 s) ec53842_1252_1_2887 ec53842_1252_1_3424 (ec53842_1252_1_13969 k s ec53842_1252_1_470 (ec53842_1252_1_12209 s) ec53842_1252_1_4390 (ec53842_1252_1_15814 k s)) (ec53842_1252_1_14009 k s (ec53842_1252_1_11878 s) ec53842_1252_1_3339 (nat_lit 100) (ec53842_1252_1_15629 k s)) (ec53842_1252_1_12580 s))) (ec53842_1252_1_17904 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17981 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) ec53842_1252_1_9129 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add ec53842_1252_1_8501 ec53842_1252_1_9129) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14026 k s ec53842_1252_1_8501 ec53842_1252_1_9129 Bool.false Bool.true (ec53842_1252_1_17976 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add ec53842_1252_1_5467 ec53842_1252_1_5739) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14312 k s ec53842_1252_1_5467 ec53842_1252_1_5739 Bool.false Bool.false (ec53842_1252_1_14349 k s ec53842_1252_1_5219 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14291 k s) (ec53842_1252_1_12131 s) (ec53842_1252_1_12209 s) ec53842_1252_1_3354 ec53842_1252_1_2755 (ec53842_1252_1_14346 k s (ec53842_1252_1_11878 s) ec53842_1252_1_3041 (nat_lit 100) (ec53842_1252_1_14300 k s ec53842_1252_1_746 (ec53842_1252_1_11878 s) (ec53842_1252_1_12630 s) (ec53842_1252_1_15866 k s))) (ec53842_1252_1_14292 k s ec53842_1252_1_419 (ec53842_1252_1_12209 s) ec53842_1252_1_4364 (ec53842_1252_1_15960 k s)) (ec53842_1252_1_12580 s))) (ec53842_1252_1_17930 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18017 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) ec53842_1252_1_9141 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add ec53842_1252_1_8344 ec53842_1252_1_9141) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14312 k s ec53842_1252_1_8344 ec53842_1252_1_9141 Bool.false Bool.true (ec53842_1252_1_18012 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18169 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add ec53842_1252_1_8501 ec53842_1252_1_9129) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17981 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_14026 k s ec53842_1252_1_7441 ec53842_1252_1_5608 Bool.true Bool.true (ec53842_1252_1_14021 k s ec53842_1252_1_7272 Bool.true (nat_lit 2989999) (ec53842_1252_1_14006 k s (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_3917 ec53842_1252_1_5264 (ec53842_1252_1_14010 k s (ec53842_1252_1_12169 k) ec53842_1252_1_3655 (nat_lit 65536) (ec53842_1252_1_13969 k s ec53842_1252_1_2057 (ec53842_1252_1_12169 k) (ec53842_1252_1_13703 k s) (ec53842_1252_1_13979 k s))) (ec53842_1252_1_14004 k s (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_3491 ec53842_1252_1_2674 (ec53842_1252_1_13954 k s ec53842_1252_1_1624 (ec53842_1252_1_11895 k) (ec53842_1252_1_13434 s) (ec53842_1252_1_15184 k s)) (ec53842_1252_1_14109 k s (nat_lit 1048576) (ec53842_1252_1_15995 k s))) (ec53842_1252_1_14428 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_14021 k s ec53842_1252_1_5388 Bool.true (nat_lit 195952639999) (ec53842_1252_1_14006 k s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_2620 ec53842_1252_1_3633 (ec53842_1252_1_14010 k s ec53842_1252_1_576 ec53842_1252_1_2429 (nat_lit 18446744073709551616) (ec53842_1252_1_13969 k s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14458752802590964930269699481200)) (ec53842_1252_1_15956 k s))) (ec53842_1252_1_13954 k s ec53842_1252_1_2057 (ec53842_1252_1_12169 k) (ec53842_1252_1_13703 k s) (ec53842_1252_1_13979 k s)) (ec53842_1252_1_16449 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_18209 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add ec53842_1252_1_8344 ec53842_1252_1_9141) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18017 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_14312 k s ec53842_1252_1_7440 ec53842_1252_1_5595 Bool.true Bool.true (ec53842_1252_1_14349 k s ec53842_1252_1_7317 Bool.true (nat_lit 249) (ec53842_1252_1_14316 k s (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_3867 ec53842_1252_1_5228 (ec53842_1252_1_14346 k s (ec53842_1252_1_12169 k) ec53842_1252_1_3641 (nat_lit 65536) (ec53842_1252_1_14300 k s ec53842_1252_1_1945 (ec53842_1252_1_12169 k) (ec53842_1252_1_13967 k s) (ec53842_1252_1_14302 k s))) (ec53842_1252_1_14315 k s (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_3431 ec53842_1252_1_2681 (ec53842_1252_1_14292 k s ec53842_1252_1_1770 (ec53842_1252_1_11895 k) (ec53842_1252_1_13724 s) (ec53842_1252_1_15322 k s)) (ec53842_1252_1_14396 k s (nat_lit 1048576) (ec53842_1252_1_16125 k s))) (ec53842_1252_1_14428 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_14349 k s ec53842_1252_1_5331 Bool.true (nat_lit 16383999) (ec53842_1252_1_14316 k s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_2582 ec53842_1252_1_3693 (ec53842_1252_1_14346 k s ec53842_1252_1_576 ec53842_1252_1_2474 (nat_lit 18446744073709551616) (ec53842_1252_1_14300 k s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629174771724000)) (ec53842_1252_1_16080 k s))) (ec53842_1252_1_14292 k s ec53842_1252_1_1945 (ec53842_1252_1_12169 k) (ec53842_1252_1_13967 k s) (ec53842_1252_1_14302 k s)) (ec53842_1252_1_16449 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_18256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13973 k s) (Nat.add ec53842_1252_1_8781 ec53842_1252_1_10526) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14026 k s ec53842_1252_1_8781 ec53842_1252_1_10526 Bool.true Bool.true (ec53842_1252_1_14026 k s ec53842_1252_1_2916 ec53842_1252_1_8031 Bool.true Bool.true (ec53842_1252_1_14021 k s ec53842_1252_1_2695 Bool.true (nat_lit 3614688200647741229236223999929) (ec53842_1252_1_14006 k s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_2453 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13973 k s)) (ec53842_1252_1_15995 k s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_14026 k s ec53842_1252_1_4759 ec53842_1252_1_5754 Bool.true Bool.false (ec53842_1252_1_14006 k s ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_2889 ec53842_1252_1_2718 (ec53842_1252_1_14010 k s ec53842_1252_1_2813 ec53842_1252_1_2570 (nat_lit 100) (ec53842_1252_1_13969 k s ec53842_1252_1_90 ec53842_1252_1_2813 ec53842_1252_1_1591 (ec53842_1252_1_15923 k s))) (ec53842_1252_1_14109 k s (nat_lit 70) (ec53842_1252_1_15995 k s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2) (ec53842_1252_1_14021 k s ec53842_1252_1_5540 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13973 k s) (ec53842_1252_1_12117 s) (ec53842_1252_1_12175 s) ec53842_1252_1_3386 ec53842_1252_1_3053 (ec53842_1252_1_14010 k s (ec53842_1252_1_11878 s) ec53842_1252_1_3345 (nat_lit 30000) (ec53842_1252_1_13969 k s ec53842_1252_1_1087 (ec53842_1252_1_11878 s) (ec53842_1252_1_13153 s) (ec53842_1252_1_15429 k s))) (ec53842_1252_1_13954 k s ec53842_1252_1_745 (ec53842_1252_1_12175 s) (ec53842_1252_1_12379 s) (ec53842_1252_1_15633 k s)) (ec53842_1252_1_12574 s))))) (ec53842_1252_1_18169 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12403 s) (ec53842_1252_1_12175 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_2479 (ec53842_1252_1_13945 k s) (Nat.add ec53842_1252_1_8781 ec53842_1252_1_10526) (ec53842_1252_1_12403 s) (ec53842_1252_1_12175 s) (Nat.add ec53842_1252_1_2879 ec53842_1252_1_2772) ec53842_1252_1_2963 (ec53842_1252_1_14004 k s (ec53842_1252_1_12209 s) ec53842_1252_1_2947 ec53842_1252_1_2879 ec53842_1252_1_2772 (ec53842_1252_1_13954 k s ec53842_1252_1_470 (ec53842_1252_1_12209 s) ec53842_1252_1_4390 (ec53842_1252_1_15814 k s)) (ec53842_1252_1_14009 k s ec53842_1252_1_2813 ec53842_1252_1_2598 (nat_lit 1) (ec53842_1252_1_13954 k s ec53842_1252_1_90 ec53842_1252_1_2813 ec53842_1252_1_1591 (ec53842_1252_1_15923 k s)))) (ec53842_1252_1_13969 k s ec53842_1252_1_745 (ec53842_1252_1_12175 s) (ec53842_1252_1_12379 s) (ec53842_1252_1_15633 k s)) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_1252_1_18256 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18316 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14291 k s) (Nat.add ec53842_1252_1_8859 ec53842_1252_1_10504) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_14312 k s ec53842_1252_1_8859 ec53842_1252_1_10504 Bool.true Bool.true (ec53842_1252_1_14312 k s ec53842_1252_1_5029 ec53842_1252_1_7162 Bool.true Bool.true (ec53842_1252_1_14349 k s ec53842_1252_1_4712 Bool.true (nat_lit 1) (ec53842_1252_1_14316 k s ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_2762 ec53842_1252_1_2585 (ec53842_1252_1_14346 k s ec53842_1252_1_2813 ec53842_1252_1_2686 (nat_lit 100) (ec53842_1252_1_14300 k s ec53842_1252_1_114 ec53842_1252_1_2813 ec53842_1252_1_1442 (ec53842_1252_1_16024 k s))) (ec53842_1252_1_14396 k s (nat_lit 70) (ec53842_1252_1_16125 k s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_1252_1_14312 k s ec53842_1252_1_2912 ec53842_1252_1_5765 Bool.true Bool.false (ec53842_1252_1_14349 k s ec53842_1252_1_2606 Bool.true (nat_lit 302231454903657293414399859) (ec53842_1252_1_14316 k s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_2397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_14291 k s)) (ec53842_1252_1_16125 k s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_14349 k s ec53842_1252_1_5479 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_14291 k s) (ec53842_1252_1_12120 s) (ec53842_1252_1_12198 s) ec53842_1252_1_3186 ec53842_1252_1_3284 (ec53842_1252_1_14300 k s ec53842_1252_1_1214 (ec53842_1252_1_12120 s) (ec53842_1252_1_13275 s) (ec53842_1252_1_15624 k s)) (ec53842_1252_1_14336 k s (ec53842_1252_1_11878 s) ec53842_1252_1_2981 (nat_lit 90) (ec53842_1252_1_15962 k s)) (ec53842_1252_1_12570 s))))) (ec53842_1252_1_18209 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12459 s) (ec53842_1252_1_12209 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1208925819614629174771724000) ec53842_1252_1_2312 (ec53842_1252_1_14227 k s) (Nat.add ec53842_1252_1_8859 ec53842_1252_1_10504) (ec53842_1252_1_12459 s) (ec53842_1252_1_12209 s) (Nat.add ec53842_1252_1_3210 ec53842_1252_1_2790) (ec53842_1252_1_2347 ec53842_1252_1_419) (ec53842_1252_1_14315 k s (ec53842_1252_1_12120 s) ec53842_1252_1_3095 ec53842_1252_1_3210 ec53842_1252_1_2790 (ec53842_1252_1_14292 k s ec53842_1252_1_1214 (ec53842_1252_1_12120 s) (ec53842_1252_1_13275 s) (ec53842_1252_1_15624 k s)) (ec53842_1252_1_14336 k s ec53842_1252_1_2813 ec53842_1252_1_2680 (nat_lit 8) (ec53842_1252_1_14292 k s ec53842_1252_1_114 ec53842_1252_1_2813 ec53842_1252_1_1442 (ec53842_1252_1_16024 k s)))) (ec53842_1252_1_14300 k s ec53842_1252_1_419 (ec53842_1252_1_12209 s) ec53842_1252_1_4364 (ec53842_1252_1_15960 k s)) (nat_lit 24) (@Eq.refl Bool Bool.true) (ec53842_1252_1_18316 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18572 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_11986 s (ec53842_1252_1_12113 s) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17852 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_18290 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18573 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12113 s) (ec53842_1252_1_11923 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12752 s (ec53842_1252_1_18572 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18605 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_11966 s (ec53842_1252_1_12193 s) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17851 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_18336 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18606 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12193 s) (ec53842_1252_1_11868 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_11946 s (ec53842_1252_1_12193 s) (ec53842_1252_1_18605 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19879 :
    ∀ (s : Nat) (B y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_19703 s B)

private theorem ec53842_1252_1_19934 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec53842_1252_1_19914 s B)

private theorem ec53842_1252_1_19940 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19879 s B (ec53842_1252_1_12204 s)

private theorem ec53842_1252_1_19948 :
    ∀ (s : Nat) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19934 s B).1

private theorem ec53842_1252_1_19966 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14428 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_19974 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561)) (And (@LE.le Real Real.instLE ec53842_1252_1_561 (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561)) (And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) ec53842_1252_1_561 → @Eq Real (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561) ec53842_1252_1_561) (@LE.le Real Real.instLE ec53842_1252_1_561 (ec53842_1252_1_19914 s B) → @Eq Real (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561) (ec53842_1252_1_19914 s B)))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec53842_1252_1_19914 s B) ec53842_1252_1_561

private theorem ec53842_1252_1_19977 :
    ∀ (s : Nat) (B y : Real), @LE.le Real Real.instLE (ec53842_1252_1_19906 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19906 s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_1252_1_19906 s B)

private theorem ec53842_1252_1_19994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16449 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20003 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19934 s B).2.1

private theorem ec53842_1252_1_20017 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE ec53842_1252_1_561 (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561)) (And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) ec53842_1252_1_561 → @Eq Real (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561) ec53842_1252_1_561) (@LE.le Real Real.instLE ec53842_1252_1_561 (ec53842_1252_1_19914 s B) → @Eq Real (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561) (ec53842_1252_1_19914 s B))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19974 s B).2

private theorem ec53842_1252_1_20031 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_19953 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_19953 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_601 (ec53842_1252_1_19953 s B)

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20094 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (ec53842_1252_1_12193 s) (ec53842_1252_1_11868 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18606 ι ec_h0 C c S k genericMarker d s hs

private theorem ec53842_1252_1_20109 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17709 ι ec_h0 C c S k genericMarker d s hs

private theorem ec53842_1252_1_20319 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20344 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).1 (ec53842_1252_1_20044 s B hB) (ec53842_1252_1_12998 s)

private theorem ec53842_1252_1_20362 :
    ∀ (s : Nat) (B : Real), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19968 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19968 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (B : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_19968 s B)).2.1 (ec53842_1252_1_20017 s B).1

private theorem ec53842_1252_1_20522 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20553 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) ec53842_1252_1_561) (ec53842_1252_1_19914 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_20017 s B).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19906 s B) (ec53842_1252_1_20344 s B hB))

private theorem ec53842_1252_1_20595 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19906 s B) (ec53842_1252_1_19953 s B) (ec53842_1252_1_20344 s B hB) (ec53842_1252_1_19948 s B)

private theorem ec53842_1252_1_20598 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19968 s B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_19977 s B (ec53842_1252_1_19968 s B) (ec53842_1252_1_19974 s B).1 (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20808 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4638 (ec53842_1252_1_20799 k s B)

private theorem ec53842_1252_1_20810 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463 d) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4591 (ec53842_1252_1_20799 k s B)

private theorem ec53842_1252_1_20811 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) d t :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4544 (ec53842_1252_1_20799 k s B)

private theorem ec53842_1252_1_20813 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 311537811512089657728718793760513196052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 311537811512089657728718793760513196052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 311537811512089657728718793760513196052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_4463 d) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_4658 (ec53842_1252_1_20799 k s B)

private theorem ec53842_1252_1_20814 :
    ∀ (k s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20815 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20816 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20817 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20818 :
    ∀ (k s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20819 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20821 :
    ∀ (k s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20823 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20825 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20826 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20812 k s B)

private theorem ec53842_1252_1_20872 :
    ∀ (k s : Nat) (B y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (ec53842_1252_1_19968 s B) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19968 s B) y) (Nat.add k_1 l) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20816 k s B (ec53842_1252_1_19968 s B)

private theorem ec53842_1252_1_21354 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_4276 (ec53842_1252_1_20788 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_4276 (ec53842_1252_1_12342 s) (ec53842_1252_1_20788 k s B) (ec53842_1252_1_20808 k s B)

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

private theorem ec53842_1252_1_21411 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21416 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21417 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21418 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21421 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21397 c k s p B)

private theorem ec53842_1252_1_21439 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_4036 (ec53842_1252_1_20728 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_4036 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20728 k s B) (ec53842_1252_1_21354 k s B)

private theorem ec53842_1252_1_21462 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_3835 (ec53842_1252_1_20706 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_3835 (ec53842_1252_1_11878 s) (ec53842_1252_1_20706 k s B) (ec53842_1252_1_21439 k s B)

private theorem ec53842_1252_1_21488 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_3731 (ec53842_1252_1_20691 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_3731 (ec53842_1252_1_12175 s) (ec53842_1252_1_20691 k s B) (ec53842_1252_1_21462 k s B)

private theorem ec53842_1252_1_21510 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_3391 (ec53842_1252_1_20670 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_3391 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20670 k s B) (ec53842_1252_1_21488 k s B)

private theorem ec53842_1252_1_21530 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6893 (ec53842_1252_1_21385 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6893 (ec53842_1252_1_12135 s) (ec53842_1252_1_21385 c k s p B) (ec53842_1252_1_21391 c k s p B)

private theorem ec53842_1252_1_21533 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B)) (ec53842_1252_1_19968 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463 ec53842_1252_1_3268) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20810 k s B ec53842_1252_1_3268 (ec53842_1252_1_19968 s B) (ec53842_1252_1_20615 k s B) (ec53842_1252_1_21510 k s B)

private theorem ec53842_1252_1_21534 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_3268 (ec53842_1252_1_20615 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_3268 (ec53842_1252_1_19968 s B) (ec53842_1252_1_20615 k s B) (ec53842_1252_1_21510 k s B)

private theorem ec53842_1252_1_21552 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_3027 (ec53842_1252_1_20579 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_3027 (ec53842_1252_1_19906 s B) (ec53842_1252_1_20579 k s B) (ec53842_1252_1_21534 k s B)

private theorem ec53842_1252_1_21561 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_2868 (ec53842_1252_1_20556 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_2868 (ec53842_1252_1_11868 s) (ec53842_1252_1_20556 k s B) (ec53842_1252_1_21552 k s B)

private theorem ec53842_1252_1_21578 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_2596 (ec53842_1252_1_20535 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_2596 (ec53842_1252_1_12169 k) (ec53842_1252_1_20535 k s B) (ec53842_1252_1_21561 k s B)

private theorem ec53842_1252_1_21589 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B)) (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463 ec53842_1252_1_2498) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20810 k s B ec53842_1252_1_2498 (ec53842_1252_1_11923 s) (ec53842_1252_1_20514 k s B) (ec53842_1252_1_21578 k s B)

private theorem ec53842_1252_1_21590 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_2498 (ec53842_1252_1_20514 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_2498 (ec53842_1252_1_11923 s) (ec53842_1252_1_20514 k s B) (ec53842_1252_1_21578 k s B)

private theorem ec53842_1252_1_21599 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_2205 (ec53842_1252_1_20483 s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_2205 (ec53842_1252_1_11895 k) (ec53842_1252_1_20483 s B) (ec53842_1252_1_21590 k s B)

private theorem ec53842_1252_1_21604 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6851 (ec53842_1252_1_21383 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6851 (ec53842_1252_1_12743 s) (ec53842_1252_1_21383 c k s p B) (ec53842_1252_1_21530 c k s p B)

private theorem ec53842_1252_1_21615 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_1955 (ec53842_1252_1_20310 s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_1955 (ec53842_1252_1_20078 s B) (ec53842_1252_1_20310 s B) (ec53842_1252_1_21599 k s B)

private theorem ec53842_1252_1_21627 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_1606 (ec53842_1252_1_20042 s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_1606 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20042 s B) (ec53842_1252_1_21615 k s B)

private theorem ec53842_1252_1_21634 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_1091 (ec53842_1252_1_19904 s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_1091 (ec53842_1252_1_12288 s) (ec53842_1252_1_19904 s B) (ec53842_1252_1_21627 k s B)

private theorem ec53842_1252_1_21649 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_846 (ec53842_1252_1_12516 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_846 (ec53842_1252_1_19754 B) (ec53842_1252_1_12516 s) (ec53842_1252_1_21634 k s B)

private theorem ec53842_1252_1_21655 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_364 ec53842_1252_1_3129 :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_364 (ec53842_1252_1_12272 s) ec53842_1252_1_3129 (ec53842_1252_1_21649 k s B)

private theorem ec53842_1252_1_21669 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) ec53842_1252_1_318 ec53842_1252_1_1462 :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20811 k s B ec53842_1252_1_318 ec53842_1252_1_984 ec53842_1252_1_1462 (ec53842_1252_1_21655 k s B)

private theorem ec53842_1252_1_21680 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_4463 (nat_lit 1)) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20810 k s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 311537811512089657728718793760513196052)) (ec53842_1252_1_21669 k s B)

private theorem ec53842_1252_1_21683 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_6696 (ec53842_1252_1_21379 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_6696 (ec53842_1252_1_12166 s) (ec53842_1252_1_21379 c k s p B) (ec53842_1252_1_21604 c k s p B)

private theorem ec53842_1252_1_21689 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20812 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_4546) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20812 k s B) ec53842_1252_1_576 ec53842_1252_1_4546 (nat_lit 1048576) (ec53842_1252_1_21680 k s B)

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

private theorem ec53842_1252_1_22036 :
    ∀ (k s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_8906 ec53842_1252_1_10145) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_8906 ec53842_1252_1_10145 Bool.false Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_8827 Bool.false (nat_lit 65535) (ec53842_1252_1_20826 k s B (ec53842_1252_1_12462 s) (ec53842_1252_1_12342 s) ec53842_1252_1_5210 ec53842_1252_1_6959 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_20812 k s B) (ec53842_1252_1_12288 s) ec53842_1252_1_5210 (ec53842_1252_1_20810 k s B ec53842_1252_1_1091 (ec53842_1252_1_12288 s) (ec53842_1252_1_19904 s B) (ec53842_1252_1_21627 k s B))) (ec53842_1252_1_20810 k s B ec53842_1252_1_4276 (ec53842_1252_1_12342 s) (ec53842_1252_1_20788 k s B) (ec53842_1252_1_20808 k s B)) (ec53842_1252_1_12340 s))) (ec53842_1252_1_20818 k s B ec53842_1252_1_8519 ec53842_1252_1_7794 Bool.false Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_8401 Bool.false (nat_lit 65535) (ec53842_1252_1_20817 k s B (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) ec53842_1252_1_5215 ec53842_1252_1_6108 (ec53842_1252_1_20813 k s B ec53842_1252_1_1091 (ec53842_1252_1_12288 s) (ec53842_1252_1_19904 s B) (ec53842_1252_1_21627 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_2868 (ec53842_1252_1_11868 s) (ec53842_1252_1_20556 k s B) (ec53842_1252_1_21552 k s B)) (ec53842_1252_1_12054 s))) (ec53842_1252_1_20821 k s B ec53842_1252_1_7665 Bool.false (nat_lit 65535) (ec53842_1252_1_20823 k s B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_4837 ec53842_1252_1_5149 (ec53842_1252_1_20813 k s B ec53842_1252_1_318 ec53842_1252_1_984 ec53842_1252_1_1462 (ec53842_1252_1_21655 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_846 (ec53842_1252_1_19754 B) (ec53842_1252_1_12516 s) (ec53842_1252_1_21634 k s B)) (ec53842_1252_1_19766 B hB))))

private theorem ec53842_1252_1_22041 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4814 (ec53842_1252_1_21297 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4814 (ec53842_1252_1_11838 s) (ec53842_1252_1_21297 c k s p B) (ec53842_1252_1_22027 c k s p B)

private theorem ec53842_1252_1_22099 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4620 (ec53842_1252_1_21276 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4620 (ec53842_1252_1_12219 s) (ec53842_1252_1_21276 c k s p B) (ec53842_1252_1_22041 c k s p B)

private theorem ec53842_1252_1_22135 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_9502 ec53842_1252_1_9500) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_9502 ec53842_1252_1_9500 Bool.true Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_9460 Bool.true (nat_lit 64424509439999) (ec53842_1252_1_20819 k s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_6063 ec53842_1252_1_8012 (ec53842_1252_1_20814 k s B (ec53842_1252_1_12169 k) ec53842_1252_1_5989 (nat_lit 65536) (ec53842_1252_1_20813 k s B ec53842_1252_1_2596 (ec53842_1252_1_12169 k) (ec53842_1252_1_20535 k s B) (ec53842_1252_1_21561 k s B))) (ec53842_1252_1_20816 k s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_5651 ec53842_1252_1_4781 (ec53842_1252_1_20810 k s B ec53842_1252_1_2205 (ec53842_1252_1_11895 k) (ec53842_1252_1_20483 s B) (ec53842_1252_1_21590 k s B)) (ec53842_1252_1_21689 k s B)) (ec53842_1252_1_19966 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_20821 k s B ec53842_1252_1_9463 Bool.false (nat_lit 65535) (ec53842_1252_1_20826 k s B (ec53842_1252_1_19860 s B) (ec53842_1252_1_19811 s B) ec53842_1252_1_7744 ec53842_1252_1_6472 (ec53842_1252_1_20815 k s B (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_4938 ec53842_1252_1_5137 (ec53842_1252_1_20813 k s B ec53842_1252_1_364 (ec53842_1252_1_12272 s) ec53842_1252_1_3129 (ec53842_1252_1_21649 k s B)) (ec53842_1252_1_20813 k s B ec53842_1252_1_846 (ec53842_1252_1_19754 B) (ec53842_1252_1_12516 s) (ec53842_1252_1_21634 k s B))) (ec53842_1252_1_20810 k s B ec53842_1252_1_3391 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20670 k s B) (ec53842_1252_1_21488 k s B)) (ec53842_1252_1_20319 s B hB)))

private theorem ec53842_1252_1_22179 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4373 (ec53842_1252_1_21270 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4373 (ec53842_1252_1_12080 s) (ec53842_1252_1_21270 c k s p B) (ec53842_1252_1_22099 c k s p B)

private theorem ec53842_1252_1_22247 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4293 (ec53842_1252_1_21206 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4293 (ec53842_1252_1_20332 s p) (ec53842_1252_1_21206 c k s p B) (ec53842_1252_1_22179 c k s p B)

private theorem ec53842_1252_1_22309 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_4099 (ec53842_1252_1_21122 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_4099 (ec53842_1252_1_20150 c s B) (ec53842_1252_1_21122 c k s p B) (ec53842_1252_1_22247 c k s p B)

private theorem ec53842_1252_1_22360 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3947 (ec53842_1252_1_20935 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3947 (ec53842_1252_1_20493 c s p B) (ec53842_1252_1_20935 c k s p B) (ec53842_1252_1_22309 c k s p B)

private theorem ec53842_1252_1_22391 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3758 (ec53842_1252_1_20851 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3758 (ec53842_1252_1_20288 s p) (ec53842_1252_1_20851 c k s p B) (ec53842_1252_1_22360 c k s p B)

private theorem ec53842_1252_1_22464 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3441 (ec53842_1252_1_20785 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3441 (ec53842_1252_1_19923 s p) (ec53842_1252_1_20785 c k s p B) (ec53842_1252_1_22391 c k s p B)

private theorem ec53842_1252_1_22479 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_10979 ec53842_1252_1_11012) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_10979 ec53842_1252_1_11012 Bool.false Bool.true (ec53842_1252_1_20818 k s B ec53842_1252_1_10268 ec53842_1252_1_8944 Bool.false Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_10245 Bool.false (nat_lit 65535) (ec53842_1252_1_20826 k s B (ec53842_1252_1_20008 s B) (ec53842_1252_1_19956 s B) ec53842_1252_1_9189 ec53842_1252_1_6777 (ec53842_1252_1_20815 k s B (ec53842_1252_1_19811 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_6462 ec53842_1252_1_6912 (ec53842_1252_1_20813 k s B ec53842_1252_1_3391 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20670 k s B) (ec53842_1252_1_21488 k s B)) (ec53842_1252_1_20813 k s B ec53842_1252_1_4276 (ec53842_1252_1_12342 s) (ec53842_1252_1_20788 k s B) (ec53842_1252_1_20808 k s B))) (ec53842_1252_1_20810 k s B ec53842_1252_1_4036 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20728 k s B) (ec53842_1252_1_21354 k s B)) (ec53842_1252_1_20522 s B hB))) (ec53842_1252_1_20821 k s B ec53842_1252_1_8883 Bool.false (nat_lit 65535) (ec53842_1252_1_20823 k s B (ec53842_1252_1_19956 s B) (ec53842_1252_1_20078 s B) ec53842_1252_1_6843 ec53842_1252_1_5490 (ec53842_1252_1_20813 k s B ec53842_1252_1_4036 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20728 k s B) (ec53842_1252_1_21354 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_1955 (ec53842_1252_1_20078 s B) (ec53842_1252_1_20310 s B) (ec53842_1252_1_21599 k s B)) (ec53842_1252_1_20598 s B hB)))) (ec53842_1252_1_20818 k s B ec53842_1252_1_8985 ec53842_1252_1_10355 Bool.false Bool.true (ec53842_1252_1_20821 k s B ec53842_1252_1_8939 Bool.false (nat_lit 1) (ec53842_1252_1_20817 k s B (ec53842_1252_1_19968 s B) (ec53842_1252_1_19906 s B) ec53842_1252_1_6396 ec53842_1252_1_6200 (ec53842_1252_1_20813 k s B ec53842_1252_1_3268 (ec53842_1252_1_19968 s B) (ec53842_1252_1_20615 k s B) (ec53842_1252_1_21510 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_3027 (ec53842_1252_1_19906 s B) (ec53842_1252_1_20579 k s B) (ec53842_1252_1_21534 k s B)) (ec53842_1252_1_20553 s B hB))) (ec53842_1252_1_20818 k s B ec53842_1252_1_8235 ec53842_1252_1_8802 Bool.true Bool.true (ec53842_1252_1_20821 k s B ec53842_1252_1_8130 Bool.true (nat_lit 4222124650659839999) (ec53842_1252_1_20819 k s B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_4796 ec53842_1252_1_5964 (ec53842_1252_1_20814 k s B ec53842_1252_1_576 ec53842_1252_1_4554 (nat_lit 18446744073709551616) (ec53842_1252_1_20813 k s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 311537811512089657728718793760513196052)) (ec53842_1252_1_21669 k s B))) (ec53842_1252_1_20810 k s B ec53842_1252_1_2596 (ec53842_1252_1_12169 k) (ec53842_1252_1_20535 k s B) (ec53842_1252_1_21561 k s B)) (ec53842_1252_1_19994 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_20821 k s B ec53842_1252_1_8704 Bool.true (nat_lit 32767) (ec53842_1252_1_20819 k s B (ec53842_1252_1_12113 s) (ec53842_1252_1_11923 s) ec53842_1252_1_6282 ec53842_1252_1_5838 (ec53842_1252_1_20814 k s B (ec53842_1252_1_11868 s) ec53842_1252_1_6080 (nat_lit 2) (ec53842_1252_1_20813 k s B ec53842_1252_1_2868 (ec53842_1252_1_11868 s) (ec53842_1252_1_20556 k s B) (ec53842_1252_1_21552 k s B))) (ec53842_1252_1_21589 k s B) (ec53842_1252_1_18573 ι ec_h0 C c S k genericMarker d s hs)))))

private theorem ec53842_1252_1_22504 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3209 (ec53842_1252_1_20749 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3209 (ec53842_1252_1_12419 s) (ec53842_1252_1_20749 c k s p B) (ec53842_1252_1_22464 c k s p B)

private theorem ec53842_1252_1_22529 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_10176 ec53842_1252_1_9386) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_10176 ec53842_1252_1_9386 Bool.true Bool.false (ec53842_1252_1_20818 k s B ec53842_1252_1_9531 ec53842_1252_1_5044 Bool.true Bool.true (ec53842_1252_1_20819 k s B (ec53842_1252_1_20151 s B) (ec53842_1252_1_20046 s B) ec53842_1252_1_5686 ec53842_1252_1_8336 (ec53842_1252_1_20814 k s B (ec53842_1252_1_20078 s B) ec53842_1252_1_5569 (nat_lit 65536) (ec53842_1252_1_20813 k s B ec53842_1252_1_1955 (ec53842_1252_1_20078 s B) (ec53842_1252_1_20310 s B) (ec53842_1252_1_21599 k s B))) (ec53842_1252_1_20872 k s B ec53842_1252_1_965 ec53842_1252_1_6335 ec53842_1252_1_4781 (ec53842_1252_1_21533 k s B) (ec53842_1252_1_21689 k s B)) (ec53842_1252_1_20362 s B)) (ec53842_1252_1_20821 k s B ec53842_1252_1_4838 Bool.true (nat_lit 77884452878022414360403450493383213054) (ec53842_1252_1_20819 k s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4546 (ec53842_1252_1_20825 k s B) (ec53842_1252_1_21680 k s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_1252_1_20818 k s B ec53842_1252_1_5191 ec53842_1252_1_8233 Bool.false Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_4952 Bool.false (nat_lit 65535) (ec53842_1252_1_20826 k s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_4763 (ec53842_1252_1_20825 k s B) (ec53842_1252_1_20810 k s B ec53842_1252_1_318 ec53842_1252_1_984 ec53842_1252_1_1462 (ec53842_1252_1_21655 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_20821 k s B ec53842_1252_1_8168 Bool.false (nat_lit 65535) (ec53842_1252_1_20826 k s B (ec53842_1252_1_11923 s) (ec53842_1252_1_12272 s) ec53842_1252_1_5862 ec53842_1252_1_4915 (ec53842_1252_1_20813 k s B ec53842_1252_1_2498 (ec53842_1252_1_11923 s) (ec53842_1252_1_20514 k s B) (ec53842_1252_1_21578 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_364 (ec53842_1252_1_12272 s) ec53842_1252_1_3129 (ec53842_1252_1_21649 k s B)) (ec53842_1252_1_12053 s))))

private theorem ec53842_1252_1_22537 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) ec53842_1252_1_11382 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11017 ec53842_1252_1_11382) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_11017 ec53842_1252_1_11382 Bool.true Bool.true (ec53842_1252_1_22529 k s B)

private theorem ec53842_1252_1_22542 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_3052 (ec53842_1252_1_20681 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_3052 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20681 c k s p B) (ec53842_1252_1_22504 c k s p B)

private theorem ec53842_1252_1_22578 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2897 (ec53842_1252_1_20643 c k s p B) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2897 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20643 c k s p B) (ec53842_1252_1_22542 c k s p B)

private theorem ec53842_1252_1_22615 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2573 (ec53842_1252_1_20589 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2573 (ec53842_1252_1_19984 s B) (ec53842_1252_1_20589 c k s p) (ec53842_1252_1_22578 c k s p B)

private theorem ec53842_1252_1_22640 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) (ec53842_1252_1_11868 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_2432) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p) (ec53842_1252_1_22615 c k s p B)

private theorem ec53842_1252_1_22641 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2432 (ec53842_1252_1_20549 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2432 (ec53842_1252_1_11868 s) (ec53842_1252_1_20549 c k s p) (ec53842_1252_1_22615 c k s p B)

private theorem ec53842_1252_1_22673 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_2178 (ec53842_1252_1_20517 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_2178 (ec53842_1252_1_12169 k) (ec53842_1252_1_20517 c k s p) (ec53842_1252_1_22641 c k s p B)

private theorem ec53842_1252_1_22703 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1848 (ec53842_1252_1_20437 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1848 (ec53842_1252_1_11895 k) (ec53842_1252_1_20437 c s p) (ec53842_1252_1_22673 c k s p B)

private theorem ec53842_1252_1_22724 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1790 (ec53842_1252_1_20368 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1790 (ec53842_1252_1_6461 c) (ec53842_1252_1_20368 s p) (ec53842_1252_1_22703 c k s p B)

private theorem ec53842_1252_1_22739 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_1115 (ec53842_1252_1_20261 s p) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_1115 (ec53842_1252_1_12512 s) (ec53842_1252_1_20261 s p) (ec53842_1252_1_22724 c k s p B)

private theorem ec53842_1252_1_22752 :
    ∀ (k s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_10812 ec53842_1252_1_10930) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_10812 ec53842_1252_1_10930 Bool.true Bool.false (ec53842_1252_1_20818 k s B ec53842_1252_1_9445 ec53842_1252_1_9254 Bool.true Bool.false (ec53842_1252_1_20819 k s B (ec53842_1252_1_19953 s B) (ec53842_1252_1_20056 s B) ec53842_1252_1_5349 ec53842_1252_1_8291 (ec53842_1252_1_20813 k s B ec53842_1252_1_1606 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20042 s B) (ec53842_1252_1_21615 k s B)) (ec53842_1252_1_20872 k s B ec53842_1252_1_576 ec53842_1252_1_6335 ec53842_1252_1_4546 (ec53842_1252_1_21533 k s B) (ec53842_1252_1_21680 k s B)) (ec53842_1252_1_20003 s B)) (ec53842_1252_1_20821 k s B ec53842_1252_1_9185 Bool.false (nat_lit 2147483647) (ec53842_1252_1_20826 k s B (ec53842_1252_1_12117 s) (ec53842_1252_1_12175 s) ec53842_1252_1_6841 ec53842_1252_1_6587 (ec53842_1252_1_20814 k s B (ec53842_1252_1_11878 s) ec53842_1252_1_6726 (nat_lit 30000) (ec53842_1252_1_20813 k s B ec53842_1252_1_3835 (ec53842_1252_1_11878 s) (ec53842_1252_1_20706 k s B) (ec53842_1252_1_21439 k s B))) (ec53842_1252_1_20810 k s B ec53842_1252_1_3731 (ec53842_1252_1_12175 s) (ec53842_1252_1_20691 k s B) (ec53842_1252_1_21462 k s B)) (ec53842_1252_1_12574 s)))) (ec53842_1252_1_22036 k s B hB)

private theorem ec53842_1252_1_22757 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B) ec53842_1252_1_729 (ec53842_1252_1_13127 s) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21393 c k s p B ec53842_1252_1_729 (ec53842_1252_1_20096 s p) (ec53842_1252_1_13127 s) (ec53842_1252_1_22739 c k s p B)

private theorem ec53842_1252_1_22775 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1951035452224365405039452209157621699911154500) ec53842_1252_1_7083 (ec53842_1252_1_21388 c k s p B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_7083 ec53842_1252_1_460) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21395 c k s p B ec53842_1252_1_460 ec53842_1252_1_2813 (ec53842_1252_1_12773 s) (ec53842_1252_1_22757 c k s p B)

private theorem ec53842_1252_1_22801 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2813) (Nat.mul (nat_lit 1) ec53842_1252_1_7398) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21418 c k s p B ec53842_1252_1_2813 ec53842_1252_1_7398 (nat_lit 1) (ec53842_1252_1_22775 c k s p B)

private theorem ec53842_1252_1_22819 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_10819 ec53842_1252_1_10897) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_10819 ec53842_1252_1_10897 Bool.true Bool.true (ec53842_1252_1_20818 k s B ec53842_1252_1_9732 ec53842_1252_1_8949 Bool.true Bool.false (ec53842_1252_1_20821 k s B ec53842_1252_1_9668 Bool.true (nat_lit 32767) (ec53842_1252_1_20819 k s B (ec53842_1252_1_12383 s) (ec53842_1252_1_12172 s) ec53842_1252_1_6682 ec53842_1252_1_8058 (ec53842_1252_1_20814 k s B (ec53842_1252_1_12175 s) ec53842_1252_1_6608 (nat_lit 65536) (ec53842_1252_1_20813 k s B ec53842_1252_1_3731 (ec53842_1252_1_12175 s) (ec53842_1252_1_20691 k s B) (ec53842_1252_1_21462 k s B))) (ec53842_1252_1_20816 k s B (ec53842_1252_1_11923 s) ec53842_1252_1_965 ec53842_1252_1_5838 ec53842_1252_1_4781 (ec53842_1252_1_21589 k s B) (ec53842_1252_1_21689 k s B)) (ec53842_1252_1_12997 s))) (ec53842_1252_1_20821 k s B ec53842_1252_1_8880 Bool.false (nat_lit 64424509439999) (ec53842_1252_1_20823 k s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_5656 ec53842_1252_1_6670 (ec53842_1252_1_20813 k s B ec53842_1252_1_2205 (ec53842_1252_1_11895 k) (ec53842_1252_1_20483 s B) (ec53842_1252_1_21590 k s B)) (ec53842_1252_1_20810 k s B ec53842_1252_1_3835 (ec53842_1252_1_11878 s) (ec53842_1252_1_20706 k s B) (ec53842_1252_1_21439 k s B)) (ec53842_1252_1_20109 ι ec_h0 C c S k genericMarker d s hs)))) (ec53842_1252_1_22135 ι ec_h0 C c S k genericMarker s B hB)

private theorem ec53842_1252_1_22827 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) ec53842_1252_1_11424 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11376 ec53842_1252_1_11424) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_11376 ec53842_1252_1_11424 Bool.true Bool.true (ec53842_1252_1_22819 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23058 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21397 c k s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19956 s B) ec53842_1252_1_2947) (Nat.add ec53842_1252_1_9161 ec53842_1252_1_7449) :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21404 c k s p B (ec53842_1252_1_19956 s B) ec53842_1252_1_2947 ec53842_1252_1_9161 ec53842_1252_1_7449 (ec53842_1252_1_21395 c k s p B ec53842_1252_1_6220 (ec53842_1252_1_19956 s B) (ec53842_1252_1_21366 c k s p B) (ec53842_1252_1_21836 c k s p B)) (ec53842_1252_1_22801 c k s p B)

private theorem ec53842_1252_1_23083 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12193 s) (ec53842_1252_1_11868 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9015 ec53842_1252_1_7927) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_12193 s) (ec53842_1252_1_11868 s) ec53842_1252_1_9015 ec53842_1252_1_7927 (ec53842_1252_1_21421 c k s p B (ec53842_1252_1_11881 s) ec53842_1252_1_8964 (nat_lit 256) (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5489 (ec53842_1252_1_11881 s) (ec53842_1252_1_21347 c k s p B) (ec53842_1252_1_21992 c k s p B))) (ec53842_1252_1_22640 c k s p B)

private theorem ec53842_1252_1_23085 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_9015 ec53842_1252_1_7927) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_23083 c k s p B (ec53842_1252_1_20094 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_23095 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10354) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10354 Bool.true (nat_lit 268251955199) (ec53842_1252_1_23085 ι ec_h0 C c S k genericMarker d s hs p B)

private theorem ec53842_1252_1_23218 :
    ∀ (c k s : Nat) (p : Nat.Primes) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_20054 s B) (ec53842_1252_1_20070 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8908 ec53842_1252_1_10330) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21417 c k s p B (ec53842_1252_1_20054 s B) (ec53842_1252_1_20070 s B) ec53842_1252_1_8908 ec53842_1252_1_10330 (ec53842_1252_1_21398 c k s p B ec53842_1252_1_5442 (ec53842_1252_1_20054 s B) (ec53842_1252_1_21343 c k s p B) (ec53842_1252_1_22005 c k s p B)) (ec53842_1252_1_23058 c k s p B)

private theorem ec53842_1252_1_23220 :
    ∀ (k s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11017 ec53842_1252_1_11382) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22537 k s B (ec53842_1252_1_22752 k s B hB)

private theorem ec53842_1252_1_23222 :
    ∀ (k s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) ec53842_1252_1_11579 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11517 ec53842_1252_1_11579) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20818 k s B ec53842_1252_1_11517 ec53842_1252_1_11579 Bool.true Bool.true (ec53842_1252_1_23220 k s B hB)

private theorem ec53842_1252_1_23233 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11376 ec53842_1252_1_11424) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22827 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_22479 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23429 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20812 k s B) (Nat.add ec53842_1252_1_11517 ec53842_1252_1_11579) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23222 k s B hB (ec53842_1252_1_23233 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23436 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (ec53842_1252_1_19953 s B) (ec53842_1252_1_19979 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 311537811512089657728718793760513196052) ec53842_1252_1_4463 (ec53842_1252_1_20799 k s B) (Nat.add ec53842_1252_1_11517 ec53842_1252_1_11579) (ec53842_1252_1_19953 s B) (ec53842_1252_1_19979 s B) ec53842_1252_1_5404 (Nat.mul (nat_lit 2) ec53842_1252_1_6276) (ec53842_1252_1_20810 k s B ec53842_1252_1_1606 (ec53842_1252_1_19953 s B) (ec53842_1252_1_20042 s B) (ec53842_1252_1_21615 k s B)) (ec53842_1252_1_20814 k s B (ec53842_1252_1_19906 s B) ec53842_1252_1_6276 (nat_lit 2) (ec53842_1252_1_20813 k s B ec53842_1252_1_3027 (ec53842_1252_1_19906 s B) (ec53842_1252_1_20579 k s B) (ec53842_1252_1_21534 k s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23429 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23438 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_19953 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_1252_1_19906 s B)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20031 s B (ec53842_1252_1_19906 s B) (ec53842_1252_1_20595 s B hB) (ec53842_1252_1_23436 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23510 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_8908 ec53842_1252_1_10330) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23218 c k s p B (ec53842_1252_1_23438 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23511 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.mul (Nat.succ (nat_lit 268251955199)) ec53842_1252_1_10997) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21416 c k s p B ec53842_1252_1_10997 Bool.true (nat_lit 268251955199) (ec53842_1252_1_23510 ι ec_h0 C c S k genericMarker d s hs p B hB)

private theorem ec53842_1252_1_23512 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_10371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11004 ec53842_1252_1_10371) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11004 ec53842_1252_1_10371 Bool.true Bool.true (ec53842_1252_1_23511 ι ec_h0 C c S k genericMarker d s hs p B hB)

private theorem ec53842_1252_1_23529 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11004 ec53842_1252_1_10371) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_23512 ι ec_h0 C c S k genericMarker d s hs p B hB (ec53842_1252_1_23095 ι ec_h0 C c S k genericMarker d s hs p B)

private theorem ec53842_1252_1_23531_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) ec53842_1252_1_11455 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21397 c k s p B) (Nat.add ec53842_1252_1_11345 ec53842_1252_1_11455) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21411 c k s p B ec53842_1252_1_11345 ec53842_1252_1_11455 Bool.true Bool.true (ec53842_1252_1_23529 ι ec_h0 C c S k genericMarker d s hs p B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23531_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23531_s841_oai
