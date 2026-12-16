-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23718_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:52:28.741927+00:00
-- url     : https://prove2.me/submissions/21a869f3-9dc8-4220-a4b4-030bf6188b94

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
import Theorems.hex_23.hex_ba.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_17739_s841
import Theorems.hex_24.hex_d3.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_17892_s841
import Theorems.hex_ac.hex_b9.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18576_s841
import Theorems.hex_14.hex_80.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20664_s841
import Theorems.hex_71.hex_71.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_21358_s841
import Theorems.hex_fc.hex_d7.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22914_s841
import Theorems.hex_b5.hex_92.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23374_s841
import Theorems.hex_63.hex_22.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23496_s841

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

private theorem ec53842_1252_1_4 :
    ∀ {f₁ f₂ : Nat → Nat} {a₁ a₂ : Nat}, @Eq (Nat → Nat) f₁ f₂ → @Eq Nat a₁ a₂ → @Eq Nat (f₁ a₁) (f₂ a₂) :=
  @congr Nat Nat

private theorem ec53842_1252_1_6 :
    ∀ {f g : Nat → Nat}, @Eq (Nat → Nat) f g → ∀ (a : Nat), @Eq Nat (f a) (g a) :=
  @congrFun' Nat Nat

private theorem ec53842_1252_1_28 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_1252_1_135 :
    ∀ {f₁ f₂ : Nat → Prop} {a₁ a₂ : Nat}, @Eq (Nat → Prop) f₁ f₂ → @Eq Nat a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Nat Prop

private theorem ec53842_1252_1_283 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_1252_1_324 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat → Prop), @Eq Nat a₁ a₂ → @Eq (Nat → Prop) (f a₁) (f a₂) :=
  @congrArg Nat (Nat → Prop)

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_334 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_1252_1_341 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat → Nat), @Eq Nat a₁ a₂ → @Eq (Nat → Nat) (f a₁) (f a₂) :=
  @congrArg Nat (Nat → Nat)

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_441 :
    ∀ (x : @Subtype Nat ec53842_1252_1_0), ec53842_1252_1_0 (@Subtype.val Nat ec53842_1252_1_0 x) :=
  @Subtype.prop Nat ec53842_1252_1_0

private theorem ec53842_1252_1_458 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec53842_1252_1_568 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_1252_1_513

private theorem ec53842_1252_1_593 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_368 (nat_lit 1)

private theorem ec53842_1252_1_598 :
    ∀ (c : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_344 c) → @LE.le Real Real.instLE (ec53842_1252_1_344 c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_344 c) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_344 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_344 c)

private theorem ec53842_1252_1_599 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_1252_1_513 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_1252_1_513

private theorem ec53842_1252_1_601 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_1252_1_458 (nat_lit 1)

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

private theorem ec53842_1252_1_616 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) y) :=
  ec53842_1252_1_368 (nat_lit 2)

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

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1050 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1061 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_1252_1_708 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1096 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1109 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1112 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s ec53842_1252_1_647 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1117 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1173 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1266 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec53842_1252_1_647) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec53842_1252_1_647 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec53842_1252_1_647

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1282 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1290 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_914

private theorem ec53842_1252_1_1307 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_1252_1_708), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 s ec53842_1252_1_708 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12582916) ec53842_1252_1_708

private theorem ec53842_1252_1_1310 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 → @LE.le Real Real.instLE ec53842_1252_1_984 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_1366 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1639 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_1252_1_1123 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1680 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1737 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s ec53842_1252_1_1123 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1756 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_1252_1_1123) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83888720) ec53842_1252_1_1123

private theorem ec53842_1252_1_1795 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_1829 :
    @LE.le Real Real.instLE ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec53842_1252_1_2299 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_1252_1_927 ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LE.le Real Real.instLE ec53842_1252_1_927 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec53842_1252_1_927 ec53842_1252_1_576

private theorem ec53842_1252_1_2798 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 → @LE.le Real Real.instLE ec53842_1252_1_2622 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622

private theorem ec53842_1252_1_3157 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_927) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_927 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_503)

private theorem ec53842_1252_1_3890 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2622 ec53842_1252_1_576 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_4609 :
    @LE.le Real Real.instLE ec53842_1252_1_927 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_927 ec53842_1252_1_576 ec53842_1252_1_3157

private theorem ec53842_1252_1_4679 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4661 c) → @LE.le Real Real.instLE y (ec53842_1252_1_4661 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_4661 c)

private theorem ec53842_1252_1_4699 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_4661 c) (ec53842_1252_1_4661 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_4661 c)

private theorem ec53842_1252_1_4704 :
    ∀ (c : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4661 c) → @LE.le Real Real.instLE x (ec53842_1252_1_4661 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_4661 c)

private theorem ec53842_1252_1_4709 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec53842_1252_1_4661 c)

private theorem ec53842_1252_1_4748 :
    ∀ (c n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4661 c) x :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec53842_1252_1_4661 c)

private theorem ec53842_1252_1_4750 :
    ∀ (c : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_4661 c) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_4661 c)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_4661 c)) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_4661 c) (nat_lit 1048576)

private theorem ec53842_1252_1_4764 :
    ∀ (c : Nat) (c_1 : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4661 c) → @LT.lt Real Real.instLT (ec53842_1252_1_4661 c) c_1 → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c_1 :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4661 c)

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

private theorem ec53842_1252_1_5030 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_382 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5036 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5039 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_502 ec53842_1252_1_4340 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5042 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_382 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5043 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_382 ec53842_1252_1_4484 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5047 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5065 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5160 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5049 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5049

private theorem ec53842_1252_1_5891 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 :=
  ec53842_1252_1_976 ec53842_1252_1_927 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_927 ec53842_1252_1_576 ec53842_1252_1_3157)

private theorem ec53842_1252_1_6107 :
    @LE.le Real Real.instLE ec53842_1252_1_958 ec53842_1252_1_2622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2622 ec53842_1252_1_958 ec53842_1252_1_3890

private theorem ec53842_1252_1_6285 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_789 (ec53842_1252_1_5785 c)

private theorem ec53842_1252_1_6294 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c) ec53842_1252_1_378 (ec53842_1252_1_5785 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_803 (ec53842_1252_1_5785 c)

private theorem ec53842_1252_1_6304 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_755 (ec53842_1252_1_5785 c)

private theorem ec53842_1252_1_7792 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1201 (ec53842_1252_1_7424 c)

private theorem ec53842_1252_1_7797 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) d t :=
  fun (c : Nat) ↦ ec53842_1252_1_1109 (ec53842_1252_1_7424 c)

private theorem ec53842_1252_1_7800 :
    ∀ (c d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_708 d) :=
  fun (c : Nat) ↦ ec53842_1252_1_1117 (ec53842_1252_1_7424 c)

private theorem ec53842_1252_1_7809 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) ec53842_1252_1_708 (ec53842_1252_1_7424 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_1307 (ec53842_1252_1_7424 c)

private theorem ec53842_1252_1_7834 :
    ∀ (c : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7796 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7796 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7796 c)

private theorem ec53842_1252_1_7837 :
    ∀ (c : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7796 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7796 c) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7796 c) (Nat.add k l) Bool.false :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7796 c)

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8742 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_3789 c) (ec53842_1252_1_4661 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_4679 c ec53842_1252_1_960 (ec53842_1252_1_3789 c) (ec53842_1252_1_4699 c)

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_8890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_1658 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043

private theorem ec53842_1252_1_9840 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5785 c) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (c : Nat) ↦ ec53842_1252_1_826 (ec53842_1252_1_5785 c) ec53842_1252_1_85 (ec53842_1252_1_4661 c) ec53842_1252_1_1697 (ec53842_1252_1_6294 c)

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10610 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) ec53842_1252_1_346 ec53842_1252_1_4299 :=
  fun (c : Nat) ↦ ec53842_1252_1_7797 c ec53842_1252_1_346 (ec53842_1252_1_4661 c) ec53842_1252_1_4299 (ec53842_1252_1_7809 c)

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_11094 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 (ec53842_1252_1_7424 c) ec53842_1252_1_30 ec53842_1252_1_1371 :=
  fun (c : Nat) ↦ ec53842_1252_1_7797 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10610 c)

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11554 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 :=
  ec53842_1252_1_845 ec53842_1252_1_4322 ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_4884) ec53842_1252_1_8685 (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_4945 ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false ec53842_1252_1_10920 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4884 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1025 ec53842_1252_1_1018 ec53842_1252_1_10368 ec53842_1252_1_8717 ec53842_1252_1_3890))

private theorem ec53842_1252_1_11566 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (Nat.add ec53842_1252_1_1827 ec53842_1252_1_2804) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 (nat_lit 0) (ec53842_1252_1_597 ec53842_1252_1_244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_5034) (ec53842_1252_1_5030 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5034 ec53842_1252_1_1827 ec53842_1252_1_2804 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5034 ec53842_1252_1_1208 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5034 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5034) (ec53842_1252_1_5042 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5034 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1139 ec53842_1252_1_1499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5034 ec53842_1252_1_576 ec53842_1252_1_683 (nat_lit 69) (ec53842_1252_1_5030 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5034 ec53842_1252_1_2813 ec53842_1252_1_1032 (nat_lit 100) (ec53842_1252_1_5042 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_1252_1_11574 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 ec53842_1252_1_11566

private theorem ec53842_1252_1_11632 :
    ∀ (c : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4661 c) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4661 c) (ec53842_1252_1_794 (ec53842_1252_1_5785 c) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4661 c) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_6301 c)) (ec53842_1252_1_6304 c ec53842_1252_1_85 (ec53842_1252_1_4661 c) ec53842_1252_1_1697 (ec53842_1252_1_6294 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_6301 c) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_6301 c) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_6301 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_6301 c)) (ec53842_1252_1_6285 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9840 c)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_6301 c) ec53842_1252_1_965 (ec53842_1252_1_4661 c) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_6301 c) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6304 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9840 c))) (ec53842_1252_1_6285 c ec53842_1252_1_85 (ec53842_1252_1_4661 c) ec53842_1252_1_1697 (ec53842_1252_1_6294 c)) (ec53842_1252_1_4750 c ec53842_1252_1_576 (ec53842_1252_1_4704 c ec53842_1252_1_960 (ec53842_1252_1_3789 c) (ec53842_1252_1_4699 c))).1)))

private theorem ec53842_1252_1_11736 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_457)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_457) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_457

private theorem ec53842_1252_1_11738 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (@LT.lt Real Real.instLT (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11784 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_478)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_478) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_478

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

private theorem ec53842_1252_1_11938 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11831 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11963 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11840 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_11965 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_11974 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11827 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_11988 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_12030 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11827 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12038 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11840 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11840 s)

private theorem ec53842_1252_1_12047 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12050 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11871 s)

private theorem ec53842_1252_1_12053 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).2

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12060 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12050 s).1

private theorem ec53842_1252_1_12061 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).2.1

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

private theorem ec53842_1252_1_12141 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_12165 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11840 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_11840 s) ec53842_1252_1_576

private theorem ec53842_1252_1_12195 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).1 ec53842_1252_1_11554

private theorem ec53842_1252_1_12196 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11723 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11926 s).1 ec53842_1252_1_11554

private theorem ec53842_1252_1_12208 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12025 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12218 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ ec53842_1252_1_12047 s ec53842_1252_1_576

private theorem ec53842_1252_1_12224 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11871 s) ec53842_1252_1_503)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11871 s)) (@Nat.cast Real Real.instNatCast ec53842_1252_1_503)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11871 s) ec53842_1252_1_503

private theorem ec53842_1252_1_12225 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12250 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) ↦ ec53842_1252_1_12115 s ec53842_1252_1_576

private theorem ec53842_1252_1_12280 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11835 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11835 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11835 s) ec53842_1252_1_1340

private theorem ec53842_1252_1_12284 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12290 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12185 s)) (ec53842_1252_1_12185 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12334 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12160 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12160 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12160 s)).2

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12347 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12329 s)) (ec53842_1252_1_12329 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12329 s)

private theorem ec53842_1252_1_12359 :
    ∀ (s : Nat), @LE.le Real Real.instLE ec53842_1252_1_576 (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_910 (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12366 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12329 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12329 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12329 s)

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12384 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12322 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12450 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12461 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12322 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12476 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_507 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12477 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_478 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12478 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_536 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12544 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12574 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_507)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12476 s).2.1

private theorem ec53842_1252_1_12577 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_478)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12477 s).2.1

private theorem ec53842_1252_1_12580 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12478 s).2.1

private theorem ec53842_1252_1_12647 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12663 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12496 s)) (ec53842_1252_1_12496 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_12797 :
    ∀ (s : Nat), @LE.le Real Real.instLE ec53842_1252_1_984 (ec53842_1252_1_12512 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12512 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1310 (ec53842_1252_1_12512 s) ec53842_1252_1_1795

private theorem ec53842_1252_1_12805 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12913 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12322 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12322 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11948 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec53842_1252_1_11948 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_593 (ec53842_1252_1_12322 s) (ec53842_1252_1_11948 s)

private theorem ec53842_1252_1_12915 :
    ∀ (s : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) b → @Eq Real x y → @Eq Real a b :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12834 s)

private theorem ec53842_1252_1_12931 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_1252_1_12141 s (ec53842_1252_1_12322 s)

private theorem ec53842_1252_1_12944 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12834 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12834 s)

private theorem ec53842_1252_1_12998 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).2.1 (ec53842_1252_1_11996 s).1

private theorem ec53842_1252_1_13026 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12834 s)

private theorem ec53842_1252_1_13073 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_13108 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12496 s) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12496 s)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) c) :=
  fun (s : Nat) ↦ ec53842_1252_1_12047 s (ec53842_1252_1_12496 s)

private theorem ec53842_1252_1_13123 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12280 s).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11765 s)).1 ec53842_1252_1_11574

private theorem ec53842_1252_1_13137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_13138 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) d t :=
  fun (k : Nat) ↦ ec53842_1252_1_1756 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13151 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1680 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13163 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11948 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11902 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_11948 s) (ec53842_1252_1_11902 s) (ec53842_1252_1_11851 s)

private theorem ec53842_1252_1_13167 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1737 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13174 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 d) :=
  fun (k : Nat) ↦ ec53842_1252_1_1366 (ec53842_1252_1_13102 k)

private theorem ec53842_1252_1_13189 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13195 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) d t :=
  fun (s : Nat) ↦ ec53842_1252_1_1173 (ec53842_1252_1_13169 s)

private theorem ec53842_1252_1_13197 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_13113 s)

private theorem ec53842_1252_1_13202 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13203 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) d t :=
  fun (s : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_13113 s)

private theorem ec53842_1252_1_13206 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13213 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4858 c (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_4858 c (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c) k (ec53842_1252_1_11938 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13214 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_647 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1050 (ec53842_1252_1_13169 s)

private theorem ec53842_1252_1_13217 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13220 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1096 (ec53842_1252_1_13169 s)

private theorem ec53842_1252_1_13222 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) ec53842_1252_1_647 (ec53842_1252_1_13169 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1112 (ec53842_1252_1_13169 s)

private theorem ec53842_1252_1_13226 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13176 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13176 k)

private theorem ec53842_1252_1_13230 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_13113 s)

private theorem ec53842_1252_1_13231 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) ec53842_1252_1_744 (ec53842_1252_1_13113 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_13113 s)

private theorem ec53842_1252_1_13235 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13201 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13201 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13201 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13201 s)

private theorem ec53842_1252_1_13257 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13201 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13201 s)

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13353 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12135 s) (ec53842_1252_1_12166 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12166 s) (ec53842_1252_1_12135 s) (ec53842_1252_1_12061 s)

private theorem ec53842_1252_1_13354 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12931 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_1252_1_13397 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3399 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_1252_1_3399) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_3399 Bool.true (nat_lit 9)

private theorem ec53842_1252_1_13412 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12931 s).1 (ec53842_1252_1_12195 s)

private theorem ec53842_1252_1_13425 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_3797 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_2559 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_3797 ec53842_1252_1_2559) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_3797 ec53842_1252_1_2559 Bool.true Bool.true

private theorem ec53842_1252_1_13538 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4709 c (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13213 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13679 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576) (ec53842_1252_1_12185 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_12218 s (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12290 s)

private theorem ec53842_1252_1_13801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec53842_1252_1_4661 c) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4709 c (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13538 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13811 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_4661 c) (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4748 c (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13538 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13880 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12166 s) (ec53842_1252_1_12324 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12324 s) (ec53842_1252_1_12166 s) (ec53842_1252_1_13137 s)

private theorem ec53842_1252_1_13907 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_12805 s (ec53842_1252_1_12195 s) (ec53842_1252_1_13073 s)

private theorem ec53842_1252_1_14042 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) ec53842_1252_1_744 (ec53842_1252_1_14032 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_14032 s)

private theorem ec53842_1252_1_14056 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) d t :=
  fun (s : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_14032 s)

private theorem ec53842_1252_1_14065 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_14032 s)

private theorem ec53842_1252_1_14071 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_14032 s)

private theorem ec53842_1252_1_14081 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14066 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_14066 s)

private theorem ec53842_1252_1_14086 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14066 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14066 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14066 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14066 s)

private theorem ec53842_1252_1_14133 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14066 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14066 s) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14066 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14066 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_14258 :
    ∀ (s : Nat), @LE.le Real Real.instLE ec53842_1252_1_927 (ec53842_1252_1_11948 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_2299 (ec53842_1252_1_11948 s) ec53842_1252_1_4609 ((ec53842_1252_1_12050 s).2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11902 s) (ec53842_1252_1_11948 s) (ec53842_1252_1_12196 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_11948 s) (ec53842_1252_1_11902 s) (ec53842_1252_1_11851 s))))

private theorem ec53842_1252_1_14296 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_715 (ec53842_1252_1_12984 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)

private theorem ec53842_1252_1_14358 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) ec53842_1252_1_464 (ec53842_1252_1_12498 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_13195 s ec53842_1252_1_464 (ec53842_1252_1_11948 s) (ec53842_1252_1_12498 s) (ec53842_1252_1_13222 s)

private theorem ec53842_1252_1_14365 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s)) (ec53842_1252_1_11948 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_647 ec53842_1252_1_464) :=
  fun (s : Nat) ↦ ec53842_1252_1_13220 s ec53842_1252_1_464 (ec53842_1252_1_11948 s) (ec53842_1252_1_12498 s) (ec53842_1252_1_13222 s)

private theorem ec53842_1252_1_14380 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) ec53842_1252_1_519 (ec53842_1252_1_12487 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_13203 s ec53842_1252_1_519 (ec53842_1252_1_11948 s) (ec53842_1252_1_12487 s) (ec53842_1252_1_13231 s)

private theorem ec53842_1252_1_14387 :
    ∀ (s : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12166 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12135 s) (ec53842_1252_1_12166 s) (ec53842_1252_1_13123 s) (ec53842_1252_1_13353 s)

private theorem ec53842_1252_1_14743 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_11827 s)) (ec53842_1252_1_12771 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_11974 s (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12771 s) (ec53842_1252_1_12030 s) (ec53842_1252_1_12030 s) (ec53842_1252_1_13679 s)

private theorem ec53842_1252_1_14859 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_647 (ec53842_1252_1_13169 s) ec53842_1252_1_69 ec53842_1252_1_2062 :=
  fun (s : Nat) ↦ ec53842_1252_1_13195 s ec53842_1252_1_69 (ec53842_1252_1_12322 s) ec53842_1252_1_2062 (ec53842_1252_1_14358 s)

private theorem ec53842_1252_1_14869 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13113 s) ec53842_1252_1_62 ec53842_1252_1_1971 :=
  fun (s : Nat) ↦ ec53842_1252_1_13203 s ec53842_1252_1_62 (ec53842_1252_1_12322 s) ec53842_1252_1_1971 (ec53842_1252_1_14380 s)

private theorem ec53842_1252_1_14897 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_406 (ec53842_1252_1_12819 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)

private theorem ec53842_1252_1_15111 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) (ec53842_1252_1_13054 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_11974 s (ec53842_1252_1_12322 s) (ec53842_1252_1_12185 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_13054 s) (ec53842_1252_1_12030 s) (ec53842_1252_1_12461 s) (ec53842_1252_1_12218 s (ec53842_1252_1_12496 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_12663 s))

private theorem ec53842_1252_1_15141 :
    ∀ (s : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12324 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12166 s) (ec53842_1252_1_12324 s) (ec53842_1252_1_14387 s) (ec53842_1252_1_13880 s)

private theorem ec53842_1252_1_15220 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_315 (ec53842_1252_1_12795 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15226 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1123 ec53842_1252_1_315) :=
  fun (k : Nat) ↦ ec53842_1252_1_13174 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k)

private theorem ec53842_1252_1_15236 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) ec53842_1252_1_519 (ec53842_1252_1_13403 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_14056 s ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_13403 s) (ec53842_1252_1_14042 s)

private theorem ec53842_1252_1_15434 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14032 s) ec53842_1252_1_62 (ec53842_1252_1_12550 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_14056 s ec53842_1252_1_62 (ec53842_1252_1_12512 s) (ec53842_1252_1_12550 s) (ec53842_1252_1_15236 s)

private theorem ec53842_1252_1_15437 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_1252_1_2256) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_2256 Bool.true (nat_lit 20971071) (ec53842_1252_1_13202 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13176 k)) (ec53842_1252_1_15226 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15870 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_2241 ec53842_1252_1_1585) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13202 k ec53842_1252_1_914 (ec53842_1252_1_12414 k) ec53842_1252_1_2241 ec53842_1252_1_1585 (ec53842_1252_1_13226 k ec53842_1252_1_576 ec53842_1252_1_1894 (nat_lit 2097152) (ec53842_1252_1_13151 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k))) (ec53842_1252_1_13174 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k))

private theorem ec53842_1252_1_15941 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_8495 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1639 (ec53842_1252_1_13102 k) ec53842_1252_1_8495 ec53842_1252_1_3988 (ec53842_1252_1_12414 k) ec53842_1252_1_4213 ec53842_1252_1_1491 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2180 ec53842_1252_1_2590 (ec53842_1252_1_13174 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (ec53842_1252_1_13189 k ec53842_1252_1_2813 ec53842_1252_1_2467 (nat_lit 64) (ec53842_1252_1_13174 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)))) (ec53842_1252_1_13151 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_16048 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_5372 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_6039 ec53842_1252_1_5372) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_6039 ec53842_1252_1_5372 Bool.true Bool.true (ec53842_1252_1_13206 k ec53842_1252_1_2732 ec53842_1252_1_4512 Bool.false Bool.true (ec53842_1252_1_13217 k ec53842_1252_1_2377 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2245 (nat_lit 0) (ec53842_1252_1_13151 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13176 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13217 k ec53842_1252_1_4304 Bool.true (nat_lit 63) (ec53842_1252_1_13202 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2668 ec53842_1252_1_2302 (ec53842_1252_1_13226 k ec53842_1252_1_2813 ec53842_1252_1_2404 (nat_lit 10) (ec53842_1252_1_13151 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k))) (ec53842_1252_1_13189 k ec53842_1252_1_576 ec53842_1252_1_1907 (nat_lit 7) (ec53842_1252_1_15226 k)) ec53842_1252_1_11549)))

private theorem ec53842_1252_1_16210 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12322 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_13113 s) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12322 s) (nat_lit 0) ec53842_1252_1_1565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13201 s)) (ec53842_1252_1_13230 s ec53842_1252_1_62 (ec53842_1252_1_12322 s) ec53842_1252_1_1971 (ec53842_1252_1_14380 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_13235 s ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13201 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11948 s) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_13257 s) (ec53842_1252_1_13197 s ec53842_1252_1_519 (ec53842_1252_1_11948 s) (ec53842_1252_1_12487 s) (ec53842_1252_1_13231 s)) (ec53842_1252_1_12060 s)) (ec53842_1252_1_13235 s ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13201 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_927 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_13257 s) (ec53842_1252_1_13197 s (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14869 s)) ec53842_1252_1_5891) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13201 s) (ec53842_1252_1_12252 s) (ec53842_1252_1_12322 s) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13201 s) (ec53842_1252_1_11948 s) ec53842_1252_1_927 ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_13230 s ec53842_1252_1_519 (ec53842_1252_1_11948 s) (ec53842_1252_1_12487 s) (ec53842_1252_1_13231 s)) (ec53842_1252_1_13230 s (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14869 s))) (ec53842_1252_1_13197 s ec53842_1252_1_62 (ec53842_1252_1_12322 s) ec53842_1252_1_1971 (ec53842_1252_1_14380 s)) (ec53842_1252_1_12224 s))))

private theorem ec53842_1252_1_16224 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_12322 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_13412 s (ec53842_1252_1_16210 s)

private theorem ec53842_1252_1_16450 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_4764 c (ec53842_1252_1_12169 k) (ec53842_1252_1_11632 c) (ec53842_1252_1_4748 c (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13801 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15941 k (ec53842_1252_1_16048 k (ec53842_1252_1_13425 k (ec53842_1252_1_13397 k (ec53842_1252_1_15870 k (ec53842_1252_1_1290 (ec53842_1252_1_4661 c) (ec53842_1252_1_12414 k) (ec53842_1252_1_1061 (ec53842_1252_1_7424 c) ec53842_1252_1_5748 ec53842_1252_1_914 (ec53842_1252_1_4661 c) ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_7796 c) ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_7792 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11094 c))) (ec53842_1252_1_7800 c ec53842_1252_1_346 (ec53842_1252_1_4661 c) ec53842_1252_1_4299 (ec53842_1252_1_7809 c)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7796 c) ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7796 c) ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_7837 c ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_7834 c ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_7800 c (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec53842_1252_1_11094 c))) (ec53842_1252_1_7792 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10610 c)) ec53842_1252_1_6107)) (ec53842_1252_1_7837 c ec53842_1252_1_2894 (ec53842_1252_1_4661 c) ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_7834 c ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_7800 c ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 (ec53842_1252_1_10610 c))) (ec53842_1252_1_7792 c ec53842_1252_1_346 (ec53842_1252_1_4661 c) ec53842_1252_1_4299 (ec53842_1252_1_7809 c)) (ec53842_1252_1_4750 c ec53842_1252_1_2622 (ec53842_1252_1_4704 c ec53842_1252_1_2835 (ec53842_1252_1_988 c) (ec53842_1252_1_8742 c))).1))) (ec53842_1252_1_4748 c (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_4709 c (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13801 ι ec_h0 C c S k genericMarker)))))) (ec53842_1252_1_15437 k)))))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19766 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B) :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_910 B hB OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19872 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_533 p) (ec53842_1252_1_11713 s)

private theorem ec53842_1252_1_19879 :
    ∀ (s : Nat) (B y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_19703 s B)

private theorem ec53842_1252_1_19916 :
    ∀ (p : Nat.Primes), @Eq Real (ec53842_1252_1_19857 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19857 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19857 p)

private theorem ec53842_1252_1_19934 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B)))) (And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Max.max Real Real.instMax (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_ceil (ec53842_1252_1_19914 s B)

private theorem ec53842_1252_1_19935 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19883 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_19883 s p)

private theorem ec53842_1252_1_19940 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19703 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19703 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12204 s) → @LE.le Real Real.instLE (ec53842_1252_1_12204 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_19879 s B (ec53842_1252_1_12204 s)

private theorem ec53842_1252_1_19948 :
    ∀ (s : Nat) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_19914 s B) (@Nat.cast Real Real.instNatCast (@Nat.ceil Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (ec53842_1252_1_19914 s B))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19934 s B).1

private theorem ec53842_1252_1_19950 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19737 p) → @LE.le Real Real.instLE (ec53842_1252_1_19737 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)).2

private theorem ec53842_1252_1_19957 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LE.le Real Real.instLE (ec53842_1252_1_12322 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12322 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12544 s (ec53842_1252_1_19911 s p)

private theorem ec53842_1252_1_19958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16450 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_19963 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_19922 s B)

private theorem ec53842_1252_1_19970 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_533 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_599 (ec53842_1252_1_533 p) (@Nat.Prime.two_le (ec53842_1252_1_533 p) (ec53842_1252_1_441 p))

private theorem ec53842_1252_1_19977 :
    ∀ (s : Nat) (B y : Real), @LE.le Real Real.instLE (ec53842_1252_1_19906 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19906 s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_1252_1_19906 s B)

private theorem ec53842_1252_1_19983 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19813 s p)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12160 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_19813 s p) (ec53842_1252_1_12160 s)

private theorem ec53842_1252_1_20012 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LE.le Real Real.instLE (ec53842_1252_1_12834 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19911 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_13026 s (ec53842_1252_1_19911 s p)

private theorem ec53842_1252_1_20014 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11713 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19737 p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19950 s p).2.1

private theorem ec53842_1252_1_20015 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12834 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_20012 s p).1

private theorem ec53842_1252_1_20018 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12322 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19911 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19957 s p).1

private theorem ec53842_1252_1_20029 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20002 s p) (ec53842_1252_1_20002 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20002 s p)

private theorem ec53842_1252_1_20032 :
    ∀ (s : Nat) (p : Nat.Primes) (y z : Real), @Eq Real (ec53842_1252_1_12935 s (ec53842_1252_1_19883 s p)) z → @Eq Real y z → @Eq Real (ec53842_1252_1_12935 s (ec53842_1252_1_19883 s p)) y :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12935 s (ec53842_1252_1_19883 s p))

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20045 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_20040 s p)) (ec53842_1252_1_20040 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_20040 s p)

private theorem ec53842_1252_1_20049 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20025 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20068 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19953 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_19953 s B)

private theorem ec53842_1252_1_20080 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20025 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_20025 s p)

private theorem ec53842_1252_1_20135 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20102 s p) (ec53842_1252_1_20102 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20102 s p)

private theorem ec53842_1252_1_20138 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_20088 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20160 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20052 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20052 s p) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20052 s p)

private theorem ec53842_1252_1_20165 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20143 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20143 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_20143 s p)

private theorem ec53842_1252_1_20167 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20129 s p) y → @Eq Real y (ec53842_1252_1_20129 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20169 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12115 s (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20172 :
    ∀ (s : Nat) (p : Nat.Primes) (y z : Real), @Eq Real (ec53842_1252_1_20129 s p) y → @Eq Real y z → @Eq Real (ec53842_1252_1_20129 s p) z :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20175 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20159 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20159 s p)

private theorem ec53842_1252_1_20177 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_1252_1_20129 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20186 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19737 p) :=
  fun (p : Nat.Primes) ↦ ec53842_1252_1_2798 (ec53842_1252_1_19737 p) ec53842_1252_1_11554 (ec53842_1252_1_19970 p)

private theorem ec53842_1252_1_20193 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12834 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19911 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_20012 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_1252_1_20201 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20129 s p) y → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20202 :
    ∀ (s : Nat) (p : Nat.Primes) (a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19883 s p)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19911 s p)) b → @Eq Real (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p) → @Eq Real a b :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12915 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p)

private theorem ec53842_1252_1_20204 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12284 s (ec53842_1252_1_20129 s p)

private theorem ec53842_1252_1_20208 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_1252_1_11728 s B) (ec53842_1252_1_12085 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_28 (ec53842_1252_1_11728 s) (ec53842_1252_1_12085 s) (@ec53842_1252_1_334 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_1252_1_11970 s) ec53842_1252_1_800 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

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

private theorem ec53842_1252_1_20242 :
    ∀ (s : Nat) (p : Nat.Primes) (b : Real), @Eq Real (ec53842_1252_1_20198 s p) b → @LE.le Real Real.instLE b (ec53842_1252_1_20198 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_20198 s p)

private theorem ec53842_1252_1_20254 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20244 s p) y → @Eq Real y (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20260 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20225 s p) y → @Eq Real y (ec53842_1252_1_20225 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20225 s p)

private theorem ec53842_1252_1_20264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20244 s p) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20266 :
    ∀ (s : Nat) (p : Nat.Primes) (y z : Real), @Eq Real (ec53842_1252_1_20225 s p) y → @Eq Real y z → @Eq Real (ec53842_1252_1_20225 s p) z :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_1252_1_20225 s p)

private theorem ec53842_1252_1_20267 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20240 s p) (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20269 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20240 s p) y → @Eq Real y (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20276 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20225 s p) y → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20225 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20225 s p)

private theorem ec53842_1252_1_20279 :
    ∀ (s : Nat) (p : Nat.Primes) (a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_12025 s)) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_11827 s)) b → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) → @Eq Real a b :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_20129 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s)

private theorem ec53842_1252_1_20292 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19923 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19923 s p) (ec53842_1252_1_19973 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19973 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19923 s p) (ec53842_1252_1_19973 s p)

private theorem ec53842_1252_1_20319 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20339 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19999 s p) → @LE.le Real Real.instLE (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20028 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p)

private theorem ec53842_1252_1_20344 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).1 (ec53842_1252_1_20044 s B hB) (ec53842_1252_1_12998 s)

private theorem ec53842_1252_1_20346 :
    ∀ (c s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_20249 s p) c)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20249 s p))) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_1252_1_20249 s p) c).2.2.1

private theorem ec53842_1252_1_20370 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_19737 p) (ec53842_1252_1_11713 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_1252_1_19950 s p).1 (ec53842_1252_1_20186 p)

private theorem ec53842_1252_1_20406 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_1252_1_19923 s p) (ec53842_1252_1_19973 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) (ec53842_1252_1_20014 s p)

private theorem ec53842_1252_1_20416 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1189 (ec53842_1252_1_20396 s p)

private theorem ec53842_1252_1_20417 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_12508 s) (ec53842_1252_1_12771 s) → @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12771 s) (ec53842_1252_1_20088 s p)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12771 s) (ec53842_1252_1_20088 s p)

private theorem ec53842_1252_1_20420 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1057 (ec53842_1252_1_20396 s p)

private theorem ec53842_1252_1_20421 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_11827 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20049 s p (ec53842_1252_1_11827 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_20423 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20088 s p) → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_12329 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12329 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12025 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20049 s p (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_12329 s)

private theorem ec53842_1252_1_20427 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1275 (ec53842_1252_1_20396 s p)

private theorem ec53842_1252_1_20431 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1142 (ec53842_1252_1_20396 s p)

private theorem ec53842_1252_1_20435 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20410 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20410 s p)

private theorem ec53842_1252_1_20448 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20410 s p)

private theorem ec53842_1252_1_20452 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_1252_1_20028 s p) (ec53842_1252_1_20025 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19983 s p)

private theorem ec53842_1252_1_20456 :
    ∀ (s : Nat) (p : Nat.Primes) (z : Real), @Eq Real (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) z → @Eq Real (ec53842_1252_1_20244 s p) z → @Eq Real (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12683 s (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20500 :
    ∀ (s : Nat) (p : Nat.Primes) (c : Real), @Eq Real (ec53842_1252_1_20129 s p) (ec53842_1252_1_20189 s p) → @Eq Real (ec53842_1252_1_11827 s) (ec53842_1252_1_12185 s) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20189 s p) (ec53842_1252_1_12185 s)) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20129 s p) (ec53842_1252_1_11827 s)) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20177 s p (ec53842_1252_1_11827 s) (ec53842_1252_1_20189 s p) (ec53842_1252_1_12185 s)

private theorem ec53842_1252_1_20515 :
    ∀ (s : Nat) (p : Nat.Primes) (z : Real), @Eq Real (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) z → @Eq Real (ec53842_1252_1_20240 s p) z → @Eq Real (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_20178 s p (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p)

private theorem ec53842_1252_1_20521 :
    ∀ (s : Nat) (B a : Real), @Eq Real (ec53842_1252_1_19776 s B a) (ec53842_1252_1_19769 s B a) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_28 (ec53842_1252_1_19776 s B) (ec53842_1252_1_19769 s B) (@ec53842_1252_1_334 (ec53842_1252_1_19687 s B) (ec53842_1252_1_19703 s B) ec53842_1252_1_1280 (ec53842_1252_1_20208 s B))

private theorem ec53842_1252_1_20522 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12204 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20524 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12322 s) (ec53842_1252_1_19911 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20018 s p (ec53842_1252_1_16210 s) (ec53842_1252_1_20370 s p)

private theorem ec53842_1252_1_20547 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576) (ec53842_1252_1_20088 s p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_20088 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12218 s (ec53842_1252_1_20088 s p) (ec53842_1252_1_20088 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_20088 s p))

private theorem ec53842_1252_1_20554 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11827 s) (ec53842_1252_1_20088 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_11965 s (ec53842_1252_1_20088 s p) ec53842_1252_1_576 (ec53842_1252_1_20088 s p) (ec53842_1252_1_20138 s p)

private theorem ec53842_1252_1_20562 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_1252_1_689 (ec53842_1252_1_19755 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_1252_1_19882 s p (ec53842_1252_1_12160 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_1252_1_4 (ec53842_1252_1_689 (ec53842_1252_1_19755 s p)) (ec53842_1252_1_19882 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_1252_1_12160 s) (@ec53842_1252_1_341 (ec53842_1252_1_19755 s p) (ec53842_1252_1_19813 s p) ec53842_1252_1_689 (@ec53842_1252_1_283 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_1252_1_11713 s) (ec53842_1252_1_19712 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s))) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_1252_1_20563 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20088 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20088 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12094 s (ec53842_1252_1_20088 s p) ec53842_1252_1_576 (ec53842_1252_1_20088 s p) (ec53842_1252_1_20138 s p)

private theorem ec53842_1252_1_20565 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1057 (ec53842_1252_1_20560 s p)

private theorem ec53842_1252_1_20566 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1275 (ec53842_1252_1_20560 s p)

private theorem ec53842_1252_1_20569 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1189 (ec53842_1252_1_20560 s p)

private theorem ec53842_1252_1_20570 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_1142 (ec53842_1252_1_20560 s p)

private theorem ec53842_1252_1_20574 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20567 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20567 s p)

private theorem ec53842_1252_1_20575 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20567 s p)

private theorem ec53842_1252_1_20594 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_19977 s B (ec53842_1252_1_19953 s B) (ec53842_1252_1_19948 s B) (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20595 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19906 s B) (ec53842_1252_1_19953 s B) (ec53842_1252_1_20344 s B hB) (ec53842_1252_1_19948 s B)

private theorem ec53842_1252_1_20607 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20249 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20225 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20249 s p) (ec53842_1252_1_20225 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_20111 s p) (ec53842_1252_1_11817 s))

private theorem ec53842_1252_1_20611 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p)) (ec53842_1252_1_20244 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12508 s) (ec53842_1252_1_20028 s p)) (ec53842_1252_1_20102 s p) → @Eq Real (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) → @Eq Real (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12508 s) (ec53842_1252_1_20025 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p)

private theorem ec53842_1252_1_20613 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_12025 s)) (ec53842_1252_1_20240 s p) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20159 s p) (ec53842_1252_1_11827 s)) (ec53842_1252_1_20244 s p) → @Eq Real (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) → @Eq Real (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_20159 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p)

private theorem ec53842_1252_1_20631 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s)) (ec53842_1252_1_20040 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19883 s p) (ec53842_1252_1_12322 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_20040 s p) (ec53842_1252_1_19935 s p) (ec53842_1252_1_12461 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_19883 s p) ec53842_1252_1_576 (ec53842_1252_1_12496 s) (ec53842_1252_1_12496 s) (ec53842_1252_1_12663 s))

private theorem ec53842_1252_1_20646 :
    ∀ (c s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20296 c s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20282 c s p)) :=
  fun (c s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20296 c s p) (ec53842_1252_1_20282 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_20216 s p) c)

private theorem ec53842_1252_1_20748 :
    ∀ (s : Nat) (B : Real), @Eq Nat (ec53842_1252_1_19724 s B) (ec53842_1252_1_19922 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Nat (ec53842_1252_1_19724 s B) (ec53842_1252_1_1098 (ec53842_1252_1_19894 s B)) (ec53842_1252_1_19922 s B) (OAI.NumberTheory.Transcendence.LoopD.Engine.jets_def s B) (@congrArg Real Nat (ec53842_1252_1_19894 s B) (ec53842_1252_1_19914 s B) ec53842_1252_1_1098 (ec53842_1252_1_20521 s B (ec53842_1252_1_11962 s)))

private theorem ec53842_1252_1_20750 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12834 s) (ec53842_1252_1_19883 s p)) (ec53842_1252_1_20117 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12944 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_13054 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_20117 s p) (ec53842_1252_1_15111 s) (ec53842_1252_1_19935 s p) (ec53842_1252_1_13108 s (ec53842_1252_1_19978 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_20210 s p))

private theorem ec53842_1252_1_20780 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_519 (ec53842_1252_1_20381 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20416 s p ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_20381 s p) (ec53842_1252_1_20420 s p)

private theorem ec53842_1252_1_20857 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_12025 s)) (ec53842_1252_1_20189 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20423 s p (ec53842_1252_1_20189 s p) (ec53842_1252_1_20080 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_20563 s p)

private theorem ec53842_1252_1_20859 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_20025 s p) (ec53842_1252_1_11827 s)) (ec53842_1252_1_20184 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20421 s p (ec53842_1252_1_20184 s p) (ec53842_1252_1_20080 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20554 s p)

private theorem ec53842_1252_1_20972 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_519 (ec53842_1252_1_20377 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20569 s p ec53842_1252_1_519 (ec53842_1252_1_20198 s p) (ec53842_1252_1_20377 s p) (ec53842_1252_1_20565 s p)

private theorem ec53842_1252_1_21002 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_62 (ec53842_1252_1_20097 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20416 s p ec53842_1252_1_62 (ec53842_1252_1_20052 s p) (ec53842_1252_1_20097 s p) (ec53842_1252_1_20780 s p)

private theorem ec53842_1252_1_21068 :
    ∀ (c k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) d t :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)

private theorem ec53842_1252_1_21069 :
    ∀ (c k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3805 d) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)

private theorem ec53842_1252_1_21070 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)

private theorem ec53842_1252_1_21072 :
    ∀ (c k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 d) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)

private theorem ec53842_1252_1_21074 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3530 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)

private theorem ec53842_1252_1_21075 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)

private theorem ec53842_1252_1_21076 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3530 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)

private theorem ec53842_1252_1_21077 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21078 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21079 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21080 :
    ∀ (c k s : Nat) (p : Nat.Primes) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21081 :
    ∀ (c k s : Nat) (p : Nat.Primes) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21084 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21085 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) d t :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)

private theorem ec53842_1252_1_21087 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21089 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21067 c k s p)

private theorem ec53842_1252_1_21090 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21091 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21092 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21093 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) Bool.false :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21094 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) Bool.false :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21095 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) Bool.false :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21097 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21098 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) Bool.true :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21086 c s p B)

private theorem ec53842_1252_1_21099 :
    ∀ (c k s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) ec53842_1252_1_2813 ec53842_1252_1_4319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_4319) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21079 c k s p ec53842_1252_1_2813 ec53842_1252_1_4319

private theorem ec53842_1252_1_21102 :
    ∀ (c k s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) ec53842_1252_1_576 ec53842_1252_1_4031 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_4031) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21079 c k s p ec53842_1252_1_576 ec53842_1252_1_4031

private theorem ec53842_1252_1_21264 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12450 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_19911 s p) (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12445 s (ec53842_1252_1_19883 s p)) (ec53842_1252_1_20028 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12384 s (ec53842_1252_1_19883 s p) (ec53842_1252_1_12496 s) (ec53842_1252_1_19978 s p) (ec53842_1252_1_20040 s p) (ec53842_1252_1_12461 s) (ec53842_1252_1_19935 s p) (ec53842_1252_1_20210 s p)) (ec53842_1252_1_20631 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_19999 s p)) (ec53842_1252_1_19872 s p)

private theorem ec53842_1252_1_21265 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_62 (ec53842_1252_1_20321 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20569 s p ec53842_1252_1_62 (ec53842_1252_1_12324 s) (ec53842_1252_1_20321 s p) (ec53842_1252_1_20972 s p)

private theorem ec53842_1252_1_21271 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_19857 p) (ec53842_1252_1_11840 s) (ec53842_1252_1_11855 s) (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_19918 p (ec53842_1252_1_11840 s)) (ec53842_1252_1_19923 s p) (ec53842_1252_1_20027 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_19857 p) (ec53842_1252_1_11840 s) (ec53842_1252_1_19939 p) (ec53842_1252_1_12164 s) (ec53842_1252_1_20027 s p) (ec53842_1252_1_19916 p) (ec53842_1252_1_11963 s) (ec53842_1252_1_11988 s (ec53842_1252_1_19939 p) ec53842_1252_1_576 (ec53842_1252_1_19939 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_19939 p)))) (ec53842_1252_1_12038 s (ec53842_1252_1_19857 p) (ec53842_1252_1_12164 s) (ec53842_1252_1_19939 p) (ec53842_1252_1_20027 s p) (ec53842_1252_1_11963 s) (ec53842_1252_1_19916 p) (ec53842_1252_1_12165 s (ec53842_1252_1_19939 p) (ec53842_1252_1_19939 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_19939 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20000 s p)) (ec53842_1252_1_11784 s)

private theorem ec53842_1252_1_21300 :
    ∀ (k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) d t :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)

private theorem ec53842_1252_1_21301 :
    ∀ (k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5281 d) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)

private theorem ec53842_1252_1_21303 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)

private theorem ec53842_1252_1_21304 :
    ∀ (k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 d) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)

private theorem ec53842_1252_1_21305 :
    ∀ (k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21306 :
    ∀ (k s : Nat) (p : Nat.Primes) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21307 :
    ∀ (k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21308 :
    ∀ (k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21309 :
    ∀ (k s : Nat) (p : Nat.Primes) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21310 :
    ∀ (k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21311 :
    ∀ (k s : Nat) (p : Nat.Primes) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21312 :
    ∀ (k s : Nat) (p : Nat.Primes) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21302 k s p)

private theorem ec53842_1252_1_21316 :
    ∀ (k s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) ec53842_1252_1_576 ec53842_1252_1_5687 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5687) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21311 k s p ec53842_1252_1_576 ec53842_1252_1_5687

private theorem ec53842_1252_1_21317 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_1252_1_19999 s p) (ec53842_1252_1_20028 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (ec53842_1252_1_21264 s p)

private theorem ec53842_1252_1_21318 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20028 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19999 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_20028 s p) (ec53842_1252_1_19999 s p) (ec53842_1252_1_21264 s p)

private theorem ec53842_1252_1_21320 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19923 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20000 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_19923 s p) (ec53842_1252_1_20000 s p) (ec53842_1252_1_21271 s p)

private theorem ec53842_1252_1_21353 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_20028 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20339 s p (ec53842_1252_1_20524 s p) (ec53842_1252_1_21317 s p)

private theorem ec53842_1252_1_21372 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20225 s p) (ec53842_1252_1_20214 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_12225 s (ec53842_1252_1_20143 s p) (ec53842_1252_1_20129 s p) (ec53842_1252_1_20225 s p) (ec53842_1252_1_20214 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12144 s (ec53842_1252_1_20143 s p)) (ec53842_1252_1_20225 s p) (ec53842_1252_1_20246 s p) (ec53842_1252_1_12208 s (ec53842_1252_1_20143 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20213 s p) (ec53842_1252_1_20246 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_20165 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_20143 s p) (ec53842_1252_1_12329 s) ec53842_1252_1_576 (ec53842_1252_1_12329 s) (ec53842_1252_1_12366 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_20143 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_20213 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20246 s p) (ec53842_1252_1_20165 s p) (ec53842_1252_1_12073 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_20143 s p) ec53842_1252_1_576 (ec53842_1252_1_12329 s) (ec53842_1252_1_12329 s) (ec53842_1252_1_12347 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_20214 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_19996 s p) (ec53842_1252_1_11817 s))

private theorem ec53842_1252_1_21433 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_3659 (ec53842_1252_1_20989 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_3659 (ec53842_1252_1_12098 s) (ec53842_1252_1_20989 c k s p) (ec53842_1252_1_21070 c k s p)

private theorem ec53842_1252_1_21434 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_3237 (ec53842_1252_1_20916 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_3237 (ec53842_1252_1_20345 c s p) (ec53842_1252_1_20916 c s p B) (ec53842_1252_1_21075 c s p B)

private theorem ec53842_1252_1_21463 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_5069 (ec53842_1252_1_21273 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_5069 (ec53842_1252_1_11838 s) (ec53842_1252_1_21273 k s p) (ec53842_1252_1_21303 k s p)

private theorem ec53842_1252_1_21474 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_3086 (ec53842_1252_1_20824 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_3086 (ec53842_1252_1_20324 c s p) (ec53842_1252_1_20824 c s p B) (ec53842_1252_1_21434 c s p B)

private theorem ec53842_1252_1_21478 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_3534 (ec53842_1252_1_20956 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_3534 (ec53842_1252_1_19943 p) (ec53842_1252_1_20956 c k s p) (ec53842_1252_1_21433 c k s p)

private theorem ec53842_1252_1_21508 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_2871 (ec53842_1252_1_20786 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_2871 (ec53842_1252_1_12342 s) (ec53842_1252_1_20786 c s p B) (ec53842_1252_1_21474 c s p B)

private theorem ec53842_1252_1_21514 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_3243 (ec53842_1252_1_20926 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_3243 (ec53842_1252_1_11878 s) (ec53842_1252_1_20926 c k s p) (ec53842_1252_1_21478 c k s p)

private theorem ec53842_1252_1_21515 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 ec53842_1252_1_3243) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21072 c k s p ec53842_1252_1_3243 (ec53842_1252_1_11878 s) (ec53842_1252_1_20926 c k s p) (ec53842_1252_1_21478 c k s p)

private theorem ec53842_1252_1_21521 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4947 (ec53842_1252_1_21267 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4947 (ec53842_1252_1_12219 s) (ec53842_1252_1_21267 k s p) (ec53842_1252_1_21463 k s p)

private theorem ec53842_1252_1_21522 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) (ec53842_1252_1_12219 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 ec53842_1252_1_4947) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21304 k s p ec53842_1252_1_4947 (ec53842_1252_1_12219 s) (ec53842_1252_1_21267 k s p) (ec53842_1252_1_21463 k s p)

private theorem ec53842_1252_1_21538 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_2661 (ec53842_1252_1_20734 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_2661 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20734 c s p B) (ec53842_1252_1_21508 c s p B)

private theorem ec53842_1252_1_21551 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_3070 (ec53842_1252_1_20878 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_3070 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20878 c k s p) (ec53842_1252_1_21514 c k s p)

private theorem ec53842_1252_1_21560 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_2489 (ec53842_1252_1_20675 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_2489 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20675 c s p B) (ec53842_1252_1_21538 c s p B)

private theorem ec53842_1252_1_21570 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4754 (ec53842_1252_1_21263 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4754 (ec53842_1252_1_12080 s) (ec53842_1252_1_21263 k s p) (ec53842_1252_1_21521 k s p)

private theorem ec53842_1252_1_21575 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_2862 (ec53842_1252_1_20861 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_2862 (ec53842_1252_1_12175 s) (ec53842_1252_1_20861 c k s p) (ec53842_1252_1_21551 c k s p)

private theorem ec53842_1252_1_21583 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_2282 (ec53842_1252_1_20659 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_2282 (ec53842_1252_1_11868 s) (ec53842_1252_1_20659 c s p B) (ec53842_1252_1_21560 c s p B)

private theorem ec53842_1252_1_21594 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_2663 (ec53842_1252_1_20800 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_2663 (ec53842_1252_1_19857 p) (ec53842_1252_1_20800 c k s p) (ec53842_1252_1_21575 c k s p)

private theorem ec53842_1252_1_21601 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_2077 (ec53842_1252_1_20620 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_2077 (ec53842_1252_1_11923 s) (ec53842_1252_1_20620 c s p B) (ec53842_1252_1_21583 c s p B)

private theorem ec53842_1252_1_21602 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3530 ec53842_1252_1_2077) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21074 c s p B ec53842_1252_1_2077 (ec53842_1252_1_11923 s) (ec53842_1252_1_20620 c s p B) (ec53842_1252_1_21583 c s p B)

private theorem ec53842_1252_1_21610 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4571 (ec53842_1252_1_21260 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4571 (ec53842_1252_1_12281 s) (ec53842_1252_1_21260 k s p) (ec53842_1252_1_21570 k s p)

private theorem ec53842_1252_1_21619 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_2528 (ec53842_1252_1_20719 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_2528 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20719 c k s p) (ec53842_1252_1_21594 c k s p)

private theorem ec53842_1252_1_21625 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_1420 (ec53842_1252_1_20597 c s p B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_1420 (ec53842_1252_1_12288 s) (ec53842_1252_1_20597 c s p B) (ec53842_1252_1_21601 c s p B)

private theorem ec53842_1252_1_21642 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_2320 (ec53842_1252_1_20690 c k s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_2320 (ec53842_1252_1_12169 k) (ec53842_1252_1_20690 c k s p) (ec53842_1252_1_21619 c k s p)

private theorem ec53842_1252_1_21643 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_1242 (ec53842_1252_1_20376 s B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_1242 (ec53842_1252_1_20336 c s p) (ec53842_1252_1_20376 s B) (ec53842_1252_1_21625 c s p B)

private theorem ec53842_1252_1_21652 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4348 (ec53842_1252_1_21244 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4348 (ec53842_1252_1_12209 s) (ec53842_1252_1_21244 k s p) (ec53842_1252_1_21610 k s p)

private theorem ec53842_1252_1_21660 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_837 (ec53842_1252_1_19976 s B) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_837 (ec53842_1252_1_20054 s B) (ec53842_1252_1_19976 s B) (ec53842_1252_1_21643 c s p B)

private theorem ec53842_1252_1_21664 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_1871 (ec53842_1252_1_20672 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_1871 (ec53842_1252_1_11895 k) (ec53842_1252_1_20672 c s p) (ec53842_1252_1_21642 c k s p)

private theorem ec53842_1252_1_21665 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 ec53842_1252_1_1871) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21072 c k s p ec53842_1252_1_1871 (ec53842_1252_1_11895 k) (ec53842_1252_1_20672 c s p) (ec53842_1252_1_21642 c k s p)

private theorem ec53842_1252_1_21681 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_545 (ec53842_1252_1_12748 s) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_545 (ec53842_1252_1_19754 B) (ec53842_1252_1_12748 s) (ec53842_1252_1_21660 c s p B)

private theorem ec53842_1252_1_21688 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_1411 (ec53842_1252_1_20656 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_1411 (ec53842_1252_1_4661 c) (ec53842_1252_1_20656 c s p) (ec53842_1252_1_21664 c k s p)

private theorem ec53842_1252_1_21696 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4301 (ec53842_1252_1_21213 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4301 (ec53842_1252_1_11878 s) (ec53842_1252_1_21213 k s p) (ec53842_1252_1_21652 k s p)

private theorem ec53842_1252_1_21698 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) ec53842_1252_1_267 ec53842_1252_1_1956 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21085 c s p B ec53842_1252_1_267 (ec53842_1252_1_12272 s) ec53842_1252_1_1956 (ec53842_1252_1_21681 c s p B)

private theorem ec53842_1252_1_21710 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_1103 (ec53842_1252_1_20505 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_1103 (ec53842_1252_1_20343 s p) (ec53842_1252_1_20505 c s p) (ec53842_1252_1_21688 c k s p)

private theorem ec53842_1252_1_21725 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_778 (ec53842_1252_1_20428 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_778 (ec53842_1252_1_614 c) (ec53842_1252_1_20428 c s p) (ec53842_1252_1_21710 c k s p)

private theorem ec53842_1252_1_21727 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_4104 (ec53842_1252_1_21143 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_4104 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21143 k s p) (ec53842_1252_1_21696 k s p)

private theorem ec53842_1252_1_21737 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_462 ec53842_1252_1_4443 :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_462 (ec53842_1252_1_20369 c s p) ec53842_1252_1_4443 (ec53842_1252_1_21725 c k s p)

private theorem ec53842_1252_1_21750 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 ec53842_1252_1_126) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21072 c k s p ec53842_1252_1_126 ec53842_1252_1_2813 ec53842_1252_1_1611 (ec53842_1252_1_21737 c k s p)

private theorem ec53842_1252_1_21751 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_126 ec53842_1252_1_1611 :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21068 c k s p ec53842_1252_1_126 ec53842_1252_1_2813 ec53842_1252_1_1611 (ec53842_1252_1_21737 c k s p)

private theorem ec53842_1252_1_21755 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_3946 (ec53842_1252_1_21101 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_3946 (ec53842_1252_1_19923 s p) (ec53842_1252_1_21101 k s p) (ec53842_1252_1_21727 k s p)

private theorem ec53842_1252_1_21756 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) (ec53842_1252_1_19923 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 ec53842_1252_1_3946) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21304 k s p ec53842_1252_1_3946 (ec53842_1252_1_19923 s p) (ec53842_1252_1_21101 k s p) (ec53842_1252_1_21727 k s p)

private theorem ec53842_1252_1_21760 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 (nat_lit 1)) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21072 c k s p (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650598173055508220557280457523300)) (ec53842_1252_1_21751 c k s p)

private theorem ec53842_1252_1_21778 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_3647 (ec53842_1252_1_20967 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_3647 (ec53842_1252_1_20277 s p) (ec53842_1252_1_20967 k s p) (ec53842_1252_1_21755 k s p)

private theorem ec53842_1252_1_21804 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_3435 (ec53842_1252_1_20902 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_3435 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20902 k s p) (ec53842_1252_1_21778 k s p)

private theorem ec53842_1252_1_21825 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_3311 (ec53842_1252_1_20886 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_3311 (ec53842_1252_1_11868 s) (ec53842_1252_1_20886 k s p) (ec53842_1252_1_21804 k s p)

private theorem ec53842_1252_1_21846 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_2950 (ec53842_1252_1_20870 k s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_2950 (ec53842_1252_1_12169 k) (ec53842_1252_1_20870 k s p) (ec53842_1252_1_21825 k s p)

private theorem ec53842_1252_1_21866 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_2855 (ec53842_1252_1_20839 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_2855 (ec53842_1252_1_11895 k) (ec53842_1252_1_20839 s p) (ec53842_1252_1_21846 k s p)

private theorem ec53842_1252_1_21889 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_2629 (ec53842_1252_1_20801 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_2629 (ec53842_1252_1_12512 s) (ec53842_1252_1_20801 s p) (ec53842_1252_1_21866 k s p)

private theorem ec53842_1252_1_21911 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_2538 (ec53842_1252_1_20716 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_2538 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20716 s p) (ec53842_1252_1_21889 k s p)

private theorem ec53842_1252_1_21924 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_2160 (ec53842_1252_1_20608 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_2160 (ec53842_1252_1_20283 s p) (ec53842_1252_1_20608 s p) (ec53842_1252_1_21911 k s p)

private theorem ec53842_1252_1_21935 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_1883 (ec53842_1252_1_20592 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_1883 ec53842_1252_1_2813 (ec53842_1252_1_20592 s p) (ec53842_1252_1_21924 k s p)

private theorem ec53842_1252_1_21946 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_1466 (ec53842_1252_1_20564 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_1466 (ec53842_1252_1_12135 s) (ec53842_1252_1_20564 s p) (ec53842_1252_1_21935 k s p)

private theorem ec53842_1252_1_21947 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) (ec53842_1252_1_12135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 ec53842_1252_1_1466) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21304 k s p ec53842_1252_1_1466 (ec53842_1252_1_12135 s) (ec53842_1252_1_20564 s p) (ec53842_1252_1_21935 k s p)

private theorem ec53842_1252_1_21957 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_1255 (ec53842_1252_1_20526 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_1255 (ec53842_1252_1_12743 s) (ec53842_1252_1_20526 s p) (ec53842_1252_1_21946 k s p)

private theorem ec53842_1252_1_21964 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_835 (ec53842_1252_1_20454 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_835 (ec53842_1252_1_12166 s) (ec53842_1252_1_20454 s p) (ec53842_1252_1_21957 k s p)

private theorem ec53842_1252_1_21971 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 ec53842_1252_1_459) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21304 k s p ec53842_1252_1_459 ec53842_1252_1_576 (ec53842_1252_1_20389 s p) (ec53842_1252_1_21964 k s p)

private theorem ec53842_1252_1_21972 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_459 (ec53842_1252_1_20389 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_459 ec53842_1252_1_576 (ec53842_1252_1_20389 s p) (ec53842_1252_1_21964 k s p)

private theorem ec53842_1252_1_21978 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5687) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21316 k s p (nat_lit 1048576) (ec53842_1252_1_21971 k s p)

private theorem ec53842_1252_1_21979 :
    ∀ (k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) ec53842_1252_1_168 (ec53842_1252_1_20298 s p) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21300 k s p ec53842_1252_1_168 (ec53842_1252_1_11914 s) (ec53842_1252_1_20298 s p) (ec53842_1252_1_21972 k s p)

private theorem ec53842_1252_1_22035 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_4503 ec53842_1252_1_7119) (Bool.or Bool.true Bool.true) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p ec53842_1252_1_4503 ec53842_1252_1_7119 Bool.true Bool.true (ec53842_1252_1_21080 c k s p ec53842_1252_1_4273 Bool.true (nat_lit 316912649543263876763080495121039359) (ec53842_1252_1_21077 c k s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_4031 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21067 c k s p)) (ec53842_1252_1_21760 c k s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_21080 c k s p ec53842_1252_1_6932 Bool.true (nat_lit 786431) (ec53842_1252_1_21077 c k s p ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_4451 ec53842_1252_1_4250 (ec53842_1252_1_21089 c k s p ec53842_1252_1_2813 ec53842_1252_1_4232 (nat_lit 100) (ec53842_1252_1_21069 c k s p ec53842_1252_1_126 ec53842_1252_1_2813 ec53842_1252_1_1611 (ec53842_1252_1_21737 c k s p))) (ec53842_1252_1_21102 c k s p (nat_lit 70) (ec53842_1252_1_21760 c k s p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))

private theorem ec53842_1252_1_22056 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9937 ec53842_1252_1_9370) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_9937 ec53842_1252_1_9370 Bool.false Bool.false (ec53842_1252_1_21312 k s p ec53842_1252_1_9900 Bool.false (nat_lit 699) (ec53842_1252_1_21305 k s p (ec53842_1252_1_12080 s) (ec53842_1252_1_12219 s) ec53842_1252_1_7752 ec53842_1252_1_7830 (ec53842_1252_1_21301 k s p ec53842_1252_1_4754 (ec53842_1252_1_12080 s) (ec53842_1252_1_21263 k s p) (ec53842_1252_1_21521 k s p)) (ec53842_1252_1_21522 k s p) (ec53842_1252_1_12067 s))) (ec53842_1252_1_21312 k s p ec53842_1252_1_9330 Bool.false (nat_lit 1791999) (ec53842_1252_1_21305 k s p (ec53842_1252_1_11838 s) (ec53842_1252_1_11914 s) ec53842_1252_1_7912 ec53842_1252_1_5514 (ec53842_1252_1_21301 k s p ec53842_1252_1_5069 (ec53842_1252_1_11838 s) (ec53842_1252_1_21273 k s p) (ec53842_1252_1_21303 k s p)) (ec53842_1252_1_21304 k s p ec53842_1252_1_168 (ec53842_1252_1_11914 s) (ec53842_1252_1_20298 s p) (ec53842_1252_1_21972 k s p)) (ec53842_1252_1_11736 s)))

private theorem ec53842_1252_1_22060 :
    ∀ (k s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_20277 s p) (ec53842_1252_1_20183 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_7184 ec53842_1252_1_5340) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21305 k s p (ec53842_1252_1_20277 s p) (ec53842_1252_1_20183 s p) ec53842_1252_1_7184 ec53842_1252_1_5340 (ec53842_1252_1_21301 k s p ec53842_1252_1_3647 (ec53842_1252_1_20277 s p) (ec53842_1252_1_20967 k s p) (ec53842_1252_1_21755 k s p)) (ec53842_1252_1_21304 k s p (nat_lit 1) (ec53842_1252_1_20183 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20763508359450288047528906652204634295600)) (ec53842_1252_1_21979 k s p))

private theorem ec53842_1252_1_22105 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11868 s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_6913 ec53842_1252_1_5795) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21308 k s p (ec53842_1252_1_11868 s) ec53842_1252_1_965 ec53842_1252_1_6913 ec53842_1252_1_5795 (ec53842_1252_1_21304 k s p ec53842_1252_1_3311 (ec53842_1252_1_11868 s) (ec53842_1252_1_20886 k s p) (ec53842_1252_1_21804 k s p)) (ec53842_1252_1_21978 k s p)

private theorem ec53842_1252_1_22186 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add ec53842_1252_1_6526 ec53842_1252_1_8666) (Bool.or Bool.false Bool.false) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21092 c s p B ec53842_1252_1_6526 ec53842_1252_1_8666 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_6390 Bool.false (nat_lit 1) (ec53842_1252_1_21095 c s p B ec53842_1252_1_984 (ec53842_1252_1_19754 B) ec53842_1252_1_3669 ec53842_1252_1_4106 (ec53842_1252_1_21076 c s p B (nat_lit 1) ec53842_1252_1_984 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) (ec53842_1252_1_21698 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_545 (ec53842_1252_1_19754 B) (ec53842_1252_1_12748 s) (ec53842_1252_1_21660 c s p B)) (ec53842_1252_1_19766 B hB))) (ec53842_1252_1_21090 c s p B ec53842_1252_1_8590 Bool.false (nat_lit 1) (ec53842_1252_1_21094 c s p B (ec53842_1252_1_19860 s B) (ec53842_1252_1_19811 s B) ec53842_1252_1_6437 ec53842_1252_1_5212 (ec53842_1252_1_21091 c s p B (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_3933 ec53842_1252_1_4076 (ec53842_1252_1_21076 c s p B ec53842_1252_1_267 (ec53842_1252_1_12272 s) ec53842_1252_1_1956 (ec53842_1252_1_21681 c s p B)) (ec53842_1252_1_21076 c s p B ec53842_1252_1_545 (ec53842_1252_1_19754 B) (ec53842_1252_1_12748 s) (ec53842_1252_1_21660 c s p B))) (ec53842_1252_1_21074 c s p B ec53842_1252_1_2661 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20734 c s p B) (ec53842_1252_1_21508 c s p B)) (ec53842_1252_1_20319 s B hB)))

private theorem ec53842_1252_1_22297 :
    ∀ (k s : Nat) (p : Nat.Primes), @Eq Real (ec53842_1252_1_12166 s) (ec53842_1252_1_12135 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_5832 ec53842_1252_1_6038) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21305 k s p (ec53842_1252_1_12166 s) (ec53842_1252_1_12135 s) ec53842_1252_1_5832 ec53842_1252_1_6038 (ec53842_1252_1_21301 k s p ec53842_1252_1_835 (ec53842_1252_1_12166 s) (ec53842_1252_1_20454 s p) (ec53842_1252_1_21957 k s p)) (ec53842_1252_1_21947 k s p)

private theorem ec53842_1252_1_22298 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_5832 ec53842_1252_1_6038) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22297 k s p (ec53842_1252_1_12061 s)

private theorem ec53842_1252_1_22320 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ (nat_lit 1399)) ec53842_1252_1_8630) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p ec53842_1252_1_8630 Bool.false (nat_lit 1399) (ec53842_1252_1_22298 k s p)

private theorem ec53842_1252_1_22331 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_7184 ec53842_1252_1_5340) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22060 k s p (ec53842_1252_1_20276 s p (ec53842_1252_1_20102 s p) (ec53842_1252_1_20266 s p (ec53842_1252_1_20244 s p) (ec53842_1252_1_20102 s p) (ec53842_1252_1_20254 s p (ec53842_1252_1_20225 s p) (ec53842_1252_1_20260 s p (ec53842_1252_1_20244 s p) (ec53842_1252_1_20266 s p (ec53842_1252_1_20240 s p) (ec53842_1252_1_20244 s p) (ec53842_1252_1_20269 s p (ec53842_1252_1_20225 s p) (ec53842_1252_1_20260 s p (ec53842_1252_1_20240 s p) (ec53842_1252_1_20266 s p (ec53842_1252_1_20214 s p) (ec53842_1252_1_20240 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_20214 s p) (ec53842_1252_1_20225 s p) (ec53842_1252_1_20260 s p (ec53842_1252_1_20214 s p) (ec53842_1252_1_21372 s p))) (ec53842_1252_1_20279 s p (ec53842_1252_1_20214 s p) (ec53842_1252_1_20240 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_20218 s p) (ec53842_1252_1_20214 s p) (ec53842_1252_1_20241 s p) (ec53842_1252_1_20177 s p (ec53842_1252_1_12025 s) (ec53842_1252_1_20189 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20241 s p) (ec53842_1252_1_20857 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_20169 s p (ec53842_1252_1_12329 s) (ec53842_1252_1_20189 s p) (ec53842_1252_1_20563 s p))) (ec53842_1252_1_12208 s (ec53842_1252_1_20129 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20189 s p) (ec53842_1252_1_20241 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_20857 s p) (ec53842_1252_1_12250 s (ec53842_1252_1_20189 s p) (ec53842_1252_1_20189 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_20189 s p))))) (ec53842_1252_1_20267 s p) (ec53842_1252_1_11915 s))))) (ec53842_1252_1_20613 s p (ec53842_1252_1_20515 s p (ec53842_1252_1_20227 s p) (ec53842_1252_1_20236 s p (ec53842_1252_1_20184 s p) (ec53842_1252_1_12329 s) (ec53842_1252_1_20227 s p) (ec53842_1252_1_20859 s p) (ec53842_1252_1_12073 s) (ec53842_1252_1_12094 s (ec53842_1252_1_20184 s p) ec53842_1252_1_576 (ec53842_1252_1_20184 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_20184 s p)))) (ec53842_1252_1_20500 s p (ec53842_1252_1_20227 s p) (ec53842_1252_1_20857 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20231 s p (ec53842_1252_1_20184 s p) (ec53842_1252_1_20554 s p)))) (ec53842_1252_1_20264 s p) (ec53842_1252_1_11915 s))))) (ec53842_1252_1_20611 s p (ec53842_1252_1_20456 s p (ec53842_1252_1_20229 s p) (ec53842_1252_1_20417 s p (ec53842_1252_1_20229 s p) (ec53842_1252_1_14743 s) (ec53842_1252_1_20080 s p) (ec53842_1252_1_12047 s (ec53842_1252_1_12185 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_20184 s p) (ec53842_1252_1_20547 s p))) (ec53842_1252_1_20224 s p (ec53842_1252_1_20184 s p) (ec53842_1252_1_12185 s) (ec53842_1252_1_20229 s p) (ec53842_1252_1_20859 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_12047 s (ec53842_1252_1_20088 s p) (ec53842_1252_1_12185 s) (ec53842_1252_1_20184 s p) (ec53842_1252_1_20554 s p)))) (ec53842_1252_1_20135 s p) (ec53842_1252_1_19983 s p))))

private theorem ec53842_1252_1_22338 :
    ∀ (k s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_1252_1_3016 ec53842_1252_1_956 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_6324 ec53842_1252_1_5783) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21310 k s p ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_6324 ec53842_1252_1_5783 (ec53842_1252_1_21306 k s p ec53842_1252_1_2813 ec53842_1252_1_6229 (nat_lit 100) (ec53842_1252_1_21301 k s p ec53842_1252_1_1883 ec53842_1252_1_2813 (ec53842_1252_1_20592 s p) (ec53842_1252_1_21924 k s p))) (ec53842_1252_1_21316 k s p (nat_lit 70) (ec53842_1252_1_21971 k s p))

private theorem ec53842_1252_1_22339 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_6324 ec53842_1252_1_5783) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22338 k s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec53842_1252_1_22341 :
    ∀ (k s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_1252_1_12512 s) (ec53842_1252_1_12490 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_6622 ec53842_1252_1_9409) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21307 k s p (ec53842_1252_1_12512 s) (ec53842_1252_1_12490 s) ec53842_1252_1_6622 ec53842_1252_1_9409 (ec53842_1252_1_21301 k s p ec53842_1252_1_2629 (ec53842_1252_1_12512 s) (ec53842_1252_1_20801 s p) (ec53842_1252_1_21866 k s p)) (ec53842_1252_1_21308 k s p (ec53842_1252_1_12281 s) ec53842_1252_1_2947 ec53842_1252_1_7659 ec53842_1252_1_6322 (ec53842_1252_1_21304 k s p ec53842_1252_1_4571 (ec53842_1252_1_12281 s) (ec53842_1252_1_21260 k s p) (ec53842_1252_1_21570 k s p)) (ec53842_1252_1_21311 k s p ec53842_1252_1_2813 ec53842_1252_1_6197 (nat_lit 1) (ec53842_1252_1_21304 k s p ec53842_1252_1_1883 ec53842_1252_1_2813 (ec53842_1252_1_20592 s p) (ec53842_1252_1_21924 k s p))))

private theorem ec53842_1252_1_22342 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_9509 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_8723 ec53842_1252_1_9509) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_8723 ec53842_1252_1_9509 Bool.false Bool.false (ec53842_1252_1_22320 k s p)

private theorem ec53842_1252_1_22356 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_6622 ec53842_1252_1_9409) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22341 k s p (ec53842_1252_1_12913 s (ec53842_1252_1_16210 s) (ec53842_1252_1_1266 (ec53842_1252_1_13169 s) ec53842_1252_1_6143 (ec53842_1252_1_12322 s) (ec53842_1252_1_12239 s) ec53842_1252_1_1447 ec53842_1252_1_2251 (ec53842_1252_1_13220 s ec53842_1252_1_69 (ec53842_1252_1_12322 s) ec53842_1252_1_2062 (ec53842_1252_1_14358 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13193 s) (ec53842_1252_1_11948 s) ec53842_1252_1_1893 (nat_lit 2) (ec53842_1252_1_13214 s ec53842_1252_1_464 (ec53842_1252_1_11948 s) (ec53842_1252_1_12498 s) (ec53842_1252_1_13222 s))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13193 s) ec53842_1252_1_4244 ec53842_1252_1_3040 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_13193 s) (ec53842_1252_1_12322 s) (ec53842_1252_1_12252 s) ec53842_1252_1_1652 ec53842_1252_1_3087 (ec53842_1252_1_13214 s ec53842_1252_1_69 (ec53842_1252_1_12322 s) ec53842_1252_1_2062 (ec53842_1252_1_14358 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13193 s) (ec53842_1252_1_11948 s) ec53842_1252_1_927 ec53842_1252_1_1983 ec53842_1252_1_1230 (ec53842_1252_1_14365 s) (ec53842_1252_1_13220 s (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14859 s))) (ec53842_1252_1_12224 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13193 s) ec53842_1252_1_927 (ec53842_1252_1_11948 s) ec53842_1252_1_1231 ec53842_1252_1_1983 (ec53842_1252_1_13214 s (nat_lit 1) ec53842_1252_1_927 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec53842_1252_1_14859 s)) (ec53842_1252_1_14365 s) (ec53842_1252_1_14258 s)))))

private theorem ec53842_1252_1_22357 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ (nat_lit 699)) ec53842_1252_1_8970) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p ec53842_1252_1_8970 Bool.false (nat_lit 699) (ec53842_1252_1_22331 k s p)

private theorem ec53842_1252_1_22363 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ (nat_lit 6)) ec53842_1252_1_8765) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p ec53842_1252_1_8765 Bool.true (nat_lit 6) (ec53842_1252_1_22339 k s p)

private theorem ec53842_1252_1_22372 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ (nat_lit 699)) ec53842_1252_1_10310) Bool.false :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p ec53842_1252_1_10310 Bool.false (nat_lit 699) (ec53842_1252_1_22356 k s p)

private theorem ec53842_1252_1_22373 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_10323 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9026 ec53842_1252_1_10323) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_9026 ec53842_1252_1_10323 Bool.false Bool.true (ec53842_1252_1_22357 k s p)

private theorem ec53842_1252_1_22378 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_10162 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_8843 ec53842_1252_1_10162) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_8843 ec53842_1252_1_10162 Bool.true Bool.true (ec53842_1252_1_22363 k s p)

private theorem ec53842_1252_1_22385 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_10978 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_10339 ec53842_1252_1_10978) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_10339 ec53842_1252_1_10978 Bool.false Bool.true (ec53842_1252_1_22372 k s p)

private theorem ec53842_1252_1_22396 :
    ∀ (k s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12209 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11868 s) ec53842_1252_1_965) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_7623 ec53842_1252_1_9003) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21310 k s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12209 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11868 s) ec53842_1252_1_965) ec53842_1252_1_7623 ec53842_1252_1_9003 (ec53842_1252_1_21306 k s p (ec53842_1252_1_12209 s) ec53842_1252_1_7558 (nat_lit 65536) (ec53842_1252_1_21301 k s p ec53842_1252_1_4348 (ec53842_1252_1_12209 s) (ec53842_1252_1_21244 k s p) (ec53842_1252_1_21610 k s p))) (ec53842_1252_1_22105 k s p)

private theorem ec53842_1252_1_22397 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_7623 ec53842_1252_1_9003) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22396 k s p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11868 s)).2.1 (ec53842_1252_1_11738 s ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 50))).1)

private theorem ec53842_1252_1_22443 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ (nat_lit 655180799)) ec53842_1252_1_10294) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p ec53842_1252_1_10294 Bool.true (nat_lit 655180799) (ec53842_1252_1_22397 k s p)

private theorem ec53842_1252_1_22452 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_10507 ec53842_1252_1_10100) (Bool.or Bool.false Bool.false) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p ec53842_1252_1_10507 ec53842_1252_1_10100 Bool.false Bool.false (ec53842_1252_1_21081 c k s p ec53842_1252_1_8674 ec53842_1252_1_8901 Bool.false Bool.false (ec53842_1252_1_21080 c k s p ec53842_1252_1_8582 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21067 c k s p) (ec53842_1252_1_12117 s) (ec53842_1252_1_12175 s) ec53842_1252_1_6125 ec53842_1252_1_5717 (ec53842_1252_1_21089 c k s p (ec53842_1252_1_11878 s) ec53842_1252_1_5908 (nat_lit 30000) (ec53842_1252_1_21069 c k s p ec53842_1252_1_3243 (ec53842_1252_1_11878 s) (ec53842_1252_1_20926 c k s p) (ec53842_1252_1_21478 c k s p))) (ec53842_1252_1_21072 c k s p ec53842_1252_1_2862 (ec53842_1252_1_12175 s) (ec53842_1252_1_20861 c k s p) (ec53842_1252_1_21551 c k s p)) (ec53842_1252_1_12574 s))) (ec53842_1252_1_21080 c k s p ec53842_1252_1_8813 Bool.false (nat_lit 26214399) (ec53842_1252_1_21087 c k s p (ec53842_1252_1_12098 s) (ec53842_1252_1_12194 s) ec53842_1252_1_6233 ec53842_1252_1_6130 (ec53842_1252_1_21069 c k s p ec53842_1252_1_3659 (ec53842_1252_1_12098 s) (ec53842_1252_1_20989 c k s p) (ec53842_1252_1_21070 c k s p)) (ec53842_1252_1_21079 c k s p (ec53842_1252_1_11878 s) ec53842_1252_1_5961 (nat_lit 20000) (ec53842_1252_1_21515 c k s p)) (ec53842_1252_1_12577 s)))) (ec53842_1252_1_21081 c k s p ec53842_1252_1_8445 ec53842_1252_1_7714 Bool.false Bool.false (ec53842_1252_1_21080 c k s p ec53842_1252_1_8350 Bool.false (nat_lit 26214399) (ec53842_1252_1_21087 c k s p (ec53842_1252_1_20019 s p) (ec53842_1252_1_20065 s p) ec53842_1252_1_5876 ec53842_1252_1_5400 (ec53842_1252_1_21069 c k s p ec53842_1252_1_3070 (ec53842_1252_1_20019 s p) (ec53842_1252_1_20878 c k s p) (ec53842_1252_1_21514 c k s p)) (ec53842_1252_1_21072 c k s p ec53842_1252_1_2528 (ec53842_1252_1_20065 s p) (ec53842_1252_1_20719 c k s p) (ec53842_1252_1_21594 c k s p)) (ec53842_1252_1_21320 s p))) (ec53842_1252_1_21080 c k s p ec53842_1252_1_7595 Bool.false (nat_lit 24) (ec53842_1252_1_21078 c k s p (ec53842_1252_1_939 c) (ec53842_1252_1_4661 c) ec53842_1252_1_4717 ec53842_1252_1_4932 (ec53842_1252_1_21089 c k s p (ec53842_1252_1_614 c) ec53842_1252_1_4606 (nat_lit 1048576) (ec53842_1252_1_21069 c k s p ec53842_1252_1_778 (ec53842_1252_1_614 c) (ec53842_1252_1_20428 c s p) (ec53842_1252_1_21710 c k s p))) (ec53842_1252_1_21072 c k s p ec53842_1252_1_1411 (ec53842_1252_1_4661 c) (ec53842_1252_1_20656 c s p) (ec53842_1252_1_21664 c k s p)) (ec53842_1252_1_4750 c (ec53842_1252_1_614 c) (ec53842_1252_1_4679 c ec53842_1252_1_2835 (ec53842_1252_1_988 c) (ec53842_1252_1_8742 c))).1)))

private theorem ec53842_1252_1_22507 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9891 ec53842_1252_1_10949) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_9891 ec53842_1252_1_10949 Bool.false Bool.false (ec53842_1252_1_21312 k s p ec53842_1252_1_9831 Bool.false (nat_lit 699) (ec53842_1252_1_21305 k s p (ec53842_1252_1_12281 s) (ec53842_1252_1_12080 s) ec53842_1252_1_7636 ec53842_1252_1_7745 (ec53842_1252_1_21301 k s p ec53842_1252_1_4571 (ec53842_1252_1_12281 s) (ec53842_1252_1_21260 k s p) (ec53842_1252_1_21570 k s p)) (ec53842_1252_1_21304 k s p ec53842_1252_1_4754 (ec53842_1252_1_12080 s) (ec53842_1252_1_21263 k s p) (ec53842_1252_1_21521 k s p)) (ec53842_1252_1_13163 s))) (ec53842_1252_1_22056 k s p)

private theorem ec53842_1252_1_22519 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_11258 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_11270 ec53842_1252_1_11258) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_11270 ec53842_1252_1_11258 Bool.false Bool.true (ec53842_1252_1_22507 k s p)

private theorem ec53842_1252_1_22596 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add ec53842_1252_1_7613 ec53842_1252_1_9920) (Bool.or Bool.false Bool.false) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21092 c s p B ec53842_1252_1_7613 ec53842_1252_1_9920 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_7502 Bool.false (nat_lit 1) (ec53842_1252_1_21093 c s p B (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) ec53842_1252_1_4562 ec53842_1252_1_4913 (ec53842_1252_1_21076 c s p B ec53842_1252_1_1420 (ec53842_1252_1_12288 s) (ec53842_1252_1_20597 c s p B) (ec53842_1252_1_21601 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_2282 (ec53842_1252_1_11868 s) (ec53842_1252_1_20659 c s p B) (ec53842_1252_1_21560 c s p B)) (ec53842_1252_1_12054 s))) (ec53842_1252_1_22186 c s p B hB)

private theorem ec53842_1252_1_22608 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) ec53842_1252_1_10880 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add ec53842_1252_1_10695 ec53842_1252_1_10880) (Bool.or Bool.false Bool.true) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21092 c s p B ec53842_1252_1_10695 ec53842_1252_1_10880 Bool.false Bool.true (ec53842_1252_1_22596 c s p B hB)

private theorem ec53842_1252_1_22614 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_7876 ec53842_1252_1_8632) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p ec53842_1252_1_7876 ec53842_1252_1_8632 Bool.true Bool.true (ec53842_1252_1_21080 c k s p ec53842_1252_1_7748 Bool.true (nat_lit 24) (ec53842_1252_1_21077 c k s p (ec53842_1252_1_4661 c) (ec53842_1252_1_11895 k) ec53842_1252_1_5019 ec53842_1252_1_5116 (ec53842_1252_1_21069 c k s p ec53842_1252_1_1411 (ec53842_1252_1_4661 c) (ec53842_1252_1_20656 c s p) (ec53842_1252_1_21664 c k s p)) (ec53842_1252_1_21665 c k s p) (ec53842_1252_1_13811 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_22035 c k s p)

private theorem ec53842_1252_1_22625 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) ec53842_1252_1_11181 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_10223 ec53842_1252_1_11181) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p ec53842_1252_1_10223 ec53842_1252_1_11181 Bool.true Bool.false (ec53842_1252_1_22614 ι ec_h0 C c S k genericMarker s p)

private theorem ec53842_1252_1_22709 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_6024 ec53842_1252_1_9311) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_6024 ec53842_1252_1_9311 Bool.true Bool.false (ec53842_1252_1_21312 k s p ec53842_1252_1_5775 Bool.true (nat_lit 5190877089862572007098451160275825458709) (ec53842_1252_1_21310 k s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21302 k s p)) (ec53842_1252_1_21971 k s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_21312 k s p ec53842_1252_1_9244 Bool.false (nat_lit 699) (ec53842_1252_1_21305 k s p (ec53842_1252_1_20283 s p) (ec53842_1252_1_20277 s p) ec53842_1252_1_6385 ec53842_1252_1_7209 (ec53842_1252_1_21301 k s p ec53842_1252_1_2160 (ec53842_1252_1_20283 s p) (ec53842_1252_1_20608 s p) (ec53842_1252_1_21911 k s p)) (ec53842_1252_1_21304 k s p ec53842_1252_1_3647 (ec53842_1252_1_20277 s p) (ec53842_1252_1_20967 k s p) (ec53842_1252_1_21755 k s p)) (ec53842_1252_1_20607 s p)))

private theorem ec53842_1252_1_22850 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add ec53842_1252_1_10255 ec53842_1252_1_10743) (Bool.or Bool.false Bool.false) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21092 c s p B ec53842_1252_1_10255 ec53842_1252_1_10743 Bool.false Bool.false (ec53842_1252_1_21092 c s p B ec53842_1252_1_7515 ec53842_1252_1_8962 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_7416 Bool.false (nat_lit 1) (ec53842_1252_1_21095 c s p B (ec53842_1252_1_19956 s B) (ec53842_1252_1_20054 s B) ec53842_1252_1_5151 ec53842_1252_1_4286 (ec53842_1252_1_21076 c s p B ec53842_1252_1_2489 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20675 c s p B) (ec53842_1252_1_21538 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_837 (ec53842_1252_1_20054 s B) (ec53842_1252_1_19976 s B) (ec53842_1252_1_21643 c s p B)) (ec53842_1252_1_20594 s B hB))) (ec53842_1252_1_21092 c s p B ec53842_1252_1_4152 ec53842_1252_1_7877 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_3848 Bool.false (nat_lit 1) (ec53842_1252_1_21094 c s p B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_3652 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21086 c s p B)) (ec53842_1252_1_21074 c s p B (nat_lit 1) ec53842_1252_1_984 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 104)) (ec53842_1252_1_21698 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_21090 c s p B ec53842_1252_1_7784 Bool.false (nat_lit 1) (ec53842_1252_1_21093 c s p B (ec53842_1252_1_20336 c s p) (ec53842_1252_1_20324 c s p) ec53842_1252_1_4471 ec53842_1252_1_5556 (ec53842_1252_1_21076 c s p B ec53842_1252_1_1242 (ec53842_1252_1_20336 c s p) (ec53842_1252_1_20376 s B) (ec53842_1252_1_21625 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_3086 (ec53842_1252_1_20324 c s p) (ec53842_1252_1_20824 c s p B) (ec53842_1252_1_21434 c s p B)) (ec53842_1252_1_20646 c s p))))) (ec53842_1252_1_21092 c s p B ec53842_1252_1_8461 ec53842_1252_1_9727 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_8358 Bool.false (nat_lit 1) (ec53842_1252_1_21093 c s p B (ec53842_1252_1_20324 c s p) (ec53842_1252_1_20345 c s p) ec53842_1252_1_5579 ec53842_1252_1_5691 (ec53842_1252_1_21076 c s p B ec53842_1252_1_3086 (ec53842_1252_1_20324 c s p) (ec53842_1252_1_20824 c s p B) (ec53842_1252_1_21434 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_3237 (ec53842_1252_1_20345 c s p) (ec53842_1252_1_20916 c s p B) (ec53842_1252_1_21075 c s p B)) (ec53842_1252_1_20346 c s p))) (ec53842_1252_1_21092 c s p B ec53842_1252_1_7881 ec53842_1252_1_7103 Bool.false Bool.false (ec53842_1252_1_21090 c s p B ec53842_1252_1_7731 Bool.false (nat_lit 1) (ec53842_1252_1_21094 c s p B (ec53842_1252_1_12462 s) (ec53842_1252_1_12342 s) ec53842_1252_1_4662 ec53842_1252_1_5448 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_21086 c s p B) (ec53842_1252_1_12288 s) ec53842_1252_1_4662 (ec53842_1252_1_21074 c s p B ec53842_1252_1_1420 (ec53842_1252_1_12288 s) (ec53842_1252_1_20597 c s p B) (ec53842_1252_1_21601 c s p B))) (ec53842_1252_1_21074 c s p B ec53842_1252_1_2871 (ec53842_1252_1_12342 s) (ec53842_1252_1_20786 c s p B) (ec53842_1252_1_21474 c s p B)) (ec53842_1252_1_12340 s))) (ec53842_1252_1_21090 c s p B ec53842_1252_1_6888 Bool.false (nat_lit 1) (ec53842_1252_1_21094 c s p B (ec53842_1252_1_11923 s) (ec53842_1252_1_12272 s) ec53842_1252_1_4742 ec53842_1252_1_3930 (ec53842_1252_1_21076 c s p B ec53842_1252_1_2077 (ec53842_1252_1_11923 s) (ec53842_1252_1_20620 c s p B) (ec53842_1252_1_21583 c s p B)) (ec53842_1252_1_21074 c s p B ec53842_1252_1_267 (ec53842_1252_1_12272 s) ec53842_1252_1_1956 (ec53842_1252_1_21681 c s p B)) (ec53842_1252_1_12053 s)))))

private theorem ec53842_1252_1_22855 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) ec53842_1252_1_11350 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add ec53842_1252_1_11247 ec53842_1252_1_11350) (Bool.or Bool.false Bool.true) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21092 c s p B ec53842_1252_1_11247 ec53842_1252_1_11350 Bool.false Bool.true (ec53842_1252_1_22850 c s p B hB)

private theorem ec53842_1252_1_22881 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_8723 ec53842_1252_1_9509) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22342 k s p (ec53842_1252_1_21312 k s p ec53842_1252_1_9455 Bool.false (nat_lit 699) (ec53842_1252_1_21305 k s p (ec53842_1252_1_19973 s p) (ec53842_1252_1_19923 s p) ec53842_1252_1_7074 ec53842_1252_1_7275 (ec53842_1252_1_21301 k s p ec53842_1252_1_3435 (ec53842_1252_1_19973 s p) (ec53842_1252_1_20902 k s p) (ec53842_1252_1_21778 k s p)) (ec53842_1252_1_21756 k s p) (ec53842_1252_1_20014 s p)))

private theorem ec53842_1252_1_23129 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9792 ec53842_1252_1_10734) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_9792 ec53842_1252_1_10734 Bool.false Bool.false (ec53842_1252_1_21312 k s p ec53842_1252_1_9744 Bool.false (nat_lit 42937928908799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21302 k s p) (ec53842_1252_1_12131 s) (ec53842_1252_1_12209 s) ec53842_1252_1_7548 ec53842_1252_1_7557 (ec53842_1252_1_21306 k s p (ec53842_1252_1_11878 s) ec53842_1252_1_7447 (nat_lit 100) (ec53842_1252_1_21301 k s p ec53842_1252_1_4301 (ec53842_1252_1_11878 s) (ec53842_1252_1_21213 k s p) (ec53842_1252_1_21652 k s p))) (ec53842_1252_1_21304 k s p ec53842_1252_1_4348 (ec53842_1252_1_12209 s) (ec53842_1252_1_21244 k s p) (ec53842_1252_1_21610 k s p)) (ec53842_1252_1_12580 s))) (ec53842_1252_1_22881 k s p)

private theorem ec53842_1252_1_23141 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9026 ec53842_1252_1_10323) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22373 k s p (ec53842_1252_1_22443 k s p)

private theorem ec53842_1252_1_23177 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_10223 ec53842_1252_1_11181) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22625 ι ec_h0 C c S k genericMarker s p (ec53842_1252_1_22452 c k s p)

private theorem ec53842_1252_1_23179 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) ec53842_1252_1_11531 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add ec53842_1252_1_11395 ec53842_1252_1_11531) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p ec53842_1252_1_11395 ec53842_1252_1_11531 Bool.true Bool.true (ec53842_1252_1_23177 ι ec_h0 C c S k genericMarker s p)

private theorem ec53842_1252_1_23186 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_8843 ec53842_1252_1_10162) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22378 k s p (ec53842_1252_1_22709 k s p)

private theorem ec53842_1252_1_23193 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_11201 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_10929 ec53842_1252_1_11201) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_10929 ec53842_1252_1_11201 Bool.true Bool.false (ec53842_1252_1_23186 k s p)

private theorem ec53842_1252_1_23266 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_9389 ec53842_1252_1_11005) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_9389 ec53842_1252_1_11005 Bool.false Bool.true (ec53842_1252_1_21312 k s p ec53842_1252_1_9352 Bool.false (nat_lit 699) (ec53842_1252_1_21305 k s p (ec53842_1252_1_20096 s p) (ec53842_1252_1_20061 s p) ec53842_1252_1_6430 ec53842_1252_1_7392 (ec53842_1252_1_21301 k s p ec53842_1252_1_2538 (ec53842_1252_1_20096 s p) (ec53842_1252_1_20716 s p) (ec53842_1252_1_21889 k s p)) (ec53842_1252_1_21304 k s p ec53842_1252_1_4104 (ec53842_1252_1_20061 s p) (ec53842_1252_1_21143 k s p) (ec53842_1252_1_21696 k s p)) (ec53842_1252_1_21318 s p))) (ec53842_1252_1_23141 k s p)

private theorem ec53842_1252_1_23378 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_11270 ec53842_1252_1_11258) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_22519 k s p (ec53842_1252_1_23266 k s p)

private theorem ec53842_1252_1_23397 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_10929 ec53842_1252_1_11201) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23193 k s p (ec53842_1252_1_23129 k s p)

private theorem ec53842_1252_1_23398 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_11529 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_11464 ec53842_1252_1_11529) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_11464 ec53842_1252_1_11529 Bool.true Bool.true (ec53842_1252_1_23397 k s p)

private theorem ec53842_1252_1_23517 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_11464 ec53842_1252_1_11529) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_23398 k s p (ec53842_1252_1_23378 k s p)

private theorem ec53842_1252_1_23518 :
    ∀ (k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) ec53842_1252_1_11646 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add ec53842_1252_1_11634 ec53842_1252_1_11646) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p ec53842_1252_1_11634 ec53842_1252_1_11646 Bool.true Bool.true (ec53842_1252_1_23517 k s p)

private theorem ec53842_1252_1_23638 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20570 s p

private theorem ec53842_1252_1_23641 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20427 s p

private theorem ec53842_1252_1_23646 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20566 s p

private theorem ec53842_1252_1_23652 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), @Eq Real (ec53842_1252_1_20129 s p) y → @Eq Real y (ec53842_1252_1_20129 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20167 s p

private theorem ec53842_1252_1_23653 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20431 s p

private theorem ec53842_1252_1_23655 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_519 (ec53842_1252_1_20381 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20780 s p

private theorem ec53842_1252_1_23656 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20565 s p

private theorem ec53842_1252_1_23661 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20567 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20574 s p

private theorem ec53842_1252_1_23664 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_519 (ec53842_1252_1_20377 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20972 s p

private theorem ec53842_1252_1_23666 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_20129 s p) → @LE.le Real Real.instLE (ec53842_1252_1_20129 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_20129 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20129 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20204 s p

private theorem ec53842_1252_1_23671 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_62 (ec53842_1252_1_20097 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21002 s p

private theorem ec53842_1252_1_23672 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) ec53842_1252_1_744 (ec53842_1252_1_20396 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20420 s p

private theorem ec53842_1252_1_23675 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20410 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20448 s p

private theorem ec53842_1252_1_23678 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20410 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20435 s p

private theorem ec53842_1252_1_23682 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20567 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20575 s p

private theorem ec53842_1252_1_23683 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_20560 s p) ec53842_1252_1_62 (ec53842_1252_1_20321 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21265 s p

private theorem ec53842_1252_1_23684 :
    ∀ (s : Nat) (p : Nat.Primes) (y z : Real), @Eq Real (ec53842_1252_1_20129 s p) y → @Eq Real y z → @Eq Real (ec53842_1252_1_20129 s p) z :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_20172 s p

private theorem ec53842_1252_1_23686 :
    ∀ (k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5281 d) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21304 k s p

private theorem ec53842_1252_1_23687 :
    ∀ (k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20763508359450288047528906652204634295600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20763508359450288047528906652204634295600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20763508359450288047528906652204634295600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5281 d) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21301 k s p

private theorem ec53842_1252_1_23688 :
    ∀ (k s : Nat) (p : Nat.Primes) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21312 k s p

private theorem ec53842_1252_1_23689 :
    ∀ (k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21310 k s p

private theorem ec53842_1252_1_23690 :
    ∀ (k s : Nat) (p : Nat.Primes) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21302 k s p) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21309 k s p

private theorem ec53842_1252_1_23695 :
    ∀ (k s : Nat) (p : Nat.Primes) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21302 k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21306 k s p

private theorem ec53842_1252_1_23696 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20595 s B hB

private theorem ec53842_1252_1_23697 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3530 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21074 c s p B

private theorem ec53842_1252_1_23698 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_778 (ec53842_1252_1_20428 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21725 c k s p

private theorem ec53842_1252_1_23699 :
    ∀ (c k s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 ec53842_1252_1_126) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21750 c k s p

private theorem ec53842_1252_1_23700 :
    ∀ (c k s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) ec53842_1252_1_1411 (ec53842_1252_1_20656 c s p) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21688 c k s p

private theorem ec53842_1252_1_23701 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21097 c s p B

private theorem ec53842_1252_1_23702 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21090 c s p B

private theorem ec53842_1252_1_23703 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) Bool.true :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21077 c k s p

private theorem ec53842_1252_1_23704 :
    ∀ (c k s : Nat) (p : Nat.Primes) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21080 c k s p

private theorem ec53842_1252_1_23705 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3530 d) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21076 c s p B

private theorem ec53842_1252_1_23706 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21092 c s p B

private theorem ec53842_1252_1_23707 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) Bool.false :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21087 c k s p

private theorem ec53842_1252_1_23708 :
    ∀ (c k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3805 d) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21072 c k s p

private theorem ec53842_1252_1_23709 :
    ∀ (c s : Nat) (p : Nat.Primes) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21086 c s p B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21086 c s p B) (Nat.add k l) Bool.true :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21098 c s p B

private theorem ec53842_1252_1_23710 :
    ∀ (c k s : Nat) (p : Nat.Primes) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21067 c k s p) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21081 c k s p

private theorem ec53842_1252_1_23711 :
    ∀ (c k s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1267650598173055508220557280457523300) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1267650598173055508220557280457523300) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1267650598173055508220557280457523300) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_3805 d) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21069 c k s p

private theorem ec53842_1252_1_23712 :
    ∀ (c k s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) ec53842_1252_1_2813 ec53842_1252_1_4319 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_4319) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21099 c k s p

private theorem ec53842_1252_1_23713 :
    ∀ (c k s : Nat) (p : Nat.Primes) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21067 c k s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (c k s : Nat) (p : Nat.Primes) ↦ ec53842_1252_1_21084 c k s p

private theorem ec53842_1252_1_23714 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B)) (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_3530 ec53842_1252_1_2077) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) ↦ ec53842_1252_1_21602 c s p B

private theorem ec53842_1252_1_23715 :
    ∀ (c s : Nat) (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_20296 c s p)) :=
  fun (c s : Nat) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B))) ↦ ec53842_1252_1_20068 s B (ec53842_1252_1_20296 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe (ec53842_1252_1_20263 c s p) (ec53842_1252_1_19922 s B) h).1 (ec53842_1252_1_23696 s B hB)

private theorem ec53842_1252_1_23716 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 20763508359450288047528906652204634295600) ec53842_1252_1_5281 (ec53842_1252_1_21295 k s p) (Nat.add ec53842_1252_1_11634 ec53842_1252_1_11646) (ec53842_1252_1_23518 k s p (ec53842_1252_1_23496_s841 ι ec_h0 C c S k genericMarker d s hs p (ec53842_1252_1_23690 k s p ec53842_1252_1_11328 ec53842_1252_1_11170 Bool.true Bool.true (ec53842_1252_1_22385 k s p (ec53842_1252_1_23690 k s p ec53842_1252_1_10028 ec53842_1252_1_9365 Bool.true Bool.true (ec53842_1252_1_23688 k s p ec53842_1252_1_9988 Bool.true (nat_lit 255999) (ec53842_1252_1_23689 k s p (ec53842_1252_1_12377 s) (ec53842_1252_1_12109 s) ec53842_1252_1_7910 ec53842_1252_1_7970 (ec53842_1252_1_23695 k s p (ec53842_1252_1_12219 s) ec53842_1252_1_7843 (nat_lit 10) (ec53842_1252_1_23687 k s p ec53842_1252_1_4947 (ec53842_1252_1_12219 s) (ec53842_1252_1_21267 k s p) (ec53842_1252_1_21463 k s p))) (ec53842_1252_1_21311 k s p (ec53842_1252_1_11838 s) ec53842_1252_1_7914 (nat_lit 7)
    (ec53842_1252_1_23686 k s p ec53842_1252_1_5069 (ec53842_1252_1_11838 s) (ec53842_1252_1_21273 k s p) (ec53842_1252_1_21303 k s p))) (ec53842_1252_1_17892_s841 ι ec_h0 C c S k genericMarker d s hs))) (ec53842_1252_1_23688 k s p ec53842_1252_1_9328 Bool.true (nat_lit 699) (ec53842_1252_1_23689 k s p (ec53842_1252_1_23667 s p) (ec53842_1252_1_23660 s p) ec53842_1252_1_7407 ec53842_1252_1_6306 (ec53842_1252_1_23695 k s p (ec53842_1252_1_23679 s p) ec53842_1252_1_7305 (nat_lit 4) (ec53842_1252_1_23687 k s p ec53842_1252_1_3946 (ec53842_1252_1_23679 s p) (ec53842_1252_1_21101 k s p) (ec53842_1252_1_21727 k s p))) (ec53842_1252_1_23686 k s p ec53842_1252_1_2160 (ec53842_1252_1_23660 s p) (ec53842_1252_1_20608 s p) (ec53842_1252_1_21911 k s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_23660 s p) (ec53842_1252_1_23667 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_23660 s p) (ec53842_1252_1_23667 s p)) (ec53842_1252_1_23658 s p) (ec53842_1252_1_23663 s p) (ec53842_1252_1_616 (ec53842_1252_1_23660 s p) (ec53842_1252_1_23679 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23654 s p) (ec53842_1252_1_23660 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23640 s p) (ec53842_1252_1_23654 s p) (ec53842_1252_1_1010
    (ec53842_1252_1_20560 s p) ec53842_1252_1_6453 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23640 s p) (nat_lit 0) ec53842_1252_1_1097 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_23668 s p)) (ec53842_1252_1_23646 s p (nat_lit 1) (ec53842_1252_1_23640 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_23683 s p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23682 s p ec53842_1252_1_1970 ec53842_1252_1_5513 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_23668 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12324 s) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_23661 s p) (ec53842_1252_1_23638 s p ec53842_1252_1_62 (ec53842_1252_1_12324 s) (ec53842_1252_1_23651 s p) (ec53842_1252_1_23664 s p)) (ec53842_1252_1_15141 s)) (ec53842_1252_1_23682 s p ec53842_1252_1_2229 ec53842_1252_1_4249 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_23668 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23677 s p) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_23661 s p) (ec53842_1252_1_23638 s p ec53842_1252_1_519 (ec53842_1252_1_23677 s p) (ec53842_1252_1_23643 s p) (ec53842_1252_1_23656 s p)) (ec53842_1252_1_20160 s p (ec53842_1252_1_23677 s p) (ec53842_1252_1_1010 (ec53842_1252_1_20396 s p) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec53842_1252_1_23659 s p) (nat_lit 0) ec53842_1252_1_1565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_23673 s p)) (ec53842_1252_1_23641 s p ec53842_1252_1_62 (ec53842_1252_1_23659 s p) (ec53842_1252_1_23650 s p) (ec53842_1252_1_23655 s p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23675 s p ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_23673 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13028 s) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_23678 s p) (ec53842_1252_1_23653 s p ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_23670 s p) (ec53842_1252_1_23672 s p)) (ec53842_1252_1_1282 (ec53842_1252_1_14032 s) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_13028 s) (nat_lit 0) ec53842_1252_1_1832 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_14066 s)) (ec53842_1252_1_14065 s ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_13403 s) (ec53842_1252_1_14042 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14086 s ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.false Bool.false (ec53842_1252_1_14133 s (ec53842_1252_1_12166 s) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_14081 s) (ec53842_1252_1_14071 s (nat_lit 1) (ec53842_1252_1_12166 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15434 s))
    (ec53842_1252_1_14387 s)) (ec53842_1252_1_14086 s ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.false Bool.false (ec53842_1252_1_14133 s (ec53842_1252_1_12512 s) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_14081 s) (ec53842_1252_1_14071 s ec53842_1252_1_62 (ec53842_1252_1_12512 s) (ec53842_1252_1_12550 s) (ec53842_1252_1_15236 s)) (ec53842_1252_1_12797 s (ec53842_1252_1_12359 s (ec53842_1252_1_12334 s (ec53842_1252_1_16210 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14066 s) (ec53842_1252_1_13191 s) (ec53842_1252_1_13028 s) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14066 s) (ec53842_1252_1_12166 s) (ec53842_1252_1_12512 s) ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_14065 s (nat_lit 1) (ec53842_1252_1_12166 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15434 s)) (ec53842_1252_1_14065 s ec53842_1252_1_62 (ec53842_1252_1_12512 s) (ec53842_1252_1_12550 s) (ec53842_1252_1_15236 s))) (ec53842_1252_1_14071 s ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_13403 s) (ec53842_1252_1_14042 s)) (ec53842_1252_1_13354 s (ec53842_1252_1_16224 s))))))) (ec53842_1252_1_23675 s p ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_23673 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec53842_1252_1_23648 s p) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_23678 s p) (ec53842_1252_1_23653 s p (nat_lit 1) (ec53842_1252_1_23648 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_23671 s p)) (ec53842_1252_1_20292 s p (ec53842_1252_1_21358_s841 ι ec_h0 C c S k genericMarker d s hs p) (ec53842_1252_1_20406 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_23673 s p) (ec53842_1252_1_20077 s p) (ec53842_1252_1_23659 s p) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_23673 s p) (ec53842_1252_1_13028 s) (ec53842_1252_1_23648 s p) ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_23641 s p ec53842_1252_1_519 (ec53842_1252_1_13028 s) (ec53842_1252_1_23670 s p) (ec53842_1252_1_23672 s p)) (ec53842_1252_1_23641 s p (nat_lit 1) (ec53842_1252_1_23648 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_23671 s p))) (ec53842_1252_1_23653 s p ec53842_1252_1_62 (ec53842_1252_1_23659 s p) (ec53842_1252_1_23650 s p) (ec53842_1252_1_23655 s p)) (ec53842_1252_1_20193 s p (ec53842_1252_1_20015 s p (ec53842_1252_1_16224 s) (ec53842_1252_1_20370 s p))))))) (ec53842_1252_1_20242 s p (ec53842_1252_1_23659 s p) (ec53842_1252_1_20201 s p (ec53842_1252_1_23657 s p) (ec53842_1252_1_23684 s p (ec53842_1252_1_23647 s p) (ec53842_1252_1_23657 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_23647 s p)
    (ec53842_1252_1_23639 s p) (ec53842_1252_1_23652 s p (ec53842_1252_1_23647 s p) (ec53842_1252_1_23684 s p (ec53842_1252_1_23645 s p) (ec53842_1252_1_23647 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_23645 s p) (ec53842_1252_1_23639 s p) (ec53842_1252_1_23652 s p (ec53842_1252_1_23645 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_23676 s p) (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_23639 s p) (ec53842_1252_1_23645 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_23639 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_23645 s p)) (ec53842_1252_1_11915 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_11827 s) (ec53842_1252_1_23676 s p) (ec53842_1252_1_23644 s p) (ec53842_1252_1_23645 s p) (ec53842_1252_1_23647 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12007 s (ec53842_1252_1_23676 s p)) (ec53842_1252_1_23645 s p) (ec53842_1252_1_23649 s p) (ec53842_1252_1_11974 s (ec53842_1252_1_23676 s p) (ec53842_1252_1_12185 s) (ec53842_1252_1_20088 s p) (ec53842_1252_1_23649 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20080 s p) (ec53842_1252_1_20547 s p)) (ec53842_1252_1_20859 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_23647 s p)) (ec53842_1252_1_19983 s p))))) (ec53842_1252_1_20202 s p (ec53842_1252_1_23647 s p) (ec53842_1252_1_23657 s p)
    (ec53842_1252_1_20032 s p (ec53842_1252_1_23647 s p) (ec53842_1252_1_23680 s p) (ec53842_1252_1_20750 s p) (ec53842_1252_1_11974 s (ec53842_1252_1_23644 s p) (ec53842_1252_1_12185 s) (ec53842_1252_1_23642 s p) (ec53842_1252_1_23680 s p) (ec53842_1252_1_12030 s) (ec53842_1252_1_20631 s p) (ec53842_1252_1_12218 s (ec53842_1252_1_23642 s p) (ec53842_1252_1_23642 s p) (ec53842_1252_1_20045 s p)))) (ec53842_1252_1_20029 s p) (ec53842_1252_1_19872 s p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_23668 s p) (ec53842_1252_1_12358 s (ec53842_1252_1_23677 s p)) (ec53842_1252_1_23640 s p) ec53842_1252_1_3221 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_23668 s p) (ec53842_1252_1_12324 s) (ec53842_1252_1_23677 s p) ec53842_1252_1_1565 ec53842_1252_1_1832 (ec53842_1252_1_23646 s p ec53842_1252_1_62 (ec53842_1252_1_12324 s) (ec53842_1252_1_23651 s p) (ec53842_1252_1_23664 s p)) (ec53842_1252_1_23646 s p ec53842_1252_1_519 (ec53842_1252_1_23677 s p) (ec53842_1252_1_23643 s p) (ec53842_1252_1_23656 s p))) (ec53842_1252_1_23638 s p (nat_lit 1) (ec53842_1252_1_23640 s p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_23683 s p)) ((ec53842_1252_1_23666 s p).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_1252_1_23666 s p).1 (ec53842_1252_1_13907 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_23676 s p) (ec53842_1252_1_12025 s)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec53842_1252_1_23644 s p) (ec53842_1252_1_23676 s p) (ec53842_1252_1_21353 s p) (ec53842_1252_1_20452 s p)) (ec53842_1252_1_13907 s)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_23654 s p) (ec53842_1252_1_23640 s p) (ec53842_1252_1_20276 s p (ec53842_1252_1_20214 s p) (ec53842_1252_1_21372 s p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_23660 s p) (ec53842_1252_1_23654 s p) (ec53842_1252_1_20607 s p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1267650598173055508220557280457523300) ec53842_1252_1_3805 (ec53842_1252_1_21043 c k s p) (Nat.add ec53842_1252_1_11395 ec53842_1252_1_11531) (ec53842_1252_1_23663 s p) (ec53842_1252_1_23658 s p) (Nat.add ec53842_1252_1_5820 ec53842_1252_1_4481) (ec53842_1252_1_3962 ec53842_1252_1_1103) (ec53842_1252_1_23713 c k s p (ec53842_1252_1_23665 s p) ec53842_1252_1_2992 ec53842_1252_1_5820 ec53842_1252_1_4481 (ec53842_1252_1_23708 c k s p ec53842_1252_1_3070 (ec53842_1252_1_23665 s p) (ec53842_1252_1_20878 c k s p) (ec53842_1252_1_21514 c k s p)) (ec53842_1252_1_23712 c k s p (nat_lit 2) (ec53842_1252_1_23699 c k s p))) (ec53842_1252_1_23711 c k s p ec53842_1252_1_1103 (ec53842_1252_1_23658 s p) (ec53842_1252_1_23692 c s p) (ec53842_1252_1_23700 c k s p)) (nat_lit 26214399) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23179 ι ec_h0 C c S k genericMarker s p (ec53842_1252_1_22914_s841 ι ec_h0 C c S k genericMarker d s hs p hp (ec53842_1252_1_23710 c k s p ec53842_1252_1_10820 ec53842_1252_1_10309 Bool.false Bool.true
    (ec53842_1252_1_23710 c k s p ec53842_1252_1_9804 ec53842_1252_1_8845 Bool.false Bool.false (ec53842_1252_1_23704 c k s p ec53842_1252_1_9753 Bool.false (nat_lit 26214399) (ec53842_1252_1_23707 c k s p (ec53842_1252_1_23662 s p) (ec53842_1252_1_20048 s p) ec53842_1252_1_5383 ec53842_1252_1_8807 (ec53842_1252_1_23711 c k s p ec53842_1252_1_2528 (ec53842_1252_1_23662 s p) (ec53842_1252_1_20719 c k s p) (ec53842_1252_1_21594 c k s p)) (ec53842_1252_1_23713 c k s p (ec53842_1252_1_19943 p) (ec53842_1252_1_12098 s) ec53842_1252_1_6131 ec53842_1252_1_6237 (ec53842_1252_1_23708 c k s p ec53842_1252_1_3534 (ec53842_1252_1_19943 p) (ec53842_1252_1_20956 c k s p) (ec53842_1252_1_21433 c k s p)) (ec53842_1252_1_23708 c k s p ec53842_1252_1_3659 (ec53842_1252_1_12098 s) (ec53842_1252_1_20989 c k s p) (ec53842_1252_1_21070 c k s p))) (ec53842_1252_1_20664_s841 ι ec_h0 C c S k genericMarker d s hs p))) (ec53842_1252_1_23704 c k s p ec53842_1252_1_8759 Bool.false (nat_lit 26214399) (ec53842_1252_1_23707 c k s p (ec53842_1252_1_23685 c s p) (ec53842_1252_1_853 c (ec53842_1252_1_23658 s p)) ec53842_1252_1_4407 ec53842_1252_1_7422 (ec53842_1252_1_23711 c k s p ec53842_1252_1_462 (ec53842_1252_1_23685 c s p) ec53842_1252_1_4443 (ec53842_1252_1_23698 c k s p)) (ec53842_1252_1_23713 c k s p (ec53842_1252_1_614 c) (ec53842_1252_1_23658 s p) ec53842_1252_1_4588 ec53842_1252_1_4853 (ec53842_1252_1_23708 c k s p ec53842_1252_1_778 (ec53842_1252_1_614 c) (ec53842_1252_1_20428 c s p) (ec53842_1252_1_21710 c k s p))
    (ec53842_1252_1_23708 c k s p ec53842_1252_1_1103 (ec53842_1252_1_23658 s p) (ec53842_1252_1_23692 c s p) (ec53842_1252_1_23700 c k s p))) ((ec53842_1252_1_598 c (ec53842_1252_1_23660 s p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23693 c s p) (ec53842_1252_1_23691 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23694 c s p) (ec53842_1252_1_23693 c s p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23681 s B) (ec53842_1252_1_23694 c s p) (ec53842_1252_1_1310 (ec53842_1252_1_23681 s B) ec53842_1252_1_1795 (ec53842_1252_1_910 (ec53842_1252_1_19953 s B) ((ec53842_1252_1_19963 s B).2 (ec53842_1252_1_23696 s B hB)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_23715 c s p B hB h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_23694 c s p) (ec53842_1252_1_23693 c s p) (ec53842_1252_1_20646 c s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec53842_1252_1_23693 c s p) (ec53842_1252_1_23691 c s p) (ec53842_1252_1_20346 c s p))))))) (ec53842_1252_1_23710 c k s p ec53842_1252_1_7619 ec53842_1252_1_9070 Bool.true Bool.true (ec53842_1252_1_23704 c k s p ec53842_1252_1_7479 Bool.true (nat_lit 17179869156147199) (ec53842_1252_1_23703 c k s p ec53842_1252_1_945
    (ec53842_1252_1_12169 k) ec53842_1252_1_4318 ec53842_1252_1_5271 (ec53842_1252_1_21089 c k s p ec53842_1252_1_576 ec53842_1252_1_4129 (nat_lit 18446744073709551616) (ec53842_1252_1_23711 c k s p (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1267650598173055508220557280457523300)) (ec53842_1252_1_21751 c k s p))) (ec53842_1252_1_23708 c k s p ec53842_1252_1_2320 (ec53842_1252_1_12169 k) (ec53842_1252_1_20690 c k s p) (ec53842_1252_1_21619 c k s p)) (ec53842_1252_1_19958 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_23704 c k s p ec53842_1252_1_9014 Bool.true (nat_lit 26214399) (ec53842_1252_1_23703 c k s p (ec53842_1252_1_12175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_23685 c s p) ec53842_1252_1_2947) ec53842_1252_1_5703 ec53842_1252_1_7086 (ec53842_1252_1_23711 c k s p ec53842_1252_1_2862 (ec53842_1252_1_12175 s) (ec53842_1252_1_20861 c k s p) (ec53842_1252_1_21551 c k s p)) (ec53842_1252_1_23713 c k s p (ec53842_1252_1_23685 c s p) ec53842_1252_1_2947 ec53842_1252_1_4440 ec53842_1252_1_4393 (ec53842_1252_1_23708 c k s p ec53842_1252_1_462 (ec53842_1252_1_23685 c s p) ec53842_1252_1_4443 (ec53842_1252_1_23698 c k s p)) (ec53842_1252_1_23712 c k s p (nat_lit 1) (ec53842_1252_1_23699 c k s p))) (ec53842_1252_1_601 (ec53842_1252_1_11923 s) (ec53842_1252_1_23691 c s p) (ec53842_1252_1_17739_s841 ι ec_h0 C c S k genericMarker d s hs) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841
    (nat_lit 104) ec53842_1252_1_3530 (ec53842_1252_1_21048 c s p B) (Nat.add ec53842_1252_1_11247 ec53842_1252_1_11350) (ec53842_1252_1_11923 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_23691 c s p)) ec53842_1252_1_4847 (Nat.mul (nat_lit 2) ec53842_1252_1_5635) (ec53842_1252_1_23714 c s p B) (ec53842_1252_1_23701 c s p B (ec53842_1252_1_23691 c s p) ec53842_1252_1_5635 (nat_lit 2) (ec53842_1252_1_23705 c s p B ec53842_1252_1_3237 (ec53842_1252_1_23691 c s p) (ec53842_1252_1_20916 c s p B) (ec53842_1252_1_21075 c s p B))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_22855 c s p B hB (ec53842_1252_1_22608 c s p B hB (ec53842_1252_1_23706 c s p B ec53842_1252_1_9333 ec53842_1252_1_9611 Bool.false Bool.true (ec53842_1252_1_23702 c s p B ec53842_1252_1_9285 Bool.false (nat_lit 1) (ec53842_1252_1_21094 c s p B (ec53842_1252_1_20008 s B) (ec53842_1252_1_23674 s B) ec53842_1252_1_8046 ec53842_1252_1_5083 (ec53842_1252_1_21091 c s p B (ec53842_1252_1_23669 s B) (ec53842_1252_1_12342 s) ec53842_1252_1_5296 ec53842_1252_1_5417 (ec53842_1252_1_23705 c s p B ec53842_1252_1_2661 (ec53842_1252_1_23669 s B) (ec53842_1252_1_20734 c s p B) (ec53842_1252_1_21508 c s p B)) (ec53842_1252_1_23705 c s p B ec53842_1252_1_2871 (ec53842_1252_1_12342 s) (ec53842_1252_1_20786 c s p B) (ec53842_1252_1_21474 c s p B))) (ec53842_1252_1_23697 c s p B ec53842_1252_1_2489 (ec53842_1252_1_23674 s B) (ec53842_1252_1_20675 c s p B) (ec53842_1252_1_21538 c s p B))
    (ec53842_1252_1_20522 s B hB))) (ec53842_1252_1_23706 c s p B ec53842_1252_1_7122 ec53842_1252_1_7660 Bool.true Bool.true (ec53842_1252_1_23702 c s p B ec53842_1252_1_6897 Bool.true (nat_lit 1) (ec53842_1252_1_23709 c s p B (ec53842_1252_1_23681 s B) (ec53842_1252_1_23694 c s p) ec53842_1252_1_4314 ec53842_1252_1_4431 (ec53842_1252_1_23705 c s p B ec53842_1252_1_837 (ec53842_1252_1_23681 s B) (ec53842_1252_1_19976 s B) (ec53842_1252_1_21643 c s p B)) (ec53842_1252_1_23697 c s p B ec53842_1252_1_1242 (ec53842_1252_1_23694 c s p) (ec53842_1252_1_20376 s B) (ec53842_1252_1_21625 c s p B)) (ec53842_1252_1_23715 c s p B hB h))) (ec53842_1252_1_23709 c s p B (ec53842_1252_1_12113 s) (ec53842_1252_1_11923 s) ec53842_1252_1_5075 ec53842_1252_1_4847 (ec53842_1252_1_23701 c s p B (ec53842_1252_1_11868 s) ec53842_1252_1_4921 (nat_lit 2) (ec53842_1252_1_23705 c s p B ec53842_1252_1_2282 (ec53842_1252_1_11868 s) (ec53842_1252_1_20659 c s p B) (ec53842_1252_1_21560 c s p B))) (ec53842_1252_1_23714 c s p B) (ec53842_1252_1_18576_s841 ι ec_h0 C c S k genericMarker d s hs))))))))))))))))))))) (ec53842_1252_1_23374_s841 ι ec_h0 C c S k genericMarker d s hs p)))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_23717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Classical.byContradiction (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B)) (ec53842_1252_1_23716 ι ec_h0 C c S k genericMarker d s hs p hp B hB)

private theorem ec53842_1252_1_23718_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20142 c s p (ec53842_1252_1_19724 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Eq.mpr (ec53842_1252_1_20142 c s p (ec53842_1252_1_19724 s B)) (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B)) (@id (@Eq Prop (ec53842_1252_1_20142 c s p (ec53842_1252_1_19724 s B)) (ec53842_1252_1_20290 c s p (ec53842_1252_1_19922 s B))) (@ec53842_1252_1_135 (ec53842_1252_1_20142 c s p) (ec53842_1252_1_20290 c s p) (ec53842_1252_1_19724 s B) (ec53842_1252_1_19922 s B) (@ec53842_1252_1_324 (ec53842_1252_1_20106 c s p) (ec53842_1252_1_20263 c s p) ec53842_1252_1_46 (@ec53842_1252_1_6 (ec53842_1252_1_20063 s p) (ec53842_1252_1_20219 s p) (@ec53842_1252_1_341 (ec53842_1252_1_20023 s p) (ec53842_1252_1_20216 s p) ec53842_1252_1_1814 (@ec53842_1252_1_4 (ec53842_1252_1_19932 s p) (ec53842_1252_1_20126 s p) (OAI.NumberTheory.Transcendence.LoopD.Engine.large s) (ec53842_1252_1_11817 s) (@ec53842_1252_1_341 (ec53842_1252_1_19886 s p) (ec53842_1252_1_20111 s p) ec53842_1252_1_689 (@ec53842_1252_1_4 (ec53842_1252_1_19770 s p) (ec53842_1252_1_20041 s p) (OAI.NumberTheory.Transcendence.LoopD.Engine.large s) (ec53842_1252_1_11817 s) (@ec53842_1252_1_341 (ec53842_1252_1_19738 s p) (ec53842_1252_1_19996 s p) ec53842_1252_1_689 (ec53842_1252_1_20562 s p)) (OAI.NumberTheory.Transcendence.LoopD.Engine.large_def s))) (OAI.NumberTheory.Transcendence.LoopD.Engine.large_def s))) c)) (ec53842_1252_1_20748 s B))) (ec53842_1252_1_23717 ι ec_h0 C c S k genericMarker d s hs p hp B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23718_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23718_s841_oai
