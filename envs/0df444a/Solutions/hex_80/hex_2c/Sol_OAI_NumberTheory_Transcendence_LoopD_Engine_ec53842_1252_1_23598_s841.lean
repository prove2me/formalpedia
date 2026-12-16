-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23598_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:52:08.132621+00:00
-- url     : https://prove2.me/submissions/4fa87649-7e42-43d1-b1e1-77a3588c89ab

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
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_91.hex_85.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22261_s841
import Theorems.hex_f7.hex_e6.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23142_s841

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

namespace Scale

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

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

private theorem ec53842_1252_1_568 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_1252_1_513

private theorem ec53842_1252_1_587 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec53842_1252_1_520 (nat_lit 64)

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

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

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

private theorem ec53842_1252_1_2904 :
    @Eq Real ec53842_1252_1_2813 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_1252_1_2813

private theorem ec53842_1252_1_2906 :
    ∀ (y a b c : Real), @Eq Real ec53842_1252_1_2813 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_1252_1_2813

private theorem ec53842_1252_1_2907 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_1252_1_2813

private theorem ec53842_1252_1_2921 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_1252_1_2813

private theorem ec53842_1252_1_2930 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_2973 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 slots) k Bool.true → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 k) Bool.true → False :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_2987 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false ec53842_1252_1_2813

private theorem ec53842_1252_1_3019 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2771 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3060 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316907814353778891874657632272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316907814353778891874657632272) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 s ec53842_1252_1_2771 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771

private theorem ec53842_1252_1_3593 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_1252_1_2813 ec53842_1252_1_576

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

private theorem ec53842_1252_1_3973 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_1252_1_3781

private theorem ec53842_1252_1_3976 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 n x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_1252_1_3781

private theorem ec53842_1252_1_3977 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2752 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_1252_1_3985 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 → @LT.lt Real Real.instLT ec53842_1252_1_3781 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781

private theorem ec53842_1252_1_3987 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_1252_1_3781 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_1252_1_3781) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_1252_1_3781) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_1252_1_3781 (nat_lit 1048576)

private theorem ec53842_1252_1_3995 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 3) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3976 (nat_lit 3)

private theorem ec53842_1252_1_3999 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 2)

private theorem ec53842_1252_1_4003 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_1252_1_3973 (nat_lit 2)

private theorem ec53842_1252_1_4066 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 1)

private theorem ec53842_1252_1_4069 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 1)

private theorem ec53842_1252_1_4084 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  ec53842_1252_1_3972 (nat_lit 0)

private theorem ec53842_1252_1_4098 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3976 (nat_lit 2)

private theorem ec53842_1252_1_4130 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 2)

private theorem ec53842_1252_1_4133 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_1252_1_3781 x :=
  ec53842_1252_1_3967 (nat_lit 0)

private theorem ec53842_1252_1_4650 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_1252_1_914 ec53842_1252_1_3781 → @LT.lt Real Real.instLT ec53842_1252_1_3781 c → @LT.lt Real Real.instLT ec53842_1252_1_914 c :=
  ec53842_1252_1_1290 ec53842_1252_1_3781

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

private theorem ec53842_1252_1_5024 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 ec53842_1252_1_431 ec53842_1252_1_4346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346

private theorem ec53842_1252_1_5026 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_431 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346

private theorem ec53842_1252_1_5030 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_382 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484

private theorem ec53842_1252_1_5036 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_502 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340

private theorem ec53842_1252_1_5037 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_431 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346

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

private theorem ec53842_1252_1_5099 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5033 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5033 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5033 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5033

private theorem ec53842_1252_1_5146 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5033 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5033 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5033

private theorem ec53842_1252_1_5155 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5033 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5033 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5033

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

private theorem ec53842_1252_1_7629 :
    ∀ (i : Nat), ec53842_1252_1_4515 i → ec53842_1252_1_4515 i :=
  @ec53842_1252_1_429 ec53842_1252_1_4515 ec53842_1252_1_5038

private theorem ec53842_1252_1_7656 :
    ∀ (i : Nat), ec53842_1252_1_4509 i → ec53842_1252_1_4509 i :=
  @ec53842_1252_1_429 ec53842_1252_1_4509 ec53842_1252_1_5028

private theorem ec53842_1252_1_7811 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 :=
  ec53842_1252_1_976 ec53842_1252_1_2752 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_1252_1_6167

private theorem ec53842_1252_1_8685 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2622) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4883 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8699 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_1686 :=
  ec53842_1252_1_850 ec53842_1252_1_4322 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8717 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 ec53842_1252_1_4322) ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 ec53842_1252_1_62) :=
  ec53842_1252_1_4869 ec53842_1252_1_62 ec53842_1252_1_2622 ec53842_1252_1_1686 ec53842_1252_1_4879

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_8876 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 ec53842_1252_1_111 ec53842_1252_1_1775 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 ec53842_1252_1_111 ec53842_1252_1_2813 ec53842_1252_1_1775 ec53842_1252_1_5024

private theorem ec53842_1252_1_8890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_1658 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043

private theorem ec53842_1252_1_9270 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_2622) ec53842_1252_1_3781 :=
  (ec53842_1252_1_3987 ec53842_1252_1_2622 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_1252_1_3781 ec53842_1252_1_960 ec53842_1252_1_2835 ec53842_1252_1_3923)).1

private theorem ec53842_1252_1_9394 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5171 ec53842_1252_1_85 ec53842_1252_1_1697 :=
  ec53842_1252_1_826 ec53842_1252_1_5171 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637

private theorem ec53842_1252_1_9823 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_431 (nat_lit 1)) :=
  ec53842_1252_1_5026 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_1252_1_8876

private theorem ec53842_1252_1_10368 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4884 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_576)) (Nat.mul (nat_lit 2) ec53842_1252_1_795) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4884 ec53842_1252_1_576 ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_4883 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699)

private theorem ec53842_1252_1_10432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 ec53842_1252_1_346 ec53842_1252_1_4299 :=
  ec53842_1252_1_7397 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358

private theorem ec53842_1252_1_10920 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4884 (Nat.mul (Nat.succ (nat_lit 1)) ec53842_1252_1_1124) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4884 ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4884 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_697 ec53842_1252_1_4943 (ec53842_1252_1_4869 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_1252_1_8699) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_10994 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_1252_1_708 ec53842_1252_1_6868 ec53842_1252_1_30 ec53842_1252_1_1371 :=
  ec53842_1252_1_7397 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432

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

private theorem ec53842_1252_1_11611 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 (ec53842_1252_1_794 ec53842_1252_1_5171 ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_3781 (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_5684) (ec53842_1252_1_5734 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5684 ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5684 ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5684 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5684) (ec53842_1252_1_5720 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9394) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5684 ec53842_1252_1_965 ec53842_1252_1_3781 ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5684 ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_5734 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9394)) (ec53842_1252_1_5720 ec53842_1252_1_85 ec53842_1252_1_3781 ec53842_1252_1_1697 ec53842_1252_1_5637) (ec53842_1252_1_3987 ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_1252_1_3781 ec53842_1252_1_960 ec53842_1252_1_2835 ec53842_1252_1_3923)).1)))

private theorem ec53842_1252_1_11617 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_1252_1_2813) :=
  ec53842_1252_1_601 ec53842_1252_1_576 ec53842_1252_1_2813 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1352) ec53842_1252_1_431 ec53842_1252_1_4346 (Nat.add ec53842_1252_1_3152 ec53842_1252_1_1798) ec53842_1252_1_576 ec53842_1252_1_2992 ec53842_1252_1_688 (Nat.mul (nat_lit 2) ec53842_1252_1_1212) ec53842_1252_1_9823 (ec53842_1252_1_5155 ec53842_1252_1_2813 ec53842_1252_1_1212 (nat_lit 2) (ec53842_1252_1_5037 ec53842_1252_1_111 ec53842_1252_1_2813 ec53842_1252_1_1775 ec53842_1252_1_5024)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5033 ec53842_1252_1_3152 ec53842_1252_1_1798 Bool.true Bool.true (ec53842_1252_1_5146 ec53842_1252_1_2821 Bool.true (nat_lit 1) (ec53842_1252_1_5099 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1052 ec53842_1252_1_1450 (ec53842_1252_1_5155 ec53842_1252_1_576 ec53842_1252_1_642 (nat_lit 69) (ec53842_1252_1_5037 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_1252_1_8876)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5033 ec53842_1252_1_2813 ec53842_1252_1_1226 (nat_lit 100) (ec53842_1252_1_5026 ec53842_1252_1_111 ec53842_1252_1_2813 ec53842_1252_1_1775 ec53842_1252_1_5024)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_1252_1_5146 ec53842_1252_1_1183 Bool.true (nat_lit 37) (ec53842_1252_1_5099 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_688 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5033) ec53842_1252_1_9823 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec53842_1252_1_11685 :
    @LE.le Real Real.instLE ec53842_1252_1_914 ec53842_1252_1_3781 :=
  ec53842_1252_1_1061 ec53842_1252_1_6868 ec53842_1252_1_5748 ec53842_1252_1_914 ec53842_1252_1_3781 ec53842_1252_1_1426 ec53842_1252_1_1929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_7369 ec53842_1252_1_576 ec53842_1252_1_1236 (nat_lit 2097152) (ec53842_1252_1_7403 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_1252_1_10994)) (ec53842_1252_1_7412 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_7369 ec53842_1252_1_3365 ec53842_1252_1_3416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_7369 ec53842_1252_1_3002 Bool.false (nat_lit 1048575) (ec53842_1252_1_7433 ec53842_1252_1_958 ec53842_1252_1_2622 ec53842_1252_1_1508 ec53842_1252_1_1729 (ec53842_1252_1_7437 ec53842_1252_1_576 ec53842_1252_1_1229 (nat_lit 2) (ec53842_1252_1_7412 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_1252_1_10994)) (ec53842_1252_1_7403 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432) ec53842_1252_1_6107)) (ec53842_1252_1_7433 ec53842_1252_1_2894 ec53842_1252_1_3781 ec53842_1252_1_2059 ec53842_1252_1_2021 (ec53842_1252_1_7437 ec53842_1252_1_2622 ec53842_1252_1_1416 (nat_lit 1048576) (ec53842_1252_1_7412 ec53842_1252_1_30 ec53842_1252_1_2622 ec53842_1252_1_1371 ec53842_1252_1_10432)) (ec53842_1252_1_7403 ec53842_1252_1_346 ec53842_1252_1_3781 ec53842_1252_1_4299 ec53842_1252_1_7358) ec53842_1252_1_9270))

private theorem ec53842_1252_1_11714 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 3) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_239 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3995 (ec53842_1252_1_239 k)

private theorem ec53842_1252_1_11730 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_239 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_3999 (ec53842_1252_1_239 k)

private theorem ec53842_1252_1_11734 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_239 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_4003 (ec53842_1252_1_239 k)

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11749 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_379)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_379) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_379

private theorem ec53842_1252_1_11771 :
    ∀ (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d ec53842_1252_1_513)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513)) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d ec53842_1252_1_513

private theorem ec53842_1252_1_11776 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_537)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_537) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_537

private theorem ec53842_1252_1_11799 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11843 :
    ∀ (s : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (ec53842_1252_1_239 s) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11844 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_239 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_11848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11799 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11876 :
    ∀ (k : Nat), ec53842_1252_1_4141 (ec53842_1252_1_239 k) → ec53842_1252_1_4141 (ec53842_1252_1_239 k) :=
  fun (k : Nat) ↦ @id (ec53842_1252_1_4141 (ec53842_1252_1_239 k))

private theorem ec53842_1252_1_11893 :
    ∀ (k : Nat), ec53842_1252_1_3996 (ec53842_1252_1_239 k) → ec53842_1252_1_3996 (ec53842_1252_1_239 k) :=
  fun (k : Nat) ↦ @id (ec53842_1252_1_3996 (ec53842_1252_1_239 k))

private theorem ec53842_1252_1_11897 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11744 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11744 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11744 s)

private theorem ec53842_1252_1_11915 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11765 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11765 s)

private theorem ec53842_1252_1_11918 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_239 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11931 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11765 s)).2

private theorem ec53842_1252_1_11934 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_10674 ι ec_h0 c) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).2.1.1

private theorem ec53842_1252_1_11935 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11744 s)).2

private theorem ec53842_1252_1_11941 :
    ∀ (d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) :=
  fun (d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11778 d)).2

private theorem ec53842_1252_1_11945 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_576 (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_576 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_994 (ec53842_1252_1_11873 d)

private theorem ec53842_1252_1_11959 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 2) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4098 (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_11982 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LT.lt Real Real.instLT (ec53842_1252_1_11907 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_11907 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_2813 → @LE.le Real Real.instLE ec53842_1252_1_2813 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11907 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11907 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_1252_1_2987 (ec53842_1252_1_11907 s)

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_11989 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_11842 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_4066 (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_11996 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11868 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11868 s)

private theorem ec53842_1252_1_11997 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_11835 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11835 s)

private theorem ec53842_1252_1_12001 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4130 (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12002 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11835 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11835 s)

private theorem ec53842_1252_1_12003 :
    ∀ (k d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_11778 d) k)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11778 d)) k) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_11778 d) k

private theorem ec53842_1252_1_12020 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11908 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11908 s)

private theorem ec53842_1252_1_12054 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11868 s))) (ec53842_1252_1_11868 s) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11996 s).2

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12061 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).2.1

private theorem ec53842_1252_1_12063 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11817 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11817 s)).1

private theorem ec53842_1252_1_12065 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11935 s).2.1

private theorem ec53842_1252_1_12078 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_11842 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_12127 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_11895 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_3973 (nat_lit 1) (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12167 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11873 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11873 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1812 (ec53842_1252_1_11873 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12180 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_11895 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_12186 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12195 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11931 s).1 ec53842_1252_1_11554

private theorem ec53842_1252_1_12214 :
    ∀ (k s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12235 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11907 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11982 s).1 ec53842_1252_1_11566

private theorem ec53842_1252_1_12280 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LE.le Real Real.instLE (ec53842_1252_1_11835 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11835 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11835 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11835 s) ec53842_1252_1_1340

private theorem ec53842_1252_1_12284 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12300 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11842 k)).2.1

private theorem ec53842_1252_1_12306 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11908 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11908 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11908 s) ec53842_1252_1_1340

private theorem ec53842_1252_1_12311 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 1) (ec53842_1252_1_12130 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4069 (ec53842_1252_1_12130 k)

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12314 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12139 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec53842_1252_1_12139 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12139 s)

private theorem ec53842_1252_1_12321 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11962 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (@LE.le Real Real.instLE (ec53842_1252_1_11962 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_1252_1_11962 s)

private theorem ec53842_1252_1_12326 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12130 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_4084 (ec53842_1252_1_12130 k)

private theorem ec53842_1252_1_12327 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12039 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_12039 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12039 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_12039 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_12039 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12039 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12039 s) → @LE.le Real Real.instLE (ec53842_1252_1_12039 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_12039 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_12039 s)

private theorem ec53842_1252_1_12335 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11873 d) → @LE.le Real Real.instLE (ec53842_1252_1_11873 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast k) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (k d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_1252_1_11873 d) k).2

private theorem ec53842_1252_1_12339 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12280 s).1

private theorem ec53842_1252_1_12340 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11962 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).1

private theorem ec53842_1252_1_12356 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_587 (ec53842_1252_1_12130 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12362 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12130 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12365 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 1) (ec53842_1252_1_12169 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3976 (nat_lit 1) (ec53842_1252_1_12169 k)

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

private theorem ec53842_1252_1_12425 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12169 k)) :=
  fun (k : Nat) ↦ ec53842_1252_1_3973 (nat_lit 0) (ec53842_1252_1_12169 k)

private theorem ec53842_1252_1_12427 :
    ∀ (d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12212 d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12212 d)) :=
  fun (d : Nat) ↦ ec53842_1252_1_1799 (ec53842_1252_1_12212 d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_12452 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12169 k) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3985 (ec53842_1252_1_12169 k) ec53842_1252_1_11611

private theorem ec53842_1252_1_12469 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_537 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12470 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_379 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12473 :
    ∀ (k d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_11873 d) k)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast k) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11873 d))) :=
  fun (k d : Nat) ↦ (ec53842_1252_1_12335 k d).2.1

private theorem ec53842_1252_1_12478 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_536 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12504 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 0) (ec53842_1252_1_12400 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4133 (ec53842_1252_1_12400 k)

private theorem ec53842_1252_1_12548 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12469 s).1

private theorem ec53842_1252_1_12571 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12470 s).2.1

private theorem ec53842_1252_1_12579 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_537 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12469 s).2.1

private theorem ec53842_1252_1_12580 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_536)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12478 s).2.1

private theorem ec53842_1252_1_12587 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) d_1 t :=
  fun (d : Nat) ↦ ec53842_1252_1_1439 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12591 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1590 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12594 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11907 s) → @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11835 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11907 s) (ec53842_1252_1_11835 s)

private theorem ec53842_1252_1_12599 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1221 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1414 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12615 :
    ∀ (k d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 k) → @LE.le Real Real.instLE (ec53842_1252_1_239 k) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12212 d) → @LE.le Real Real.instLE (ec53842_1252_1_12212 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12212 d)))))))))))))) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_239 k) (ec53842_1252_1_12212 d)

private theorem ec53842_1252_1_12624 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 0) (ec53842_1252_1_12414 k) → @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_3976 (nat_lit 0) (ec53842_1252_1_12414 k)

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

private theorem ec53842_1252_1_12670 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_3781 (ec53842_1252_1_12414 k) → @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_4650 (ec53842_1252_1_12414 k) ec53842_1252_1_11685

private theorem ec53842_1252_1_12671 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12514 d)

private theorem ec53842_1252_1_12682 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1665 (ec53842_1252_1_12523 d)

private theorem ec53842_1252_1_12688 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11907 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11982 s).2.2.2.2.2.2.2.2.2.2.1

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

private theorem ec53842_1252_1_12754 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4141 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11876 k (ec53842_1252_1_7629 k (ec53842_1252_1_11934 ι ec_h0 C c S k genericMarker).2)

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

private theorem ec53842_1252_1_12805 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s)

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

private theorem ec53842_1252_1_12854 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (ec53842_1252_1_11835 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_11835 s) (ec53842_1252_1_11907 s) (ec53842_1252_1_11776 s)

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

private theorem ec53842_1252_1_12998 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_1252_1_11962 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12321 s).2.1 (ec53842_1252_1_11996 s).1

private theorem ec53842_1252_1_13003 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) → @LE.le Real Real.instLE (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12116 k d) (ec53842_1252_1_12077 k d)

private theorem ec53842_1252_1_13065 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12898 d)

private theorem ec53842_1252_1_13073 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_13087 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11734 k (ec53842_1252_1_12754 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13100 :
    ∀ (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12898 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12898 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12898 d) (Nat.add k l) Bool.false :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12898 d)

private theorem ec53842_1252_1_13111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_1252_1_3781 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11730 k (ec53842_1252_1_11893 k (ec53842_1252_1_7656 k (ec53842_1252_1_11848 ι ec_h0 C c S k genericMarker).2.2))

private theorem ec53842_1252_1_13122 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12039 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11912 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12039 s) (ec53842_1252_1_11912 s) (ec53842_1252_1_11897 s)

private theorem ec53842_1252_1_13137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11827 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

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

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13310 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11844 k (ec53842_1252_1_11714 k (ec53842_1252_1_12754 ι ec_h0 C c S k genericMarker))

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

private theorem ec53842_1252_1_13431 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_3781 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12127 k (ec53842_1252_1_13087 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13635 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_12128 s)).2.1 ((ec53842_1252_1_12306 s).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11744 s)).1 ec53842_1252_1_11574)

private theorem ec53842_1252_1_13848 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) ec53842_1252_1_519 (ec53842_1252_1_12217 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12658 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)

private theorem ec53842_1252_1_13879 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_769 (ec53842_1252_1_12176 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12587 d ec53842_1252_1_769 (ec53842_1252_1_239 d) (ec53842_1252_1_12176 d) (ec53842_1252_1_12682 d)

private theorem ec53842_1252_1_13907 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_12805 s (ec53842_1252_1_12195 s) (ec53842_1252_1_13073 s)

private theorem ec53842_1252_1_13948 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_698 ec53842_1252_1_5611 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)

private theorem ec53842_1252_1_14105 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12768 d) ec53842_1252_1_519 (ec53842_1252_1_12582 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12826 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)

private theorem ec53842_1252_1_14150 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_12180 k (ec53842_1252_1_11959 k (ec53842_1252_1_13087 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_14166 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_647 (ec53842_1252_1_12722 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12899 d ec53842_1252_1_647 ec53842_1252_1_2752 (ec53842_1252_1_12722 d) (ec53842_1252_1_12938 d)

private theorem ec53842_1252_1_14276 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12514 d) ec53842_1252_1_62 ec53842_1252_1_3125 :=
  fun (d : Nat) ↦ ec53842_1252_1_12658 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)

private theorem ec53842_1252_1_14296 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k) ec53842_1252_1_715 (ec53842_1252_1_12984 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13138 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)

private theorem ec53842_1252_1_14303 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_1252_1_1221 (ec53842_1252_1_12523 d) ec53842_1252_1_387 ec53842_1252_1_4307 :=
  fun (d : Nat) ↦ ec53842_1252_1_12587 d ec53842_1252_1_387 (ec53842_1252_1_11873 d) ec53842_1252_1_4307 (ec53842_1252_1_13879 d)

private theorem ec53842_1252_1_14328 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k) ec53842_1252_1_493 ec53842_1252_1_3128 :=
  fun (k : Nat) ↦ ec53842_1252_1_12716 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)

private theorem ec53842_1252_1_14376 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_2813) (ec53842_1252_1_12253 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_11997 s ec53842_1252_1_2813 (ec53842_1252_1_12139 s) ec53842_1252_1_4156 (ec53842_1252_1_12253 s) (ec53842_1252_1_12002 s) ec53842_1252_1_2904 (ec53842_1252_1_2907 (ec53842_1252_1_12139 s) ec53842_1252_1_576 (ec53842_1252_1_12139 s) (ec53842_1252_1_12314 s))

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

private theorem ec53842_1252_1_15004 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)

private theorem ec53842_1252_1_15018 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)

private theorem ec53842_1252_1_15023 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)

private theorem ec53842_1252_1_15025 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) d t :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)

private theorem ec53842_1252_1_15033 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15034 :
    ∀ (k s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15037 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15040 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15041 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15044 :
    ∀ (k s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15046 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15051 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) ec53842_1252_1_4459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add ec53842_1252_1_2229 ec53842_1252_1_4459) (Bool.or Bool.true Bool.false) :=
  fun (d : Nat) ↦ ec53842_1252_1_12928 d ec53842_1252_1_2229 ec53842_1252_1_4459 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12827 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2752 (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12993 d) (ec53842_1252_1_12832 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)) ec53842_1252_1_7811)

private theorem ec53842_1252_1_15053 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15060 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_15002 k s)

private theorem ec53842_1252_1_15077 :
    ∀ (k s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) ec53842_1252_1_2813 ec53842_1252_1_4272 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_4272) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15033 k s ec53842_1252_1_2813 ec53842_1252_1_4272

private theorem ec53842_1252_1_15078 :
    ∀ (k s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) ec53842_1252_1_576 ec53842_1252_1_3476 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_3476) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15033 k s ec53842_1252_1_576 ec53842_1252_1_3476

private theorem ec53842_1252_1_15113 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec53842_1252_1_1181 (ec53842_1252_1_12875 d) ec53842_1252_1_69 (ec53842_1252_1_12502 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_12899 d ec53842_1252_1_69 ec53842_1252_1_576 (ec53842_1252_1_12502 d) (ec53842_1252_1_14730 d)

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

private theorem ec53842_1252_1_15382 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_2921 (ec53842_1252_1_11835 s) (ec53842_1252_1_11907 s) (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_3572 (ec53842_1252_1_11835 s)) (ec53842_1252_1_12135 s) (ec53842_1252_1_12253 s) (ec53842_1252_1_2906 (ec53842_1252_1_11835 s) ec53842_1252_1_4156 (ec53842_1252_1_12139 s) (ec53842_1252_1_12253 s) ec53842_1252_1_2904 (ec53842_1252_1_12002 s) (ec53842_1252_1_3593 (ec53842_1252_1_12139 s) (ec53842_1252_1_12139 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12139 s)))) (ec53842_1252_1_14376 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_12022 s)) (ec53842_1252_1_11776 s)

private theorem ec53842_1252_1_15403 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_2041 ec53842_1252_1_2530) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_12843 k ec53842_1252_1_914 (ec53842_1252_1_12400 k) ec53842_1252_1_2041 ec53842_1252_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_576 ec53842_1252_1_1752 (nat_lit 2097152) (ec53842_1252_1_12772 k (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_1252_1_14681 k))) (ec53842_1252_1_12790 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k))

private theorem ec53842_1252_1_15419 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11944 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (ec53842_1252_1_2921 (ec53842_1252_1_11908 s) (ec53842_1252_1_11825 s) (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_3572 (ec53842_1252_1_11908 s)) (ec53842_1252_1_12128 s) (ec53842_1252_1_12258 s) (ec53842_1252_1_2906 (ec53842_1252_1_11908 s) ec53842_1252_1_4156 (ec53842_1252_1_12074 s) (ec53842_1252_1_12258 s) ec53842_1252_1_2904 (ec53842_1252_1_12020 s) (ec53842_1252_1_3593 (ec53842_1252_1_12074 s) (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12074 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11908 s) ec53842_1252_1_2813 (ec53842_1252_1_12074 s) ec53842_1252_1_4156 (ec53842_1252_1_12258 s) (ec53842_1252_1_12020 s) ec53842_1252_1_2904 (ec53842_1252_1_2907 (ec53842_1252_1_12074 s) ec53842_1252_1_576 (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12074 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_11944 s)) (ec53842_1252_1_11749 s))

private theorem ec53842_1252_1_15423 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12135 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12022 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12135 s) (ec53842_1252_1_12022 s) (ec53842_1252_1_15382 s)

private theorem ec53842_1252_1_15437 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_1252_1_2256) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13217 k ec53842_1252_1_2256 Bool.true (nat_lit 20971071) (ec53842_1252_1_13202 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1907 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13176 k)) (ec53842_1252_1_15226 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15599 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_1252_1_1066 (ec53842_1252_1_12607 k)) ec53842_1252_1_7957 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1592 (ec53842_1252_1_12607 k) ec53842_1252_1_7957 ec53842_1252_1_3983 (ec53842_1252_1_12400 k) ec53842_1252_1_3957 ec53842_1252_1_2484 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_859 ec53842_1252_1_3056 ec53842_1252_1_1967 ec53842_1252_1_2517 (ec53842_1252_1_12790 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_12785 k) ec53842_1252_1_2752 ec53842_1252_1_2168 (nat_lit 64) (ec53842_1252_1_12790 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)))) (ec53842_1252_1_12772 k ec53842_1252_1_698 (ec53842_1252_1_12400 k) ec53842_1252_1_5611 (ec53842_1252_1_12715 k)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15621 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2579 (ec53842_1252_1_14637 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2579 (ec53842_1252_1_12481 k d) (ec53842_1252_1_14637 k d s) (ec53842_1252_1_14787 k d s)

private theorem ec53842_1252_1_15733 :
    ∀ (d : Nat), @LE.le Real Real.instLE ec53842_1252_1_3982 (ec53842_1252_1_12212 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12827 d) (Nat.add ec53842_1252_1_3464 ec53842_1252_1_1146) Bool.false :=
  fun (d : Nat) ↦ ec53842_1252_1_12960 d ec53842_1252_1_3982 (ec53842_1252_1_12212 d) ec53842_1252_1_3464 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12827 d) ec53842_1252_1_859 ec53842_1252_1_3021 ec53842_1252_1_1565 ec53842_1252_1_2333 (ec53842_1252_1_12893 d ec53842_1252_1_62 ec53842_1252_1_859 (ec53842_1252_1_12541 d) (ec53842_1252_1_14105 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_12827 d) ec53842_1252_1_2752 ec53842_1252_1_1832 (nat_lit 1) (ec53842_1252_1_12893 d ec53842_1252_1_519 ec53842_1252_1_2752 (ec53842_1252_1_12582 d) (ec53842_1252_1_12868 d)))) (ec53842_1252_1_12832 d (nat_lit 1) (ec53842_1252_1_12212 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14669 d))

private theorem ec53842_1252_1_15776 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2801 (ec53842_1252_1_14831 k s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_2801 (ec53842_1252_1_12169 k) (ec53842_1252_1_14831 k s) (ec53842_1252_1_15004 k s)

private theorem ec53842_1252_1_15865 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) ec53842_1252_1_5327 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12785 k) (Nat.add ec53842_1252_1_5177 ec53842_1252_1_5327) (Bool.or Bool.false Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_12864 k ec53842_1252_1_5177 ec53842_1252_1_5327 Bool.false Bool.true (ec53842_1252_1_12864 k ec53842_1252_1_2221 ec53842_1252_1_3763 Bool.false Bool.false (ec53842_1252_1_12879 k ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1923 (nat_lit 0) (ec53842_1252_1_12772 k ec53842_1252_1_144 ec53842_1252_1_859 ec53842_1252_1_1547 (ec53842_1252_1_14328 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12785 k)) ec53842_1252_1_1813) (ec53842_1252_1_12869 k ec53842_1252_1_3538 Bool.false (nat_lit 63) (ec53842_1252_1_12879 k ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2183 ec53842_1252_1_1484 (ec53842_1252_1_12772 k ec53842_1252_1_493 ec53842_1252_1_2752 ec53842_1252_1_3128 (ec53842_1252_1_13948 k)) (ec53842_1252_1_14915 k) ec53842_1252_1_6147)))

private theorem ec53842_1252_1_15870 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_914 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_2241 ec53842_1252_1_1585) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13202 k ec53842_1252_1_914 (ec53842_1252_1_12414 k) ec53842_1252_1_2241 ec53842_1252_1_1585 (ec53842_1252_1_13226 k ec53842_1252_1_576 ec53842_1252_1_1894 (nat_lit 2097152) (ec53842_1252_1_13151 k ec53842_1252_1_315 ec53842_1252_1_576 (ec53842_1252_1_12795 k) (ec53842_1252_1_14897 k))) (ec53842_1252_1_13174 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k))

private theorem ec53842_1252_1_15941 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_1252_1_1123 (ec53842_1252_1_13102 k)) ec53842_1252_1_8495 Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_1639 (ec53842_1252_1_13102 k) ec53842_1252_1_8495 ec53842_1252_1_3988 (ec53842_1252_1_12414 k) ec53842_1252_1_4213 ec53842_1252_1_1491 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2180 ec53842_1252_1_2590 (ec53842_1252_1_13174 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (ec53842_1252_1_13189 k ec53842_1252_1_2813 ec53842_1252_1_2467 (nat_lit 64) (ec53842_1252_1_13174 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k)))) (ec53842_1252_1_13151 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_1252_1_15220 k)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15952 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2422 (ec53842_1252_1_14434 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2422 (ec53842_1252_1_12351 k d) (ec53842_1252_1_14434 k d s) (ec53842_1252_1_15621 k d s)

private theorem ec53842_1252_1_16048 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) ec53842_1252_1_5372 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13176 k) (Nat.add ec53842_1252_1_6039 ec53842_1252_1_5372) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13206 k ec53842_1252_1_6039 ec53842_1252_1_5372 Bool.true Bool.true (ec53842_1252_1_13206 k ec53842_1252_1_2732 ec53842_1252_1_4512 Bool.false Bool.true (ec53842_1252_1_13217 k ec53842_1252_1_2377 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13176 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2245 (nat_lit 0) (ec53842_1252_1_13151 k ec53842_1252_1_406 ec53842_1252_1_984 (ec53842_1252_1_12819 k) (ec53842_1252_1_14296 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13176 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13217 k ec53842_1252_1_4304 Bool.true (nat_lit 63) (ec53842_1252_1_13202 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2668 ec53842_1252_1_2302 (ec53842_1252_1_13226 k ec53842_1252_1_2813 ec53842_1252_1_2404 (nat_lit 10) (ec53842_1252_1_13151 k ec53842_1252_1_715 ec53842_1252_1_2813 (ec53842_1252_1_12984 k) (ec53842_1252_1_13167 k))) (ec53842_1252_1_13189 k ec53842_1252_1_576 ec53842_1252_1_1907 (nat_lit 7) (ec53842_1252_1_15226 k)) ec53842_1252_1_11549)))

private theorem ec53842_1252_1_16051 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2625 (ec53842_1252_1_14723 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_2625 (ec53842_1252_1_11895 k) (ec53842_1252_1_14723 s) (ec53842_1252_1_15776 k s)

private theorem ec53842_1252_1_16073 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) :=
  fun (d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_12514 d) ec53842_1252_1_6330 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11873 d) (nat_lit 0) ec53842_1252_1_1565 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12638 d)) (ec53842_1252_1_12634 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_1252_1_12763 d ec53842_1252_1_2229 ec53842_1252_1_5292 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12638 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 d) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_12749 d) (ec53842_1252_1_12671 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec53842_1252_1_12763 d ec53842_1252_1_1546 ec53842_1252_1_4315 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_12638 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2622 (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_12749 d) (ec53842_1252_1_12671 d (nat_lit 1) ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14276 d)) ec53842_1252_1_11554) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12638 d) (ec53842_1252_1_11880 d) (ec53842_1252_1_11873 d) ec53842_1252_1_3065 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12638 d) (ec53842_1252_1_239 d) ec53842_1252_1_2622 ec53842_1252_1_1832 ec53842_1252_1_1097 (ec53842_1252_1_12634 d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12217 d) (ec53842_1252_1_12651 d)) (ec53842_1252_1_12634 d (nat_lit 1) ec53842_1252_1_2622 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14276 d))) (ec53842_1252_1_12671 d ec53842_1252_1_62 (ec53842_1252_1_11873 d) ec53842_1252_1_3125 (ec53842_1252_1_13848 d)) (ec53842_1252_1_11771 d))))

private theorem ec53842_1252_1_16093 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_2133 (ec53842_1252_1_14216 k d s) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_2133 (ec53842_1252_1_12130 k) (ec53842_1252_1_14216 k d s) (ec53842_1252_1_15952 k d s)

private theorem ec53842_1252_1_16118 :
    ∀ (k d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12077 k d) :=
  fun (k d : Nat) ↦ ec53842_1252_1_13003 k d (ec53842_1252_1_12387 k d (ec53842_1252_1_16073 d)) (ec53842_1252_1_13319 k d)

private theorem ec53842_1252_1_16156 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2465 (ec53842_1252_1_14577 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_2465 (ec53842_1252_1_12209 s) (ec53842_1252_1_14577 s) (ec53842_1252_1_16051 k s)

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

private theorem ec53842_1252_1_16221 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2249 (ec53842_1252_1_14477 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_2249 ec53842_1252_1_3009 (ec53842_1252_1_14477 s) (ec53842_1252_1_16156 k s)

private theorem ec53842_1252_1_16258 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_1055 (ec53842_1252_1_13576 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_1055 (ec53842_1252_1_12376 k d) (ec53842_1252_1_13576 k d) (ec53842_1252_1_16215 k d s)

private theorem ec53842_1252_1_16275 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2000 (ec53842_1252_1_14192 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_2000 (ec53842_1252_1_12411 s) (ec53842_1252_1_14192 s) (ec53842_1252_1_16221 k s)

private theorem ec53842_1252_1_16300 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_681 (ec53842_1252_1_13022 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_681 (ec53842_1252_1_12446 d) (ec53842_1252_1_13022 k d) (ec53842_1252_1_16258 k d s)

private theorem ec53842_1252_1_16328 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_1457 (ec53842_1252_1_14101 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_1457 ec53842_1252_1_2813 (ec53842_1252_1_14101 s) (ec53842_1252_1_16275 k s)

private theorem ec53842_1252_1_16329 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 ec53842_1252_1_1457) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15023 k s ec53842_1252_1_1457 ec53842_1252_1_2813 (ec53842_1252_1_14101 s) (ec53842_1252_1_16275 k s)

private theorem ec53842_1252_1_16332 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_395 (ec53842_1252_1_12934 k d) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_395 ec53842_1252_1_859 (ec53842_1252_1_12934 k d) (ec53842_1252_1_16300 k d s)

private theorem ec53842_1252_1_16353 :
    ∀ (k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s) ec53842_1252_1_279 ec53842_1252_1_1487 :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14778 k d s ec53842_1252_1_279 (ec53842_1252_1_12769 k d) ec53842_1252_1_1487 (ec53842_1252_1_16332 k d s)

private theorem ec53842_1252_1_16359 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_1278 (ec53842_1252_1_13936 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_1278 ec53842_1252_1_984 (ec53842_1252_1_13936 s) (ec53842_1252_1_16328 k s)

private theorem ec53842_1252_1_16372 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316907814353778891874657632272) ec53842_1252_1_2771 (ec53842_1252_1_14768 k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2771 (nat_lit 1)) :=
  fun (k d s : Nat) ↦ ec53842_1252_1_14786 k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316907814353778891874657632272)) (ec53842_1252_1_16353 k d s)

private theorem ec53842_1252_1_16390 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 ec53842_1252_1_828) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15023 k s ec53842_1252_1_828 (ec53842_1252_1_11878 s) (ec53842_1252_1_13696 s) (ec53842_1252_1_16359 k s)

private theorem ec53842_1252_1_16391 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_828 (ec53842_1252_1_13696 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_828 (ec53842_1252_1_11878 s) (ec53842_1252_1_13696 s) (ec53842_1252_1_16359 k s)

private theorem ec53842_1252_1_16395 :
    ∀ (k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14783 k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_3076) :=
  fun (k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_14783 k d s) ec53842_1252_1_576 ec53842_1252_1_3076 (nat_lit 1048576) (ec53842_1252_1_16372 k d s)

private theorem ec53842_1252_1_16411 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_480 (ec53842_1252_1_13135 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_480 (ec53842_1252_1_12299 s) (ec53842_1252_1_13135 s) (ec53842_1252_1_16391 k s)

private theorem ec53842_1252_1_16422 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_12452 k (ec53842_1252_1_12365 k (ec53842_1252_1_13431 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_15941 k (ec53842_1252_1_16048 k (ec53842_1252_1_13425 k (ec53842_1252_1_13397 k (ec53842_1252_1_15870 k (ec53842_1252_1_12670 k (ec53842_1252_1_12624 k (ec53842_1252_1_12425 k (ec53842_1252_1_13431 ι ec_h0 C c S k genericMarker)))))) (ec53842_1252_1_15437 k)))))

private theorem ec53842_1252_1_16432 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_9 (ec53842_1252_1_12701 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15025 k s ec53842_1252_1_9 ec53842_1252_1_576 (ec53842_1252_1_12701 s) (ec53842_1252_1_16411 k s)

private theorem ec53842_1252_1_16433 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 ec53842_1252_1_9) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15023 k s ec53842_1252_1_9 ec53842_1252_1_576 (ec53842_1252_1_12701 s) (ec53842_1252_1_16411 k s)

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

private theorem ec53842_1252_1_17681 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_239 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12214 k s (ec53842_1252_1_13310 ι ec_h0 C c S k genericMarker) (ec53842_1252_1_17669 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17683 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17671 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_13310 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_17705 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_537) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12548 s (ec53842_1252_1_17681 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17731 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12235 s (ec53842_1252_1_17705 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17749 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (ec53842_1252_1_11907 s) (ec53842_1252_1_11835 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11835 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12594 s (ec53842_1252_1_17705 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17780 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 (ec53842_1252_1_11907 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11907 s))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12688 s (ec53842_1252_1_17731 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11835 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17749 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_12854 s)

private theorem ec53842_1252_1_17817 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_12339 s (ec53842_1252_1_17797 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_17820 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11835 s) ec53842_1252_1_1340) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_17817 ι ec_h0 C c S k genericMarker d s hs ec53842_1252_1_11566

private theorem ec53842_1252_1_17848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12135 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11868 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12135 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec53842_1252_1_11868 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_616 (ec53842_1252_1_12135 s) (ec53842_1252_1_11868 s) (ec53842_1252_1_17820 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18018 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_4895 ec53842_1252_1_3934) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15046 k s (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_4895 ec53842_1252_1_3934 (ec53842_1252_1_15018 k s ec53842_1252_1_2625 (ec53842_1252_1_11895 k) (ec53842_1252_1_14723 s) (ec53842_1252_1_15776 k s)) (ec53842_1252_1_16390 k s) (ec53842_1252_1_17683 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18027 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.mul (Nat.succ (nat_lit 1089999)) ec53842_1252_1_7037) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15034 k s ec53842_1252_1_7037 Bool.false (nat_lit 1089999) (ec53842_1252_1_18018 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18032 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) ec53842_1252_1_8895 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_7223 ec53842_1252_1_8895) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15044 k s ec53842_1252_1_7223 ec53842_1252_1_8895 Bool.false Bool.true (ec53842_1252_1_18027 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18145 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_6468 ec53842_1252_1_3706) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15060 k s (ec53842_1252_1_12316 s) (ec53842_1252_1_12299 s) ec53842_1252_1_6468 ec53842_1252_1_3706 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15002 k s) ec53842_1252_1_3009 (ec53842_1252_1_12082 s) ec53842_1252_1_4625 ec53842_1252_1_3277 (ec53842_1252_1_15018 k s ec53842_1252_1_2249 ec53842_1252_1_3009 (ec53842_1252_1_14477 s) (ec53842_1252_1_16156 k s)) (ec53842_1252_1_15018 k s (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5270916573519783202004673083600)) (ec53842_1252_1_16432 k s))) (ec53842_1252_1_15023 k s ec53842_1252_1_480 (ec53842_1252_1_12299 s) (ec53842_1252_1_13135 s) (ec53842_1252_1_16391 k s)) (ec53842_1252_1_17780 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18151 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_1252_1_7997) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15034 k s ec53842_1252_1_7997 Bool.false (nat_lit 99) (ec53842_1252_1_18145 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18156 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) ec53842_1252_1_10036 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_8107 ec53842_1252_1_10036) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15044 k s ec53842_1252_1_8107 ec53842_1252_1_10036 Bool.false Bool.true (ec53842_1252_1_18151 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18183 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_7223 ec53842_1252_1_8895) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18032 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_15034 k s ec53842_1252_1_8808 Bool.true (nat_lit 1089999) (ec53842_1252_1_15041 k s (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_5248 ec53842_1252_1_6914 (ec53842_1252_1_15053 k s (ec53842_1252_1_12169 k) ec53842_1252_1_5118 (nat_lit 65536) (ec53842_1252_1_15018 k s ec53842_1252_1_2801 (ec53842_1252_1_12169 k) (ec53842_1252_1_14831 k s) (ec53842_1252_1_15004 k s))) (ec53842_1252_1_15037 k s (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_4891 ec53842_1252_1_3602 (ec53842_1252_1_15023 k s ec53842_1252_1_2625 (ec53842_1252_1_11895 k) (ec53842_1252_1_14723 s) (ec53842_1252_1_15776 k s)) (ec53842_1252_1_15078 k s (nat_lit 1048576) (ec53842_1252_1_16433 k s))) (ec53842_1252_1_14150 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_18282 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_6759 ec53842_1252_1_10172) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15044 k s ec53842_1252_1_6759 ec53842_1252_1_10172 Bool.false Bool.true (ec53842_1252_1_15034 k s ec53842_1252_1_6592 Bool.false (nat_lit 99) (ec53842_1252_1_15060 k s (ec53842_1252_1_12299 s) (ec53842_1252_1_12411 s) ec53842_1252_1_3728 ec53842_1252_1_4472 (ec53842_1252_1_15018 k s ec53842_1252_1_480 (ec53842_1252_1_12299 s) (ec53842_1252_1_13135 s) (ec53842_1252_1_16391 k s)) (ec53842_1252_1_15023 k s ec53842_1252_1_2000 (ec53842_1252_1_12411 s) (ec53842_1252_1_14192 s) (ec53842_1252_1_16221 k s)) (ec53842_1252_1_15423 s))) (ec53842_1252_1_18183 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18283 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) ec53842_1252_1_10793 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_10716 ec53842_1252_1_10793) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_15044 k s ec53842_1252_1_10716 ec53842_1252_1_10793 Bool.true Bool.true (ec53842_1252_1_18282 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_18380 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_8107 ec53842_1252_1_10036) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18156 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_15044 k s ec53842_1252_1_8612 ec53842_1252_1_7228 Bool.true Bool.true (ec53842_1252_1_15034 k s ec53842_1252_1_8527 Bool.true (nat_lit 99) (ec53842_1252_1_15041 k s ec53842_1252_1_984 ec53842_1252_1_5313 ec53842_1252_1_4037 ec53842_1252_1_7143 (ec53842_1252_1_15018 k s ec53842_1252_1_1278 ec53842_1252_1_984 (ec53842_1252_1_13936 s) (ec53842_1252_1_16328 k s)) (ec53842_1252_1_15037 k s ec53842_1252_1_3009 ec53842_1252_1_2947 ec53842_1252_1_4651 ec53842_1252_1_4476 (ec53842_1252_1_15023 k s ec53842_1252_1_2249 ec53842_1252_1_3009 (ec53842_1252_1_14477 s) (ec53842_1252_1_16156 k s)) (ec53842_1252_1_15077 k s (nat_lit 1) (ec53842_1252_1_16329 k s))) ec53842_1252_1_11617)) (ec53842_1252_1_15034 k s ec53842_1252_1_7048 Bool.true (nat_lit 71434239999) (ec53842_1252_1_15041 k s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_3724 ec53842_1252_1_5093 (ec53842_1252_1_15053 k s ec53842_1252_1_576 ec53842_1252_1_3528 (nat_lit 18446744073709551616) (ec53842_1252_1_15018 k s ec53842_1252_1_9 ec53842_1252_1_576 (ec53842_1252_1_12701 s) (ec53842_1252_1_16411 k s))) (ec53842_1252_1_15023 k s ec53842_1252_1_2801 (ec53842_1252_1_12169 k) (ec53842_1252_1_14831 k s) (ec53842_1252_1_15004 k s)) (ec53842_1252_1_16422 ι ec_h0 C c S k genericMarker))))

private theorem ec53842_1252_1_18644 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add ec53842_1252_1_10716 ec53842_1252_1_10793) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18283 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_18380 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19695 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15018 k s

private theorem ec53842_1252_1_19713 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) ↦ ec53842_1252_1_15060 k s

private theorem ec53842_1252_1_19717 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2625 (ec53842_1252_1_14723 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_16051 k s

private theorem ec53842_1252_1_19720 :
    ∀ (k s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) ↦ ec53842_1252_1_15034 k s

private theorem ec53842_1252_1_19726 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15023 k s

private theorem ec53842_1252_1_19736 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15053 k s

private theorem ec53842_1252_1_19740 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 ec53842_1252_1_9) :=
  fun (k s : Nat) ↦ ec53842_1252_1_16433 k s

private theorem ec53842_1252_1_19747 :
    ∀ (k s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15044 k s

private theorem ec53842_1252_1_19748 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k s : Nat) ↦ ec53842_1252_1_15040 k s

private theorem ec53842_1252_1_19750 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) ↦ ec53842_1252_1_15041 k s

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

private theorem ec53842_1252_1_19963 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_19922 s B)

private theorem ec53842_1252_1_19977 :
    ∀ (s : Nat) (B y : Real), @LE.le Real Real.instLE (ec53842_1252_1_19906 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19906 s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec53842_1252_1_19906 s B)

private theorem ec53842_1252_1_20016 :
    ∀ (s : Nat) (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_19922 s B)) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_19963 s B).1

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20079 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12284 s (ec53842_1252_1_19953 s B)

private theorem ec53842_1252_1_20155 :
    ∀ (s : Nat) (B : Real), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LE.le Real Real.instLE (ec53842_1252_1_12025 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_19953 s B) → @LE.le Real Real.instLE (ec53842_1252_1_19953 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)))))))))) :=
  fun (s : Nat) (B : Real) ↦ (ec53842_1252_1_20079 s B).2.2.2.2

private theorem ec53842_1252_1_20344 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_19703 s B) (ec53842_1252_1_12204 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19940 s B).1 (ec53842_1252_1_20044 s B hB) (ec53842_1252_1_12998 s)

private theorem ec53842_1252_1_20537 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19703 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (ec53842_1252_1_20051 s B) (@Eq.refl Bool Bool.true)).1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20594 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19906 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_19953 s B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_19977 s B (ec53842_1252_1_19953 s B) (ec53842_1252_1_19948 s B) (ec53842_1252_1_20344 s B hB)

private theorem ec53842_1252_1_20595 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19953 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19906 s B) (ec53842_1252_1_19953 s B) (ec53842_1252_1_20344 s B hB) (ec53842_1252_1_19948 s B)

private theorem ec53842_1252_1_20665 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12025 s) (ec53842_1252_1_19953 s B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_20079 s B).1 (ec53842_1252_1_13907 s) (ec53842_1252_1_20595 s B hB)

private theorem ec53842_1252_1_21045 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 d) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)

private theorem ec53842_1252_1_21047 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)

private theorem ec53842_1252_1_21049 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) d t :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)

private theorem ec53842_1252_1_21050 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5779 d) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)

private theorem ec53842_1252_1_21054 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21055 :
    ∀ (k s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21056 :
    ∀ (k s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21058 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21059 :
    ∀ (k s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21060 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21061 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21063 :
    ∀ (k s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21064 :
    ∀ (k s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21065 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_21051 k s B)

private theorem ec53842_1252_1_21083 :
    ∀ (k s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) ec53842_1252_1_576 ec53842_1252_1_5993 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_5993) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21064 k s B ec53842_1252_1_576 ec53842_1252_1_5993

private theorem ec53842_1252_1_21431 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 ec53842_1252_1_5724) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21045 k s B ec53842_1252_1_5724 (ec53842_1252_1_12128 s) (ec53842_1252_1_20983 k s B) (ec53842_1252_1_21047 k s B)

private theorem ec53842_1252_1_21432 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5724 (ec53842_1252_1_20983 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_5724 (ec53842_1252_1_12128 s) (ec53842_1252_1_20983 k s B) (ec53842_1252_1_21047 k s B)

private theorem ec53842_1252_1_21475 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5477 (ec53842_1252_1_20970 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_5477 (ec53842_1252_1_12121 s) (ec53842_1252_1_20970 k s B) (ec53842_1252_1_21432 k s B)

private theorem ec53842_1252_1_21511 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5336 (ec53842_1252_1_20945 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_5336 (ec53842_1252_1_12288 s) (ec53842_1252_1_20945 k s B) (ec53842_1252_1_21475 k s B)

private theorem ec53842_1252_1_21550 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5200 (ec53842_1252_1_20914 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_5200 ec53842_1252_1_3009 (ec53842_1252_1_20914 k s B) (ec53842_1252_1_21511 k s B)

private theorem ec53842_1252_1_21576 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_5130 (ec53842_1252_1_20899 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_5130 (ec53842_1252_1_12342 s) (ec53842_1252_1_20899 k s B) (ec53842_1252_1_21550 k s B)

private theorem ec53842_1252_1_21595 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4946 (ec53842_1252_1_20862 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4946 (ec53842_1252_1_19956 s B) (ec53842_1252_1_20862 k s B) (ec53842_1252_1_21576 k s B)

private theorem ec53842_1252_1_21620 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) (ec53842_1252_1_12135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 ec53842_1252_1_4735) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21045 k s B ec53842_1252_1_4735 (ec53842_1252_1_12135 s) (ec53842_1252_1_20828 k s B) (ec53842_1252_1_21595 k s B)

private theorem ec53842_1252_1_21621 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4735 (ec53842_1252_1_20828 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4735 (ec53842_1252_1_12135 s) (ec53842_1252_1_20828 k s B) (ec53842_1252_1_21595 k s B)

private theorem ec53842_1252_1_21648 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4669 (ec53842_1252_1_20792 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4669 (ec53842_1252_1_12166 s) (ec53842_1252_1_20792 k s B) (ec53842_1252_1_21621 k s B)

private theorem ec53842_1252_1_21675 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4400 (ec53842_1252_1_20772 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4400 ec53842_1252_1_327 (ec53842_1252_1_20772 k s B) (ec53842_1252_1_21648 k s B)

private theorem ec53842_1252_1_21699 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4199 (ec53842_1252_1_20713 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4199 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20713 k s B) (ec53842_1252_1_21675 k s B)

private theorem ec53842_1252_1_21719 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_4094 (ec53842_1252_1_20688 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_4094 (ec53842_1252_1_12257 s) (ec53842_1252_1_20688 k s B) (ec53842_1252_1_21699 k s B)

private theorem ec53842_1252_1_21733 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_3922 (ec53842_1252_1_20647 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_3922 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20647 k s B) (ec53842_1252_1_21719 k s B)

private theorem ec53842_1252_1_21749 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_3666 (ec53842_1252_1_20610 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_3666 (ec53842_1252_1_12526 s) (ec53842_1252_1_20610 k s B) (ec53842_1252_1_21733 k s B)

private theorem ec53842_1252_1_21763 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_3526 (ec53842_1252_1_20551 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_3526 (ec53842_1252_1_20001 s B) (ec53842_1252_1_20551 k s B) (ec53842_1252_1_21749 k s B)

private theorem ec53842_1252_1_21776 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_3253 (ec53842_1252_1_20392 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_3253 (ec53842_1252_1_20054 s B) (ec53842_1252_1_20392 k s B) (ec53842_1252_1_21763 k s B)

private theorem ec53842_1252_1_21782 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_2927 (ec53842_1252_1_20301 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_2927 (ec53842_1252_1_12324 s) (ec53842_1252_1_20301 k s B) (ec53842_1252_1_21776 k s B)

private theorem ec53842_1252_1_21796 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_2840 (ec53842_1252_1_19696 k s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_2840 (ec53842_1252_1_20134 s B) (ec53842_1252_1_19696 k s) (ec53842_1252_1_21782 k s B)

private theorem ec53842_1252_1_21808 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_2679 (ec53842_1252_1_19735 k s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_2679 (ec53842_1252_1_12247 s) (ec53842_1252_1_19735 k s) (ec53842_1252_1_21796 k s B)

private theorem ec53842_1252_1_21819 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_2466 (ec53842_1252_1_19723 k s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_2466 (ec53842_1252_1_12169 k) (ec53842_1252_1_19723 k s) (ec53842_1252_1_21808 k s B)

private theorem ec53842_1252_1_21828 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_2163 (ec53842_1252_1_14181 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_2163 (ec53842_1252_1_11895 k) (ec53842_1252_1_14181 s) (ec53842_1252_1_21819 k s B)

private theorem ec53842_1252_1_21837 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_1882 (ec53842_1252_1_13894 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_1882 (ec53842_1252_1_12207 s) (ec53842_1252_1_13894 s) (ec53842_1252_1_21828 k s B)

private theorem ec53842_1252_1_21848 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_1469 (ec53842_1252_1_13357 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_1469 (ec53842_1252_1_12466 s) (ec53842_1252_1_13357 s) (ec53842_1252_1_21837 k s B)

private theorem ec53842_1252_1_21858 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_1295 (ec53842_1252_1_13162 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_1295 ec53842_1252_1_2813 (ec53842_1252_1_13162 s) (ec53842_1252_1_21848 k s B)

private theorem ec53842_1252_1_21859 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 ec53842_1252_1_1295) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21045 k s B ec53842_1252_1_1295 ec53842_1252_1_2813 (ec53842_1252_1_13162 s) (ec53842_1252_1_21848 k s B)

private theorem ec53842_1252_1_21865 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_813 (ec53842_1252_1_12428 s) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_813 (ec53842_1252_1_11868 s) (ec53842_1252_1_12428 s) (ec53842_1252_1_21858 k s B)

private theorem ec53842_1252_1_21877 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_374 ec53842_1252_1_3141 :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_374 (ec53842_1252_1_11878 s) ec53842_1252_1_3141 (ec53842_1252_1_21865 k s B)

private theorem ec53842_1252_1_21888 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_169 ec53842_1252_1_1498 :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21049 k s B ec53842_1252_1_169 ec53842_1252_1_984 ec53842_1252_1_1498 (ec53842_1252_1_21877 k s B)

private theorem ec53842_1252_1_21900 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 (nat_lit 1)) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21045 k s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3600127704648171500445806374896543088)) (ec53842_1252_1_21888 k s B)

private theorem ec53842_1252_1_21908 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21051 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_5993) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21083 k s B (nat_lit 1048576) (ec53842_1252_1_21900 k s B)

private theorem ec53842_1252_1_22032 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.mul (Nat.succ (nat_lit 1135)) ec53842_1252_1_10490) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21055 k s B ec53842_1252_1_10490 Bool.true (nat_lit 1135) (ec53842_1252_1_21060 k s B (ec53842_1252_1_12664 s) (ec53842_1252_1_12463 s) ec53842_1252_1_6719 ec53842_1252_1_9719 (ec53842_1252_1_21059 k s B (ec53842_1252_1_12466 s) ec53842_1252_1_6567 (nat_lit 65536) (ec53842_1252_1_21050 k s B ec53842_1252_1_1469 (ec53842_1252_1_12466 s) (ec53842_1252_1_13357 s) (ec53842_1252_1_21837 k s B))) (ec53842_1252_1_21063 k s B (ec53842_1252_1_12128 s) ec53842_1252_1_965 ec53842_1252_1_8485 ec53842_1252_1_6138 (ec53842_1252_1_21431 k s B) (ec53842_1252_1_21908 k s B)) (ec53842_1252_1_13635 s))

private theorem ec53842_1252_1_22050 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10511 ec53842_1252_1_11190) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_10511 ec53842_1252_1_11190 Bool.true Bool.false (ec53842_1252_1_22032 k s B)

private theorem ec53842_1252_1_22091 :
    ∀ (k s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_984 ec53842_1252_1_5313 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_6072 ec53842_1252_1_9754) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21060 k s B ec53842_1252_1_984 ec53842_1252_1_5313 ec53842_1252_1_6072 ec53842_1252_1_9754 (ec53842_1252_1_21050 k s B ec53842_1252_1_169 ec53842_1252_1_984 ec53842_1252_1_1498 (ec53842_1252_1_21877 k s B)) (ec53842_1252_1_21063 k s B ec53842_1252_1_3009 ec53842_1252_1_2947 ec53842_1252_1_8259 ec53842_1252_1_6629 (ec53842_1252_1_21045 k s B ec53842_1252_1_5200 ec53842_1252_1_3009 (ec53842_1252_1_20914 k s B) (ec53842_1252_1_21511 k s B)) (ec53842_1252_1_21064 k s B ec53842_1252_1_2813 ec53842_1252_1_6487 (nat_lit 1) (ec53842_1252_1_21859 k s B)))

private theorem ec53842_1252_1_22092 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_6072 ec53842_1252_1_9754) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_22091 k s B ec53842_1252_1_11617

private theorem ec53842_1252_1_22109 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.mul (Nat.succ (nat_lit 74448895)) ec53842_1252_1_10421) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21055 k s B ec53842_1252_1_10421 Bool.true (nat_lit 74448895) (ec53842_1252_1_22092 k s B)

private theorem ec53842_1252_1_22394 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10130 ec53842_1252_1_11059) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_10130 ec53842_1252_1_11059 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_10088 Bool.false (nat_lit 399) (ec53842_1252_1_21061 k s B (ec53842_1252_1_12257 s) (ec53842_1252_1_12121 s) ec53842_1252_1_7780 ec53842_1252_1_8440 (ec53842_1252_1_21050 k s B ec53842_1252_1_4094 (ec53842_1252_1_12257 s) (ec53842_1252_1_20688 k s B) (ec53842_1252_1_21699 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_5477 (ec53842_1252_1_12121 s) (ec53842_1252_1_20970 k s B) (ec53842_1252_1_21432 k s B)) (ec53842_1252_1_13122 s))) (ec53842_1252_1_21056 k s B ec53842_1252_1_9583 ec53842_1252_1_10240 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_9521 Bool.false (nat_lit 3) (ec53842_1252_1_21061 k s B ec53842_1252_1_327 ec53842_1252_1_2813 ec53842_1252_1_7919 ec53842_1252_1_6487 (ec53842_1252_1_21050 k s B ec53842_1252_1_4400 ec53842_1252_1_327 (ec53842_1252_1_20772 k s B) (ec53842_1252_1_21648 k s B)) (ec53842_1252_1_21859 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))) (ec53842_1252_1_21055 k s B ec53842_1252_1_10215 Bool.false (nat_lit 3) (ec53842_1252_1_21054 k s B (ec53842_1252_1_12462 s) (ec53842_1252_1_12342 s) ec53842_1252_1_8370 ec53842_1252_1_8198 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_21051 k s B) (ec53842_1252_1_12288 s) ec53842_1252_1_8370 (ec53842_1252_1_21045 k s B ec53842_1252_1_5336 (ec53842_1252_1_12288 s) (ec53842_1252_1_20945 k s B) (ec53842_1252_1_21475 k s B))) (ec53842_1252_1_21045 k s B ec53842_1252_1_5130 (ec53842_1252_1_12342 s) (ec53842_1252_1_20899 k s B) (ec53842_1252_1_21550 k s B)) (ec53842_1252_1_12340 s))))

private theorem ec53842_1252_1_22401 :
    ∀ (k s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_7088 ec53842_1252_1_9040) Bool.true :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21060 k s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_7088 ec53842_1252_1_9040 (ec53842_1252_1_21059 k s B (ec53842_1252_1_12169 k) ec53842_1252_1_6948 (nat_lit 65536) (ec53842_1252_1_21050 k s B ec53842_1252_1_2466 (ec53842_1252_1_12169 k) (ec53842_1252_1_19723 k s) (ec53842_1252_1_21808 k s B))) (ec53842_1252_1_21063 k s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_6831 ec53842_1252_1_6138 (ec53842_1252_1_21045 k s B ec53842_1252_1_2163 (ec53842_1252_1_11895 k) (ec53842_1252_1_14181 s) (ec53842_1252_1_21819 k s B)) (ec53842_1252_1_21908 k s B))

private theorem ec53842_1252_1_22402 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_7088 ec53842_1252_1_9040) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (B : Real) ↦ ec53842_1252_1_22401 k s B (ec53842_1252_1_14150 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22405 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11340 ec53842_1252_1_11410) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_11340 ec53842_1252_1_11410 Bool.false Bool.false (ec53842_1252_1_22394 k s B)

private theorem ec53842_1252_1_22444 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.mul (Nat.succ (nat_lit 744488959999)) ec53842_1252_1_10216) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (B : Real) ↦ ec53842_1252_1_21055 k s B ec53842_1252_1_10216 Bool.true (nat_lit 744488959999) (ec53842_1252_1_22402 ι ec_h0 C c S k genericMarker s B)

private theorem ec53842_1252_1_22460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_10731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10241 ec53842_1252_1_10731) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_10241 ec53842_1252_1_10731 Bool.true Bool.false (ec53842_1252_1_22444 ι ec_h0 C c S k genericMarker s B)

private theorem ec53842_1252_1_22618 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_6417 ec53842_1252_1_9025) (Bool.or Bool.false Bool.true) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_6417 ec53842_1252_1_9025 Bool.false Bool.true (ec53842_1252_1_21055 k s B ec53842_1252_1_6257 Bool.false (nat_lit 74448895) (ec53842_1252_1_21054 k s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_6078 (ec53842_1252_1_21065 k s B) (ec53842_1252_1_21045 k s B ec53842_1252_1_169 ec53842_1252_1_984 ec53842_1252_1_1498 (ec53842_1252_1_21877 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))) (ec53842_1252_1_21055 k s B ec53842_1252_1_8979 Bool.true (nat_lit 744488) (ec53842_1252_1_21060 k s B ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_6546 ec53842_1252_1_6075 (ec53842_1252_1_21059 k s B ec53842_1252_1_2813 ec53842_1252_1_6509 (nat_lit 100) (ec53842_1252_1_21050 k s B ec53842_1252_1_1295 ec53842_1252_1_2813 (ec53842_1252_1_13162 s) (ec53842_1252_1_21848 k s B))) (ec53842_1252_1_21083 k s B (nat_lit 70) (ec53842_1252_1_21900 k s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))

private theorem ec53842_1252_1_22677 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_9857 ec53842_1252_1_11082) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_9857 ec53842_1252_1_11082 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_9814 Bool.false (nat_lit 3) (ec53842_1252_1_21054 k s B (ec53842_1252_1_12166 s) (ec53842_1252_1_12324 s) ec53842_1252_1_7989 ec53842_1252_1_7326 (ec53842_1252_1_21050 k s B ec53842_1252_1_4669 (ec53842_1252_1_12166 s) (ec53842_1252_1_20792 k s B) (ec53842_1252_1_21621 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_2927 (ec53842_1252_1_12324 s) (ec53842_1252_1_20301 k s B) (ec53842_1252_1_21776 k s B)) (ec53842_1252_1_13137 s))) (ec53842_1252_1_21056 k s B ec53842_1252_1_9886 ec53842_1252_1_10078 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_9844 Bool.false (nat_lit 3) (ec53842_1252_1_21061 k s B (ec53842_1252_1_12526 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec53842_1252_1_12257 s)) ec53842_1252_1_7553 ec53842_1252_1_7829 (ec53842_1252_1_21050 k s B ec53842_1252_1_3666 (ec53842_1252_1_12526 s) (ec53842_1252_1_20610 k s B) (ec53842_1252_1_21733 k s B)) (ec53842_1252_1_21064 k s B (ec53842_1252_1_12257 s) ec53842_1252_1_7762 (nat_lit 100) (ec53842_1252_1_21045 k s B ec53842_1252_1_4094 (ec53842_1252_1_12257 s) (ec53842_1252_1_20688 k s B) (ec53842_1252_1_21699 k s B))) (ec53842_1252_1_12327 s ec53842_1252_1_536 (@Eq.refl Bool Bool.true)).2.2.1)) (ec53842_1252_1_21055 k s B ec53842_1252_1_10044 Bool.false (nat_lit 3) (ec53842_1252_1_21054 k s B (ec53842_1252_1_12135 s) (ec53842_1252_1_12166 s) ec53842_1252_1_8095 ec53842_1252_1_7993 (ec53842_1252_1_21050 k s B ec53842_1252_1_4735 (ec53842_1252_1_12135 s) (ec53842_1252_1_20828 k s B) (ec53842_1252_1_21595 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_4669 (ec53842_1252_1_12166 s) (ec53842_1252_1_20792 k s B) (ec53842_1252_1_21621 k s B)) (ec53842_1252_1_12061 s))))

private theorem ec53842_1252_1_22774 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_9145 ec53842_1252_1_9340) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_9145 ec53842_1252_1_9340 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_9096 Bool.false (nat_lit 74448895) (ec53842_1252_1_21054 k s B (ec53842_1252_1_12150 s) (ec53842_1252_1_12207 s) ec53842_1252_1_6312 ec53842_1252_1_6722 (ec53842_1252_1_21059 k s B (ec53842_1252_1_11878 s) ec53842_1252_1_6218 (nat_lit 10000) (ec53842_1252_1_21050 k s B ec53842_1252_1_374 (ec53842_1252_1_11878 s) ec53842_1252_1_3141 (ec53842_1252_1_21865 k s B))) (ec53842_1252_1_21045 k s B ec53842_1252_1_1882 (ec53842_1252_1_12207 s) (ec53842_1252_1_13894 s) (ec53842_1252_1_21828 k s B)) (ec53842_1252_1_12571 s))) (ec53842_1252_1_21055 k s B ec53842_1252_1_9291 Bool.false (nat_lit 74448895) (ec53842_1252_1_21054 k s B (ec53842_1252_1_12247 s) (ec53842_1252_1_12466 s) ec53842_1252_1_7019 ec53842_1252_1_6625 (ec53842_1252_1_21050 k s B ec53842_1252_1_2679 (ec53842_1252_1_12247 s) (ec53842_1252_1_19735 k s) (ec53842_1252_1_21796 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_1469 (ec53842_1252_1_12466 s) (ec53842_1252_1_13357 s) (ec53842_1252_1_21837 k s B)) (ec53842_1252_1_15419 s)))

private theorem ec53842_1252_1_22916 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_6296 ec53842_1252_1_10065) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_6296 ec53842_1252_1_10065 Bool.true Bool.true (ec53842_1252_1_21055 k s B ec53842_1252_1_6141 Bool.true (nat_lit 900031926162042874282006018852703433) (ec53842_1252_1_21060 k s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_5993 (ec53842_1252_1_21065 k s B) (ec53842_1252_1_21900 k s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_22618 k s B)

private theorem ec53842_1252_1_22989 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10599 ec53842_1252_1_11318) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_10599 ec53842_1252_1_11318 Bool.true Bool.false (ec53842_1252_1_22916 k s B)

private theorem ec53842_1252_1_23013 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10241 ec53842_1252_1_10731) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22460 ι ec_h0 C c S k genericMarker s B (ec53842_1252_1_21055 k s B ec53842_1252_1_10711 Bool.false (nat_lit 3) (ec53842_1252_1_21061 k s B (ec53842_1252_1_19880 s B) (ec53842_1252_1_19936 s B) ec53842_1252_1_7657 ec53842_1252_1_9946 (ec53842_1252_1_21050 k s B ec53842_1252_1_3922 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20647 k s B) (ec53842_1252_1_21719 k s B)) (ec53842_1252_1_21063 k s B (ec53842_1252_1_19811 s B) ec53842_1252_1_327 ec53842_1252_1_7856 ec53842_1252_1_7903 (ec53842_1252_1_21045 k s B ec53842_1252_1_4199 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20713 k s B) (ec53842_1252_1_21675 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_4400 ec53842_1252_1_327 (ec53842_1252_1_20772 k s B) (ec53842_1252_1_21648 k s B))) (ec53842_1252_1_20537 s B hB)))

private theorem ec53842_1252_1_23125 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11110 ec53842_1252_1_10762) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_11110 ec53842_1252_1_10762 Bool.false Bool.false (ec53842_1252_1_21056 k s B ec53842_1252_1_10318 ec53842_1252_1_9761 Bool.false Bool.false (ec53842_1252_1_21055 k s B ec53842_1252_1_10291 Bool.false (nat_lit 399) (ec53842_1252_1_21061 k s B (ec53842_1252_1_12121 s) (ec53842_1252_1_12128 s) ec53842_1252_1_8438 ec53842_1252_1_8485 (ec53842_1252_1_21050 k s B ec53842_1252_1_5477 (ec53842_1252_1_12121 s) (ec53842_1252_1_20970 k s B) (ec53842_1252_1_21432 k s B)) (ec53842_1252_1_21431 k s B) (ec53842_1252_1_12065 s))) (ec53842_1252_1_21055 k s B ec53842_1252_1_9725 Bool.false (nat_lit 3) (ec53842_1252_1_21061 k s B (ec53842_1252_1_12288 s) (ec53842_1252_1_11868 s) ec53842_1252_1_8346 ec53842_1252_1_6328 (ec53842_1252_1_21050 k s B ec53842_1252_1_5336 (ec53842_1252_1_12288 s) (ec53842_1252_1_20945 k s B) (ec53842_1252_1_21475 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_813 (ec53842_1252_1_11868 s) (ec53842_1252_1_12428 s) (ec53842_1252_1_21858 k s B)) (ec53842_1252_1_12054 s)))) (ec53842_1252_1_22774 k s B)

private theorem ec53842_1252_1_23207 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_9147 ec53842_1252_1_11241) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_9147 ec53842_1252_1_11241 Bool.false Bool.true (ec53842_1252_1_21055 k s B ec53842_1252_1_9093 Bool.false (nat_lit 744488959999) (ec53842_1252_1_21058 k s B (ec53842_1252_1_11895 k) (ec53842_1252_1_11878 s) ec53842_1252_1_6833 ec53842_1252_1_6268 (ec53842_1252_1_21050 k s B ec53842_1252_1_2163 (ec53842_1252_1_11895 k) (ec53842_1252_1_14181 s) (ec53842_1252_1_21819 k s B)) (ec53842_1252_1_21045 k s B ec53842_1252_1_374 (ec53842_1252_1_11878 s) ec53842_1252_1_3141 (ec53842_1252_1_21865 k s B)) (ec53842_1252_1_17683 ι ec_h0 C c S k genericMarker d s hs))) (ec53842_1252_1_23013 ι ec_h0 C c S k genericMarker s B hB)

private theorem ec53842_1252_1_23210 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11421 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11383 ec53842_1252_1_11421) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_11383 ec53842_1252_1_11421 Bool.true Bool.true (ec53842_1252_1_23207 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23283 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_10599 ec53842_1252_1_11318) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_22989 k s B (ec53842_1252_1_22677 k s B)

private theorem ec53842_1252_1_23286 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11572 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11476 ec53842_1252_1_11572) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_11476 ec53842_1252_1_11572 Bool.true Bool.false (ec53842_1252_1_23283 k s B)

private theorem ec53842_1252_1_23301 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11340 ec53842_1252_1_11410) (Bool.or Bool.false Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_22405 k s B (ec53842_1252_1_23125 k s B)

private theorem ec53842_1252_1_23452 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11476 ec53842_1252_1_11572) (Bool.or Bool.true Bool.false) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_23286 k s B (ec53842_1252_1_23301 k s B)

private theorem ec53842_1252_1_23479 :
    ∀ (k s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) ec53842_1252_1_11677 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add ec53842_1252_1_11647 ec53842_1252_1_11677) (Bool.or Bool.true Bool.true) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B ec53842_1252_1_11647 ec53842_1252_1_11677 Bool.true Bool.true (ec53842_1252_1_23452 k s B)

private theorem ec53842_1252_1_23573 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.false :=
  fun (k s : Nat) ↦ ec53842_1252_1_19713 k s

private theorem ec53842_1252_1_23578 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19726 k s

private theorem ec53842_1252_1_23579 :
    ∀ (k s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) Bool.true :=
  fun (k s : Nat) ↦ ec53842_1252_1_19750 k s

private theorem ec53842_1252_1_23580 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19748 k s

private theorem ec53842_1252_1_23581 :
    ∀ (k s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19747 k s

private theorem ec53842_1252_1_23582 :
    ∀ (k s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15002 k s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) ↦ ec53842_1252_1_19720 k s

private theorem ec53842_1252_1_23585 :
    ∀ (k s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15002 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19736 k s

private theorem ec53842_1252_1_23586 :
    ∀ (k s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) ec53842_1252_1_2625 (ec53842_1252_1_14723 s) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19717 k s

private theorem ec53842_1252_1_23587 :
    ∀ (k s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2944 ec53842_1252_1_9) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19740 k s

private theorem ec53842_1252_1_23588 :
    ∀ (k s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5270916573519783202004673083600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5270916573519783202004673083600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5270916573519783202004673083600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2944 d) :=
  fun (k s : Nat) ↦ ec53842_1252_1_19695 k s

private theorem ec53842_1252_1_23590 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5779 d) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21050 k s B

private theorem ec53842_1252_1_23591 :
    ∀ (k s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21055 k s B

private theorem ec53842_1252_1_23592 :
    ∀ (k s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21051 k s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21056 k s B

private theorem ec53842_1252_1_23593 :
    ∀ (k s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3600127704648171500445806374896543088) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3600127704648171500445806374896543088) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3600127704648171500445806374896543088) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5779 d) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21045 k s B

private theorem ec53842_1252_1_23594 :
    ∀ (k s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) ec53842_1252_1_3666 (ec53842_1252_1_20610 k s B) :=
  fun (k s : Nat) (B : Real) ↦ ec53842_1252_1_21749 k s B

private theorem ec53842_1252_1_23596 :
    ∀ (s : Nat) (B : Real), Not (ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_23577 s B) (ec53842_1252_1_23583 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_23583 s B) (ec53842_1252_1_23577 s B) h

private theorem ec53842_1252_1_23597 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 5270916573519783202004673083600) ec53842_1252_1_2944 (ec53842_1252_1_14964 k s) (Nat.add ec53842_1252_1_11127 ec53842_1252_1_11332) (ec53842_1252_1_23581 k s ec53842_1252_1_11127 ec53842_1252_1_11332 Bool.true Bool.true (ec53842_1252_1_23581 k s ec53842_1252_1_10023 ec53842_1252_1_10257 Bool.true Bool.true (ec53842_1252_1_23581 k s ec53842_1252_1_8801 ec53842_1252_1_6824 Bool.false Bool.true (ec53842_1252_1_23582 k s ec53842_1252_1_8714 Bool.false (nat_lit 99) (ec53842_1252_1_15046 k s (ec53842_1252_1_12411 s) (ec53842_1252_1_12397 s) ec53842_1252_1_4352 ec53842_1252_1_7269 (ec53842_1252_1_23588 k s ec53842_1252_1_2000 (ec53842_1252_1_12411 s) (ec53842_1252_1_14192 s) (ec53842_1252_1_16221 k s)) (ec53842_1252_1_15037 k s (ec53842_1252_1_12209 s) ec53842_1252_1_2992 ec53842_1252_1_4856 ec53842_1252_1_4448 (ec53842_1252_1_23578 k s ec53842_1252_1_2465 (ec53842_1252_1_12209 s) (ec53842_1252_1_14577 s) (ec53842_1252_1_23586 k s)) (ec53842_1252_1_15077 k s (nat_lit 2) (ec53842_1252_1_16329 k s))) (ec53842_1252_1_17848 ι ec_h0 C c S k genericMarker d s hs (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 3600127704648171500445806374896543088) ec53842_1252_1_5779 (ec53842_1252_1_21011 k s B) (Nat.add ec53842_1252_1_11647 ec53842_1252_1_11677) (ec53842_1252_1_12135 s) (ec53842_1252_1_12174 s) ec53842_1252_1_8099 (Nat.mul (nat_lit 4) ec53842_1252_1_6310) (ec53842_1252_1_21620 k s B) (ec53842_1252_1_21059 k s B (ec53842_1252_1_11868 s) ec53842_1252_1_6310 (nat_lit 4) (ec53842_1252_1_23590 k s B ec53842_1252_1_813 (ec53842_1252_1_11868 s) (ec53842_1252_1_12428 s) (ec53842_1252_1_21858 k s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_23479 k s B (ec53842_1252_1_23592 k s B ec53842_1252_1_11582 ec53842_1252_1_11614 Bool.true Bool.true (ec53842_1252_1_23210 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_22050 k s B (ec53842_1252_1_23592 k s B ec53842_1252_1_10614 ec53842_1252_1_9944 Bool.false Bool.false (ec53842_1252_1_23591 k s B ec53842_1252_1_10596 Bool.false (nat_lit 3) (ec53842_1252_1_21061 k s B (ec53842_1252_1_23576 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12526 s) (ec53842_1252_1_23589 s B)) ec53842_1252_1_7492 ec53842_1252_1_9781 (ec53842_1252_1_23590 k s B ec53842_1252_1_3526 (ec53842_1252_1_23576 s B) (ec53842_1252_1_23595 k s B) (ec53842_1252_1_23594 k s B)) (ec53842_1252_1_21063 k s B (ec53842_1252_1_12526 s) (ec53842_1252_1_23589 s B) ec53842_1252_1_7574 ec53842_1252_1_7653 (ec53842_1252_1_23593 k s B ec53842_1252_1_3666 (ec53842_1252_1_12526 s) (ec53842_1252_1_20610 k s B) (ec53842_1252_1_21733 k s B)) (ec53842_1252_1_23593 k s B ec53842_1252_1_3922 (ec53842_1252_1_23589 s B) (ec53842_1252_1_20647 k s B) (ec53842_1252_1_21719 k s B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_12275 s) (ec53842_1252_1_19775 s B)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_23577 s B) (ec53842_1252_1_23583 s B) ((ec53842_1252_1_20155 s B).1 (ec53842_1252_1_12063 s) (ec53842_1252_1_20016 s B)) (ec53842_1252_1_23596 s B h))))) (ec53842_1252_1_23591 k s B ec53842_1252_1_9904 Bool.false (nat_lit 3) (ec53842_1252_1_21058 k s B (ec53842_1252_1_23574 s B) (ec53842_1252_1_23575 s B) ec53842_1252_1_8124 ec53842_1252_1_7409 (ec53842_1252_1_23590 k s B ec53842_1252_1_4946 (ec53842_1252_1_23574 s B) (ec53842_1252_1_20862 k s B) (ec53842_1252_1_21576 k s B)) (ec53842_1252_1_23593 k s B ec53842_1252_1_3253 (ec53842_1252_1_23575 s B) (ec53842_1252_1_20392 k s B) (ec53842_1252_1_21763 k s B)) (ec53842_1252_1_20594 s B hB)))))) (ec53842_1252_1_23142_s841 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_23592 k s B ec53842_1252_1_11121 ec53842_1252_1_11003 Bool.true Bool.true (ec53842_1252_1_23592 k s B ec53842_1252_1_9612 ec53842_1252_1_10442 Bool.true Bool.true (ec53842_1252_1_23591 k s B ec53842_1252_1_9550 Bool.true (nat_lit 3) (ec53842_1252_1_21060 k s B (ec53842_1252_1_23584 s B) (ec53842_1252_1_23576 s B) ec53842_1252_1_7145 ec53842_1252_1_7511 (ec53842_1252_1_23590 k s B ec53842_1252_1_2840 (ec53842_1252_1_23584 s B) (ec53842_1252_1_19696 k s) (ec53842_1252_1_21782 k s B)) (ec53842_1252_1_23593 k s B ec53842_1252_1_3526 (ec53842_1252_1_23576 s B) (ec53842_1252_1_23595 k s B) (ec53842_1252_1_23594 k s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_23577 s B) (ec53842_1252_1_23583 s B) (ec53842_1252_1_23596 s B h) (ec53842_1252_1_20665 s B hB)))) (ec53842_1252_1_22109 k s B)) (ec53842_1252_1_22261_s841 ι ec_h0 C c S k genericMarker d s hs B))))))))) (ec53842_1252_1_23581 k s ec53842_1252_1_3980 ec53842_1252_1_4499 Bool.true Bool.false (ec53842_1252_1_23582 k s ec53842_1252_1_3711 Bool.true (nat_lit 1317729143379945799286783999789) (ec53842_1252_1_23579 k s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_3476 (ec53842_1252_1_23580 k s) (ec53842_1252_1_23587 k s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_1252_1_23582 k s ec53842_1252_1_4262 Bool.false (nat_lit 99) (ec53842_1252_1_23573 k s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_984 (nat_lit 0) ec53842_1252_1_4035 (ec53842_1252_1_23580 k s) (ec53842_1252_1_23578 k s ec53842_1252_1_1278 ec53842_1252_1_984 (ec53842_1252_1_13936 s) (ec53842_1252_1_16328 k s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false))))) (ec53842_1252_1_23581 k s ec53842_1252_1_6763 ec53842_1252_1_9222 Bool.true Bool.false (ec53842_1252_1_23582 k s ec53842_1252_1_6605 Bool.true (nat_lit 2) (ec53842_1252_1_23579 k s ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_4423 ec53842_1252_1_3738 (ec53842_1252_1_23585 k s ec53842_1252_1_2813 ec53842_1252_1_4192 (nat_lit 100) (ec53842_1252_1_23588 k s ec53842_1252_1_1457 ec53842_1252_1_2813 (ec53842_1252_1_14101 s) (ec53842_1252_1_16275 k s))) (ec53842_1252_1_15078 k s (nat_lit 70) (ec53842_1252_1_23587 k s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec53842_1252_1_23581 k s ec53842_1252_1_6288 ec53842_1252_1_7241 Bool.false Bool.false (ec53842_1252_1_23582 k s ec53842_1252_1_6128 Bool.false (nat_lit 99) (ec53842_1252_1_23573 k s (ec53842_1252_1_12203 s) (ec53842_1252_1_12082 s) ec53842_1252_1_4077 ec53842_1252_1_3168 (ec53842_1252_1_23585 k s (ec53842_1252_1_11878 s) ec53842_1252_1_3889 (nat_lit 11000) (ec53842_1252_1_23588 k s ec53842_1252_1_828 (ec53842_1252_1_11878 s) (ec53842_1252_1_13696 s) (ec53842_1252_1_16359 k s))) (ec53842_1252_1_23578 k s (nat_lit 1) (ec53842_1252_1_12082 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5270916573519783202004673083600)) (ec53842_1252_1_16432 k s)) (ec53842_1252_1_12579 s))) (ec53842_1252_1_23582 k s ec53842_1252_1_7016 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15002 k s) (ec53842_1252_1_12209 s) (ec53842_1252_1_12131 s) ec53842_1252_1_4740 ec53842_1252_1_3992 (ec53842_1252_1_23588 k s ec53842_1252_1_2465 (ec53842_1252_1_12209 s) (ec53842_1252_1_14577 s) (ec53842_1252_1_23586 k s)) (ec53842_1252_1_15033 k s (ec53842_1252_1_11878 s) ec53842_1252_1_3934 (nat_lit 100) (ec53842_1252_1_16390 k s)) (ec53842_1252_1_12580 s)))))) (ec53842_1252_1_18644 ι ec_h0 C c S k genericMarker d s hs)) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_23598_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Classical.byContradiction (ec53842_1252_1_19946 s B (ec53842_1252_1_20053 s B)) (ec53842_1252_1_23597 ι ec_h0 C c S k genericMarker d s hs B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23598_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23598_s841_oai
