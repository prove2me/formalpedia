-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11423_s841
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:33:37.629488+00:00
-- url     : https://prove2.me/submissions/2eb4e68e-5058-479d-b0fa-9a880eff2e5e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Definitions.hex_3c.hex_f0.Def_OAIQ841OZ015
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
import Theorems.hex_a2.hex_bb.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11394_s841
import Theorems.hex_fe.hex_e4.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11419_s841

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

theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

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

end Scale

theorem rpow_rules (b : Bool) (x y : ℝ) :
    (0 ≤ x → 0 ≤ x ^ y) ∧ (0 < x → 0 < x ^ y) ∧
    (0 ≤ x → L b (x ^ y) = y * L b x) ∧
    (0 ≤ y → y ≤ 0 → x ^ y = 1) ∧
    (0 ≤ x → x ≤ 0 → y < 0 → x ^ y = 0) ∧
    (0 ≤ x → x ≤ 0 → 0 < y → x ^ y = 0) := by
  refine ⟨fun h => Real.rpow_nonneg h _, fun h => Real.rpow_pos_of_pos h _, ?_,
    fun h k => by simp [le_antisymm k h],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne],
    fun h k l => by rw [le_antisymm k h, Real.zero_rpow l.ne']⟩
  intro h
  rcases h.eq_or_lt with h|h
  · by_cases e : y = 0
    · simp [e, L_eq]
    · simp [← h, Real.zero_rpow e, L_eq]
  · rw [L_eq, L_eq, Real.log_rpow h, mul_div_assoc]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

/-- The two here may be a defeq cast form. -/
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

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

private theorem ec53842_526_1_170 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_184 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_526_1_187 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_264 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec53842_526_1_273 :
    ∀ (x : @Subtype Nat ec53842_526_1_4), ec53842_526_1_4 (@Subtype.val Nat ec53842_526_1_4 x) :=
  @Subtype.prop Nat ec53842_526_1_4

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_320 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_526_1_234 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_526_1_234

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_324 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  ec53842_526_1_187 (nat_lit 0)

private theorem ec53842_526_1_337 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) y) :=
  ec53842_526_1_187 (nat_lit 64)

private theorem ec53842_526_1_355 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_526_1_202 (nat_lit 0)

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

private theorem ec53842_526_1_659 :
    ∀ (n : Nat), @Eq Real ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) → And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_526_1_520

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

private theorem ec53842_526_1_784 :
    @Eq Real ec53842_526_1_520 ec53842_526_1_520 :=
  @Eq.refl Real ec53842_526_1_520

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

private theorem ec53842_526_1_1078 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_882 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec53842_526_1_882

private theorem ec53842_526_1_1102 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 s ec53842_526_1_882 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec53842_526_1_882

private theorem ec53842_526_1_1126 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec53842_526_1_882

private theorem ec53842_526_1_1128 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec53842_526_1_882 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 20) ec53842_526_1_882

private theorem ec53842_526_1_1166 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec53842_526_1_882) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_882 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec53842_526_1_882

private theorem ec53842_526_1_1679 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576

private theorem ec53842_526_1_1820 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_563 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_526_1_259)

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_526_1_2396 :
    @LE.le Real Real.instLE ec53842_526_1_2272 ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2272

private theorem ec53842_526_1_2422 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 n x → @LT.lt Real Real.instLT ec53842_526_1_2272 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec53842_526_1_2272

private theorem ec53842_526_1_2430 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec53842_526_1_2272

private theorem ec53842_526_1_2435 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2436 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2272 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2272) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2272) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2272 (nat_lit 1048576)

private theorem ec53842_526_1_2441 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272

private theorem ec53842_526_1_2442 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n x → @LT.lt Real Real.instLT ec53842_526_1_2272 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2445 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_526_1_1696 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_526_1_2898 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_2272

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

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3152

private theorem ec53842_526_1_3538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_222 ec53842_526_1_3269 :=
  ec53842_526_1_412 ec53842_526_1_3269

private theorem ec53842_526_1_3562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3269

private theorem ec53842_526_1_3564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3269

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_526_1_2912

private theorem ec53842_526_1_3844 :
    @LE.le Real Real.instLE ec53842_526_1_515 ec53842_526_1_1576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

private theorem ec53842_526_1_3874 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_1696 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_2445

private theorem ec53842_526_1_3878 :
    @LE.le Real Real.instLE ec53842_526_1_1696 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_2445

private theorem ec53842_526_1_4492 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4251

private theorem ec53842_526_1_4493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4251

private theorem ec53842_526_1_4501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_369 ec53842_526_1_4251 :=
  ec53842_526_1_751 ec53842_526_1_4251

private theorem ec53842_526_1_4522 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 d t :=
  ec53842_526_1_595 ec53842_526_1_4251

private theorem ec53842_526_1_4534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_4515

private theorem ec53842_526_1_4537 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4515 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_4515

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5375 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_2272 :=
  (ec53842_526_1_2436 ec53842_526_1_1576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1

private theorem ec53842_526_1_5432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538

private theorem ec53842_526_1_5872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4522 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501

private theorem ec53842_526_1_6097 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4522 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6359 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (ec53842_526_1_367 ec53842_526_1_3269 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_526_1_3583) (ec53842_526_1_3564 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_3583 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_3583 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_526_1_3583 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_526_1_3583) (ec53842_526_1_3562 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_526_1_3583 ec53842_526_1_512 ec53842_526_1_2272 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_526_1_3583 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_3564 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432)) (ec53842_526_1_3562 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (ec53842_526_1_2436 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1)))

private theorem ec53842_526_1_6386 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 :=
  ec53842_526_1_637 ec53842_526_1_4251 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_2272 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_526_1_4515 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4493 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4492 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_526_1_4515 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_526_1_4515 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4537 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4534 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4492 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4493 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872) ec53842_526_1_3844)) (ec53842_526_1_4537 ec53842_526_1_1644 ec53842_526_1_2272 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4534 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4492 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872)) (ec53842_526_1_4493 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) ec53842_526_1_5375))

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6441 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Nat (nat_lit 25000) (instOfNatNat (nat_lit 25000))))) B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.LoopD.overhead_def s B

private theorem ec53842_526_1_6454 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_260)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_260) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_260

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6462 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).1

private theorem ec53842_526_1_6466 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).2

private theorem ec53842_526_1_6468 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_526_1_140 s)

private theorem ec53842_526_1_6481 :
    ∀ (s : Nat), ec53842_526_1_2804 s → ec53842_526_1_2804 s :=
  fun (s : Nat) ↦ @ec53842_526_1_262 ec53842_526_1_2804 ec53842_526_1_3147 s

private theorem ec53842_526_1_6484 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 2) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6494 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 3) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6499 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6462 s genericMarker).2

private theorem ec53842_526_1_6505 :
    ∀ (s : Nat), ec53842_526_1_2796 s → ec53842_526_1_2796 s :=
  fun (s : Nat) ↦ @ec53842_526_1_262 ec53842_526_1_2796 ec53842_526_1_3143 s

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6508 :
    ∀ (s : Nat), ec53842_526_1_2528 (ec53842_526_1_140 s) → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_2528 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6512 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_140 s) ec53842_526_1_6359

private theorem ec53842_526_1_6521 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4751 ec53842_526_1_4657) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6466 s genericMarker).1

private theorem ec53842_526_1_6525 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 2) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6527 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 3) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6532 :
    ∀ (s : Nat), ec53842_526_1_2545 (ec53842_526_1_140 s) → ec53842_526_1_2545 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_2545 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6547 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6456 s)).1

private theorem ec53842_526_1_6556 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6537 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6537 s)

private theorem ec53842_526_1_6559 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_526_1_6528 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6587 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6528 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6590 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s))) :=
  fun (s : Nat) ↦ ec53842_526_1_659 (ec53842_526_1_6456 s) ec53842_526_1_784

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6612 :
    ∀ (s : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6528 s)

private theorem ec53842_526_1_6613 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s))) :=
  fun (s : Nat) ↦ ec53842_526_1_659 (ec53842_526_1_6436 s) ec53842_526_1_784

private theorem ec53842_526_1_6618 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6605 s).2

private theorem ec53842_526_1_6621 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6590 s).2

private theorem ec53842_526_1_6623 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6537 s))) (ec53842_526_1_6537 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6556 s).2

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6640 :
    ∀ (s : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6528 s) c) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6528 s) ec53842_526_1_335

private theorem ec53842_526_1_6642 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 2) (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6645 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_526_1_251 p) (ec53842_526_1_6449 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_526_1_251 p) (ec53842_526_1_6449 s)

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6660 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 1) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6682 :
    ∀ (p : Nat.Primes), @Eq Real (ec53842_526_1_6580 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6580 p)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6689 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6522 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 1) (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6693 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6522 s) ec53842_526_1_6359

private theorem ec53842_526_1_6696 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 2) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6697 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6523 s) ec53842_526_1_6359

private theorem ec53842_526_1_6709 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6758 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6522 s)).2.1

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6811 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6824 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 1) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6831 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6838 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6647 s) ec53842_526_1_6359

private theorem ec53842_526_1_6839 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_526_1_6764 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6843 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 0) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6846 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6764 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6851 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6647 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6647 s) ec53842_526_1_543

private theorem ec53842_526_1_6858 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6747 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6747 s)

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6861 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 1) (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6865 :
    ∀ (s : Nat) (y : Real), @Eq Real (ec53842_526_1_6794 s) y → @Eq Real y (ec53842_526_1_6794 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6794 s)

private theorem ec53842_526_1_6867 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6563 s) → @LE.le Real Real.instLE (ec53842_526_1_6563 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_526_1_6563 s) B

private theorem ec53842_526_1_6869 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6726 s) ec53842_526_1_6359

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6876 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6647 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_526_1_6647 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_337 (ec53842_526_1_6647 s) ec53842_526_1_335

private theorem ec53842_526_1_6884 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6647 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2430 (nat_lit 0) (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6895 :
    ∀ (s : Nat) (y z : Real), @Eq Real (ec53842_526_1_6794 s) y → @Eq Real y z → @Eq Real (ec53842_526_1_6794 s) z :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_526_1_6794 s)

private theorem ec53842_526_1_6900 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6905 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_253 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6907 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.true (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6908 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_260 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_260) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_260 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6928 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6750 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_526_1_6750 s B)

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

private theorem ec53842_526_1_6957 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6647 s)).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6965 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6968 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_253)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6905 s).2.1

private theorem ec53842_526_1_6975 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 0) (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6984 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2898 (ec53842_526_1_6814 s) ec53842_526_1_6386

private theorem ec53842_526_1_6994 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 0) (ec53842_526_1_6866 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6866 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2422 (nat_lit 0) (ec53842_526_1_6866 s)

private theorem ec53842_526_1_7000 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_80 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7015 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6866 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6866 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2898 (ec53842_526_1_6866 s) ec53842_526_1_6386

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7049 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) (ec53842_526_1_6602 s)

private theorem ec53842_526_1_7051 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_239 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)

private theorem ec53842_526_1_7054 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6580 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6580 p) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6580 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6580 p) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6580 p) → @LE.le Real Real.instLE (ec53842_526_1_6580 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6516 s) → @LE.le Real Real.instLE (ec53842_526_1_6516 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6516 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6580 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6516 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)

private theorem ec53842_526_1_7057 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_199 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)

private theorem ec53842_526_1_7059 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_199 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)

private theorem ec53842_526_1_7062 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825848) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825848) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825848) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_239 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)

private theorem ec53842_526_1_7064 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_652 (ec53842_526_1_6990 s) :=
  fun (s : Nat) ↦ ec53842_526_1_792 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7066 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) ec53842_526_1_199 (ec53842_526_1_6860 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s)

private theorem ec53842_526_1_7067 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_915 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7069 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) ec53842_526_1_239 (ec53842_526_1_6845 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)

private theorem ec53842_526_1_7072 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_989 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7073 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_886 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7078 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_526_1_6602 s) ec53842_526_1_198 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_7079 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec53842_526_1_6602 s) (ec53842_526_1_6529 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec53842_526_1_6602 s) (ec53842_526_1_6529 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LE.le Real Real.instLE (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec53842_526_1_6602 s) (ec53842_526_1_6529 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec53842_526_1_6602 s) (ec53842_526_1_6529 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @Eq Real (@HPow.hPow Real Real Real (@instHPow Real Real Real.instPow) (ec53842_526_1_6602 s) (ec53842_526_1_6529 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.rpow_rules Bool.true (ec53842_526_1_6602 s) (ec53842_526_1_6529 s)).2

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7092 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_599 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

private theorem ec53842_526_1_7095 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7077 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7077 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7077 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7102 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_599 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

private theorem ec53842_526_1_7108 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7113 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7071 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7071 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7071 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7071 s)

private theorem ec53842_526_1_7121 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) ec53842_526_1_599 (ec53842_526_1_6911 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)

private theorem ec53842_526_1_7123 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7077 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7077 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7077 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7077 s)

private theorem ec53842_526_1_7126 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7077 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7077 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7077 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_7078 s).2.1

private theorem ec53842_526_1_7143 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_2545 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6532 s (ec53842_526_1_6481 s (ec53842_526_1_6499 s genericMarker).1)

private theorem ec53842_526_1_7146 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6508 s (ec53842_526_1_6505 s (ec53842_526_1_6521 s genericMarker).1)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7152 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7109 s)

private theorem ec53842_526_1_7154 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7109 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7161 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6794 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LT.lt Real Real.instLT (ec53842_526_1_6794 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6794 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6794 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6794 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LE.le Real Real.instLE (ec53842_526_1_6794 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6794 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6794 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6529 s) → @LE.le Real Real.instLE (ec53842_526_1_6529 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6794 s) → @LE.le Real Real.instLE (ec53842_526_1_6794 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6529 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6794 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6529 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6794 s)))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)

private theorem ec53842_526_1_7164 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7109 s)

private theorem ec53842_526_1_7166 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7109 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7109 s)

private theorem ec53842_526_1_7167 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6557 s p B)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_526_1_80 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7169 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7109 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7109 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7109 s)

private theorem ec53842_526_1_7179 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6480 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5000))).1

private theorem ec53842_526_1_7185 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558134685700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558134685700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_304 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)

private theorem ec53842_526_1_7193 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7201 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558134685700) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558134685700) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558134685700) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_304 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)

private theorem ec53842_526_1_7212 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) ec53842_526_1_304 (ec53842_526_1_7058 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s)

private theorem ec53842_526_1_7214 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_7153 s p)).1

private theorem ec53842_526_1_7216 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6444 p)) :=
  fun (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.true ec53842_526_1_1576 (ec53842_526_1_6444 p) (ec53842_526_1_6872 p) ec53842_526_1_6338

private theorem ec53842_526_1_7230 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

private theorem ec53842_526_1_7244 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7190 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7190 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7190 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7190 s)

private theorem ec53842_526_1_7245 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) ec53842_526_1_618 (ec53842_526_1_7135 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

private theorem ec53842_526_1_7246 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_618 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7256 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7257 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388872) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388872) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388872) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_618 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)

private theorem ec53842_526_1_7269 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7215 s)

private theorem ec53842_526_1_7270 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7215 s)

private theorem ec53842_526_1_7282 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7215 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7215 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7215 s)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7298 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7215 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7215 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7215 s)

private theorem ec53842_526_1_7301 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)

private theorem ec53842_526_1_7327 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6484 s (ec53842_526_1_7143 s genericMarker)

private theorem ec53842_526_1_7330 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6484 s (ec53842_526_1_6532 s (ec53842_526_1_6481 s (ec53842_526_1_6521 s genericMarker).2))

private theorem ec53842_526_1_7331 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6525 s (ec53842_526_1_7146 s genericMarker)

private theorem ec53842_526_1_7338 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) ec53842_526_1_481 (ec53842_526_1_7194 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

private theorem ec53842_526_1_7342 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_481 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

private theorem ec53842_526_1_7345 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_481 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

private theorem ec53842_526_1_7348 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7375 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).1 (ec53842_526_1_6556 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7379 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7340 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7340 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7340 s)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7388 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6647 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6866 s) ec53842_526_1_2431) → @LT.lt Real Real.instLT ec53842_526_1_2431 (ec53842_526_1_6866 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6647 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6647 s) ec53842_526_1_543) (ec53842_526_1_6866 s) ec53842_526_1_2431

private theorem ec53842_526_1_7406 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7416 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_464 (ec53842_526_1_7377 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7417 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) ec53842_526_1_467 (ec53842_526_1_7315 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

private theorem ec53842_526_1_7425 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7428 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_467 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

private theorem ec53842_526_1_7436 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7377 s)

private theorem ec53842_526_1_7438 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

private theorem ec53842_526_1_7439 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862728) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862728) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522136862728) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_467 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s)

private theorem ec53842_526_1_7442 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_394 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

private theorem ec53842_526_1_7449 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) ec53842_526_1_2402 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) ec53842_526_1_1376 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add ec53842_526_1_2402 ec53842_526_1_1376) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7269 s ec53842_526_1_2402 ec53842_526_1_1376 Bool.true Bool.true

private theorem ec53842_526_1_7453 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) ec53842_526_1_402 (ec53842_526_1_7360 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

private theorem ec53842_526_1_7455 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_394 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

private theorem ec53842_526_1_7457 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_402 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

private theorem ec53842_526_1_7458 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7463 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7465 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7419 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7419 s)

private theorem ec53842_526_1_7467 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) ec53842_526_1_394 (ec53842_526_1_7355 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

private theorem ec53842_526_1_7468 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

private theorem ec53842_526_1_7469 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83886120004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83886120004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83886120004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_402 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s)

private theorem ec53842_526_1_7470 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36028522141319172) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)

private theorem ec53842_526_1_7475 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6512 s (ec53842_526_1_6527 s (ec53842_526_1_7143 s genericMarker))

private theorem ec53842_526_1_7482 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7446 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7446 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7446 s)

private theorem ec53842_526_1_7485 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7440 s)

private theorem ec53842_526_1_7491 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7440 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7440 s)

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7516 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6522 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6642 s (ec53842_526_1_7330 s genericMarker)

private theorem ec53842_526_1_7520 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6689 s (ec53842_526_1_7327 s genericMarker)

private theorem ec53842_526_1_7522 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6689 s (ec53842_526_1_7330 s genericMarker)

private theorem ec53842_526_1_7529 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6660 s (ec53842_526_1_7331 s genericMarker)

private theorem ec53842_526_1_7531 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) ec53842_526_1_335 ec53842_526_1_683 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_683) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7440 s) ec53842_526_1_335 ec53842_526_1_683

private theorem ec53842_526_1_7532 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_882 d) :=
  fun (s : Nat) ↦ ec53842_526_1_1078 (ec53842_526_1_7513 s)

private theorem ec53842_526_1_7534 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) ec53842_526_1_882 (ec53842_526_1_7513 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1102 (ec53842_526_1_7513 s)

private theorem ec53842_526_1_7536 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_1126 (ec53842_526_1_7513 s)

private theorem ec53842_526_1_7541 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_882 d) :=
  fun (s : Nat) ↦ ec53842_526_1_1166 (ec53842_526_1_7513 s)

private theorem ec53842_526_1_7548 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_376 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

private theorem ec53842_526_1_7551 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7537 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7537 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7537 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7537 s)

private theorem ec53842_526_1_7555 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

private theorem ec53842_526_1_7556 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7537 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7537 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7537 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7537 s)

private theorem ec53842_526_1_7558 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 549756076036) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_376 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

private theorem ec53842_526_1_7561 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) ec53842_526_1_376 (ec53842_526_1_7490 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)

private theorem ec53842_526_1_7572 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7553 s)

private theorem ec53842_526_1_7575 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7553 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7553 s)

private theorem ec53842_526_1_7583 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_486 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

private theorem ec53842_526_1_7585 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

private theorem ec53842_526_1_7594 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) ec53842_526_1_486 (ec53842_526_1_7544 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

private theorem ec53842_526_1_7595 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5497558139142148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5497558139142148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5497558139142148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_486 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)

private theorem ec53842_526_1_7614 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7588 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7588 s)

private theorem ec53842_526_1_7615 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) ec53842_526_1_335 ec53842_526_1_679 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7553 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_679) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7553 s) ec53842_526_1_335 ec53842_526_1_679

private theorem ec53842_526_1_7617 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7588 s)

private theorem ec53842_526_1_7618 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) ec53842_526_1_142 ec53842_526_1_824 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) ec53842_526_1_142 (ec53842_526_1_6529 s) ec53842_526_1_824 (ec53842_526_1_7069 s)

private theorem ec53842_526_1_7619 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) ec53842_526_1_55 ec53842_526_1_894 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) ec53842_526_1_55 (ec53842_526_1_6529 s) ec53842_526_1_894 (ec53842_526_1_7066 s)

private theorem ec53842_526_1_7634 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) ec53842_526_1_335 ec53842_526_1_727 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7588 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_727) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7588 s) ec53842_526_1_335 ec53842_526_1_727

private theorem ec53842_526_1_7658 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7049 s (ec53842_526_1_6590 s).1 (ec53842_526_1_7193 s)

private theorem ec53842_526_1_7661 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) ec53842_526_1_388 ec53842_526_1_3520 :=
  fun (s : Nat) ↦ ec53842_526_1_7108 s ec53842_526_1_388 (ec53842_526_1_6577 s) ec53842_526_1_3520 (ec53842_526_1_7121 s)

private theorem ec53842_526_1_7663 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) → @LE.le Real Real.instLE (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7667 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6563 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6563 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6867 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7375 s B hB)

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7672 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6501 s ec53842_526_1_198) (ec53842_526_1_6639 s ec53842_526_1_198) :=
  fun (s : Nat) ↦ @ec53842_526_1_42 (ec53842_526_1_6501 s) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6457 s) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7000 s)) ec53842_526_1_198

private theorem ec53842_526_1_7676 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) → @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p)

private theorem ec53842_526_1_7723 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) ec53842_526_1_43 ec53842_526_1_990 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) ec53842_526_1_43 (ec53842_526_1_6794 s) ec53842_526_1_990 (ec53842_526_1_7212 s)

private theorem ec53842_526_1_7736 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

private theorem ec53842_526_1_7737 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_853 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

private theorem ec53842_526_1_7738 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24173680689014124978735173160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24173680689014124978735173160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24173680689014124978735173160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_853 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

private theorem ec53842_526_1_7739 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

private theorem ec53842_526_1_7741 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) ec53842_526_1_853 (ec53842_526_1_7700 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)

private theorem ec53842_526_1_7744 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_833 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

private theorem ec53842_526_1_7751 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178516392292583495434360008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178516392292583495434360008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178516392292583495434360008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_833 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

private theorem ec53842_526_1_7752 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) ec53842_526_1_833 (ec53842_526_1_7706 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)

private theorem ec53842_526_1_7754 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6838 s (ec53842_526_1_6861 s (ec53842_526_1_7522 s genericMarker))

private theorem ec53842_526_1_7760 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7748 s)

private theorem ec53842_526_1_7761 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7748 s)

private theorem ec53842_526_1_7765 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7732 s)

private theorem ec53842_526_1_7766 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7732 s)

private theorem ec53842_526_1_7768 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7732 s)

private theorem ec53842_526_1_7769 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7748 s)

private theorem ec53842_526_1_7771 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7748 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7748 s)

private theorem ec53842_526_1_7773 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7732 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7732 s)

private theorem ec53842_526_1_7776 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7732 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7732 s)

private theorem ec53842_526_1_7777 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7748 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7748 s)

private theorem ec53842_526_1_7784 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) ec53842_526_1_371 ec53842_526_1_3529 :=
  fun (s : Nat) ↦ ec53842_526_1_7230 s ec53842_526_1_371 (ec53842_526_1_6866 s) ec53842_526_1_3529 (ec53842_526_1_7245 s)

private theorem ec53842_526_1_7806 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_6693 s (ec53842_526_1_6642 s (ec53842_526_1_7327 s genericMarker))))

private theorem ec53842_526_1_7807 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_6693 s (ec53842_526_1_7516 s genericMarker)))

private theorem ec53842_526_1_7835 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_239 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7062 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825848)) (ec53842_526_1_7618 s)

private theorem ec53842_526_1_7840 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_7219 s p) (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7871 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) ec53842_526_1_301 ec53842_526_1_1822 :=
  fun (s : Nat) ↦ ec53842_526_1_7108 s ec53842_526_1_301 ec53842_526_1_1696 ec53842_526_1_1822 (ec53842_526_1_7661 s)

private theorem ec53842_526_1_7872 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) ec53842_526_1_275 (ec53842_526_1_6853 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7348 s ec53842_526_1_275 (ec53842_526_1_6433 s) (ec53842_526_1_6853 s) (ec53842_526_1_7338 s)

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7917 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_1126 (ec53842_526_1_7911 s)

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7922 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_882 d) :=
  fun (s : Nat) ↦ ec53842_526_1_1166 (ec53842_526_1_7911 s)

private theorem ec53842_526_1_7924 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) ec53842_526_1_882 (ec53842_526_1_7911 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1102 (ec53842_526_1_7911 s)

private theorem ec53842_526_1_7928 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_882 d) :=
  fun (s : Nat) ↦ ec53842_526_1_1078 (ec53842_526_1_7911 s)

private theorem ec53842_526_1_7930 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7927 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7927 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7927 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7927 s)

private theorem ec53842_526_1_7933 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7927 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7927 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7927 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7927 s)

private theorem ec53842_526_1_7935 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6866 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7015 s (ec53842_526_1_6994 s (ec53842_526_1_6884 s (ec53842_526_1_7522 s genericMarker)))

private theorem ec53842_526_1_7941 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) ec53842_526_1_249 (ec53842_526_1_6886 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7438 s ec53842_526_1_249 (ec53842_526_1_6577 s) (ec53842_526_1_6886 s) (ec53842_526_1_7417 s)

private theorem ec53842_526_1_7958 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) ec53842_526_1_252 (ec53842_526_1_6847 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7470 s ec53842_526_1_252 (ec53842_526_1_6647 s) (ec53842_526_1_6847 s) (ec53842_526_1_7467 s)

private theorem ec53842_526_1_7959 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) ec53842_526_1_215 (ec53842_526_1_6973 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7468 s ec53842_526_1_215 (ec53842_526_1_6522 s) (ec53842_526_1_6973 s) (ec53842_526_1_7453 s)

private theorem ec53842_526_1_7962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_186 (ec53842_526_1_7303 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_7966 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s)

private theorem ec53842_526_1_7992 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) ec53842_526_1_281 ec53842_526_1_1855 :=
  fun (s : Nat) ↦ ec53842_526_1_7230 s ec53842_526_1_281 ec53842_526_1_1696 ec53842_526_1_1855 (ec53842_526_1_7784 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8028 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_1347 (ec53842_526_1_7994 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

private theorem ec53842_526_1_8030 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1347 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

private theorem ec53842_526_1_8032 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

private theorem ec53842_526_1_8035 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) ec53842_526_1_135 ec53842_526_1_825 :=
  fun (s : Nat) ↦ ec53842_526_1_7108 s ec53842_526_1_135 ec53842_526_1_496 ec53842_526_1_825 (ec53842_526_1_7871 s)

private theorem ec53842_526_1_8040 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1347 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)

private theorem ec53842_526_1_8044 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8033 s B)

private theorem ec53842_526_1_8045 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8033 s B)

private theorem ec53842_526_1_8047 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8033 s B)

private theorem ec53842_526_1_8100 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) ec53842_526_1_310 (ec53842_526_1_6999 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7555 s ec53842_526_1_310 (ec53842_526_1_6866 s) (ec53842_526_1_6999 s) (ec53842_526_1_7561 s)

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8130 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6580 p) (ec53842_526_1_6516 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ (ec53842_526_1_7054 s p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1696 (ec53842_526_1_6580 p) (ec53842_526_1_533 ec53842_526_1_1696 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 ec53842_526_1_3874) (ec53842_526_1_7216 p)) ((ec53842_526_1_6908 s).1 (ec53842_526_1_7475 s genericMarker))

private theorem ec53842_526_1_8137 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) ec53842_526_1_590 (ec53842_526_1_7472 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7536 s ec53842_526_1_590 ec53842_526_1_563 (ec53842_526_1_7472 s) (ec53842_526_1_7534 s)

private theorem ec53842_526_1_8146 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) ec53842_526_1_78 ec53842_526_1_813 :=
  fun (s : Nat) ↦ ec53842_526_1_7348 s ec53842_526_1_78 (ec53842_526_1_6529 s) ec53842_526_1_813 (ec53842_526_1_7872 s)

private theorem ec53842_526_1_8178 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) ec53842_526_1_276 (ec53842_526_1_7047 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7585 s ec53842_526_1_276 (ec53842_526_1_6918 s) (ec53842_526_1_7047 s) (ec53842_526_1_7594 s)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8192 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) ec53842_526_1_98 ec53842_526_1_998 :=
  fun (s : Nat) ↦ ec53842_526_1_7230 s ec53842_526_1_98 ec53842_526_1_496 ec53842_526_1_998 (ec53842_526_1_7992 s)

private theorem ec53842_526_1_8211 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_599 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7092 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862984)) (ec53842_526_1_8035 s)

private theorem ec53842_526_1_8217 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) ec53842_526_1_151 ec53842_526_1_904 :=
  fun (s : Nat) ↦ ec53842_526_1_7438 s ec53842_526_1_151 (ec53842_526_1_6522 s) ec53842_526_1_904 (ec53842_526_1_7941 s)

private theorem ec53842_526_1_8244 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) ec53842_526_1_17 ec53842_526_1_842 :=
  fun (s : Nat) ↦ ec53842_526_1_7470 s ec53842_526_1_17 (ec53842_526_1_6522 s) ec53842_526_1_842 (ec53842_526_1_7958 s)

private theorem ec53842_526_1_8252 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) ec53842_526_1_107 ec53842_526_1_1027 :=
  fun (s : Nat) ↦ ec53842_526_1_7468 s ec53842_526_1_107 (ec53842_526_1_6675 s) ec53842_526_1_1027 (ec53842_526_1_7959 s)

private theorem ec53842_526_1_8337 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_481 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7345 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392)) (ec53842_526_1_8146 s)

private theorem ec53842_526_1_8340 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7425 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8360 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s) ec53842_526_1_94 (ec53842_526_1_6983 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7406 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)

private theorem ec53842_526_1_8372 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

private theorem ec53842_526_1_8374 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1732 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

private theorem ec53842_526_1_8383 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1732 (ec53842_526_1_8325 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

private theorem ec53842_526_1_8389 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19342813113834066796347432032) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19342813113834066796347432032) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19342813113834066796347432032) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1732 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)

private theorem ec53842_526_1_8392 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8394 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8396 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8397 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8398 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8399 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8400 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8401 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8402 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8386 s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8386 s)

private theorem ec53842_526_1_8405 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_618 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7257 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_526_1_8192 s)

private theorem ec53842_526_1_8474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) ec53842_526_1_99 ec53842_526_1_967 :=
  fun (s : Nat) ↦ ec53842_526_1_7555 s ec53842_526_1_99 (ec53842_526_1_6647 s) ec53842_526_1_967 (ec53842_526_1_8100 s)

private theorem ec53842_526_1_8499 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1760 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

private theorem ec53842_526_1_8504 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1760 (ec53842_526_1_8448 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

private theorem ec53842_526_1_8507 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1760 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

private theorem ec53842_526_1_8511 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166990868560060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166990868560060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166990868560060) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)

private theorem ec53842_526_1_8514 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8515 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8517 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8518 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8521 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8524 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8525 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8530 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8535 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8502 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8502 s p)

private theorem ec53842_526_1_8550 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_394 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7455 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec53842_526_1_8244 s)

private theorem ec53842_526_1_8556 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) ec53842_526_1_145 ec53842_526_1_858 :=
  fun (s : Nat) ↦ ec53842_526_1_7585 s ec53842_526_1_145 (ec53842_526_1_6794 s) ec53842_526_1_858 (ec53842_526_1_8178 s)

private theorem ec53842_526_1_8557 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) ec53842_526_1_620 (ec53842_526_1_7600 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7736 s ec53842_526_1_620 (ec53842_526_1_6647 s) (ec53842_526_1_7600 s) (ec53842_526_1_7741 s)

private theorem ec53842_526_1_8559 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) ec53842_526_1_740 (ec53842_526_1_7593 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7739 s ec53842_526_1_740 (ec53842_526_1_6726 s) (ec53842_526_1_7593 s) (ec53842_526_1_7752 s)

private theorem ec53842_526_1_8565 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) ec53842_526_1_487 (ec53842_526_1_7203 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7536 s ec53842_526_1_487 (ec53842_526_1_6607 s) (ec53842_526_1_7203 s) (ec53842_526_1_8137 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_526_1_8594 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7377 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7436 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)

private theorem ec53842_526_1_8613 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6794 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6794 s) (ec53842_526_1_6480 s) (ec53842_526_1_6895 s (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6469 s) (ec53842_526_1_6794 s) (ec53842_526_1_6865 s (ec53842_526_1_6469 s) (ec53842_526_1_6895 s (ec53842_526_1_6707 s) (ec53842_526_1_6469 s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_526_1_6707 s) (ec53842_526_1_6794 s) (ec53842_526_1_6865 s (ec53842_526_1_6707 s) (ec53842_526_1_7256 s))) (ec53842_526_1_6621 s)))) (ec53842_526_1_6437 s))

private theorem ec53842_526_1_8623 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_376 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7558 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec53842_526_1_8474 s)

private theorem ec53842_526_1_8654 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_486 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7595 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558139142148)) (ec53842_526_1_8556 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8666 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) ec53842_526_1_590 (ec53842_526_1_7832 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7917 s ec53842_526_1_590 (ec53842_526_1_6493 s) (ec53842_526_1_7832 s) (ec53842_526_1_7924 s)

private theorem ec53842_526_1_8671 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) ec53842_526_1_224 (ec53842_526_1_6667 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7536 s ec53842_526_1_224 (ec53842_526_1_6747 s) (ec53842_526_1_6667 s) (ec53842_526_1_8565 s)

private theorem ec53842_526_1_8677 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.mul (Nat.succ (nat_lit 2097087)) ec53842_526_1_1180) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7270 s ec53842_526_1_1180 Bool.true (nat_lit 2097087) (ec53842_526_1_7282 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7215 s)) (ec53842_526_1_8405 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_526_1_8727 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) ec53842_526_1_393 (ec53842_526_1_7437 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7736 s ec53842_526_1_393 (ec53842_526_1_6522 s) (ec53842_526_1_7437 s) (ec53842_526_1_8557 s)

private theorem ec53842_526_1_8728 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) ec53842_526_1_415 (ec53842_526_1_7426 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7739 s ec53842_526_1_415 (ec53842_526_1_6523 s) (ec53842_526_1_7426 s) (ec53842_526_1_8559 s)

private theorem ec53842_526_1_8731 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_853 ec53842_526_1_393) :=
  fun (s : Nat) ↦ ec53842_526_1_7737 s ec53842_526_1_393 (ec53842_526_1_6522 s) (ec53842_526_1_7437 s) (ec53842_526_1_8557 s)

private theorem ec53842_526_1_8735 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_833 ec53842_526_1_415) :=
  fun (s : Nat) ↦ ec53842_526_1_7744 s ec53842_526_1_415 (ec53842_526_1_6523 s) (ec53842_526_1_7426 s) (ec53842_526_1_8559 s)

private theorem ec53842_526_1_8743 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) ec53842_526_1_114 ec53842_526_1_849 :=
  fun (s : Nat) ↦ ec53842_526_1_7536 s ec53842_526_1_114 (ec53842_526_1_6526 s) ec53842_526_1_849 (ec53842_526_1_8671 s)

private theorem ec53842_526_1_8745 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_1152 (ec53842_526_1_7939 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_1152 (ec53842_526_1_6537 s) (ec53842_526_1_7939 s B) (ec53842_526_1_8028 s B)

private theorem ec53842_526_1_8749 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6866 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add ec53842_526_1_1104 ec53842_526_1_1387) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7282 s ec53842_526_1_537 (ec53842_526_1_6866 s) ec53842_526_1_1104 ec53842_526_1_1387 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7215 s) ec53842_526_1_335 ec53842_526_1_1023 (nat_lit 2097152) (ec53842_526_1_7246 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8388872)) (ec53842_526_1_8192 s))) (ec53842_526_1_7257 s ec53842_526_1_371 (ec53842_526_1_6866 s) ec53842_526_1_3529 (ec53842_526_1_7245 s))

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8869 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2987 (ec53842_526_1_8865 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

private theorem ec53842_526_1_8872 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2987 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

private theorem ec53842_526_1_8874 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2987 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

private theorem ec53842_526_1_8879 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)

private theorem ec53842_526_1_8883 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8886 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8889 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8890 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8894 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8895 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8896 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8898 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_8871 s p)

private theorem ec53842_526_1_8905 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) ec53842_526_1_296 (ec53842_526_1_7001 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7739 s ec53842_526_1_296 (ec53842_526_1_6717 s) (ec53842_526_1_7001 s) (ec53842_526_1_8728 s)

private theorem ec53842_526_1_8906 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) ec53842_526_1_309 (ec53842_526_1_7027 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7736 s ec53842_526_1_309 (ec53842_526_1_6683 s) (ec53842_526_1_7027 s) (ec53842_526_1_8727 s)

private theorem ec53842_526_1_8908 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6979 s p) (ec53842_526_1_6969 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6580 p) (ec53842_526_1_6528 s) (ec53842_526_1_6516 s) (ec53842_526_1_6979 s p) (ec53842_526_1_6969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6662 p (ec53842_526_1_6528 s)) (ec53842_526_1_6979 s p) (ec53842_526_1_7117 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6580 p) (ec53842_526_1_6528 s) (ec53842_526_1_6751 p) (ec53842_526_1_6671 s) (ec53842_526_1_7117 s p) (ec53842_526_1_6682 p) (ec53842_526_1_6587 s) (ec53842_526_1_6612 s (ec53842_526_1_6751 p) ec53842_526_1_335 (ec53842_526_1_6751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6751 p)))) (ec53842_526_1_6559 s (ec53842_526_1_6580 p) (ec53842_526_1_6671 s) (ec53842_526_1_6751 p) (ec53842_526_1_7117 s p) (ec53842_526_1_6587 s) (ec53842_526_1_6682 p) (ec53842_526_1_6640 s (ec53842_526_1_6751 p) (ec53842_526_1_6751 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6751 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6969 s p)) (ec53842_526_1_6454 s)

private theorem ec53842_526_1_8915 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) ec53842_526_1_487 (ec53842_526_1_7710 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7917 s ec53842_526_1_487 (ec53842_526_1_6681 s) (ec53842_526_1_7710 s) (ec53842_526_1_8666 s)

private theorem ec53842_526_1_8921 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s)) (Nat.add ec53842_526_1_3276 ec53842_526_1_3356) Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2431 (ec53842_526_1_6866 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8388872) ec53842_526_1_618 (ec53842_526_1_7135 s) (Nat.add ec53842_526_1_3276 ec53842_526_1_3356) ec53842_526_1_2431 (ec53842_526_1_6866 s) (Nat.add ec53842_526_1_1091 ec53842_526_1_1496) (ec53842_526_1_774 ec53842_526_1_371) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7215 s) ec53842_526_1_496 ec53842_526_1_1812 ec53842_526_1_1091 ec53842_526_1_1496 (ec53842_526_1_7257 s ec53842_526_1_98 ec53842_526_1_496 ec53842_526_1_998 (ec53842_526_1_7992 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7215 s) ec53842_526_1_1696 ec53842_526_1_1335 (nat_lit 64) (ec53842_526_1_7257 s ec53842_526_1_281 ec53842_526_1_1696 ec53842_526_1_1855 (ec53842_526_1_7784 s)))) (ec53842_526_1_7246 s ec53842_526_1_371 (ec53842_526_1_6866 s) ec53842_526_1_3529 (ec53842_526_1_7245 s)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8960 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) ec53842_526_1_128 ec53842_526_1_932 :=
  fun (s : Nat) ↦ ec53842_526_1_7736 s ec53842_526_1_128 (ec53842_526_1_6734 s) ec53842_526_1_932 (ec53842_526_1_8906 s)

private theorem ec53842_526_1_8961 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) ec53842_526_1_85 ec53842_526_1_1022 :=
  fun (s : Nat) ↦ ec53842_526_1_7739 s ec53842_526_1_85 (ec53842_526_1_6650 s) ec53842_526_1_1022 (ec53842_526_1_8905 s)

private theorem ec53842_526_1_8963 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1614 (ec53842_526_1_8243 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_1614 (ec53842_526_1_6647 s) (ec53842_526_1_8243 s) (ec53842_526_1_8383 s)

private theorem ec53842_526_1_9009 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_830 (ec53842_526_1_7852 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_830 (ec53842_526_1_6502 s) (ec53842_526_1_7852 s B) (ec53842_526_1_8745 s B)

private theorem ec53842_526_1_9013 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1624 (ec53842_526_1_8317 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_1624 (ec53842_526_1_6698 s) (ec53842_526_1_8317 s p) (ec53842_526_1_8504 s p)

private theorem ec53842_526_1_9026 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_833 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7744 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583495434360008)) (ec53842_526_1_8961 s)

private theorem ec53842_526_1_9027 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_853 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7737 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24173680689014124978735173160)) (ec53842_526_1_8960 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9034 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) ec53842_526_1_224 (ec53842_526_1_7620 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7917 s ec53842_526_1_224 (ec53842_526_1_6755 s) (ec53842_526_1_7620 s) (ec53842_526_1_8915 s)

private theorem ec53842_526_1_9036 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6825 s (ec53842_526_1_6764 s p)) (ec53842_526_1_7219 s p) (ec53842_526_1_7344 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6747 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6914 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7344 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6914 s) ec53842_526_1_335 (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6914 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_6747 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6914 s) (ec53842_526_1_7344 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6858 s) (ec53842_526_1_6954 s p (ec53842_526_1_6914 s) (ec53842_526_1_6914 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6914 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_7247 s p)) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_9042 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7419 s) (Nat.add ec53842_526_1_1870 ec53842_526_1_689) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7419 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1870 ec53842_526_1_689 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_7419 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_877 ec53842_526_1_1200 (ec53842_526_1_7436 s ec53842_526_1_94 (ec53842_526_1_6607 s) (ec53842_526_1_6983 s) (ec53842_526_1_7962 s)) (ec53842_526_1_7436 s ec53842_526_1_186 ec53842_526_1_563 (ec53842_526_1_7303 s) (ec53842_526_1_7416 s))) (ec53842_526_1_7425 s (nat_lit 1) (ec53842_526_1_6747 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8360 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_9045 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) ec53842_526_1_3356 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7215 s) (Nat.add ec53842_526_1_3276 ec53842_526_1_3356) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7269 s ec53842_526_1_3276 ec53842_526_1_3356 Bool.false Bool.true (ec53842_526_1_7269 s ec53842_526_1_1296 ec53842_526_1_2286 Bool.false Bool.false (ec53842_526_1_7298 s ec53842_526_1_496 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1182 (nat_lit 0) (ec53842_526_1_7246 s ec53842_526_1_98 ec53842_526_1_496 ec53842_526_1_998 (ec53842_526_1_7992 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7215 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_526_1_496 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_526_1_7270 s ec53842_526_1_2012 Bool.false (nat_lit 63) (ec53842_526_1_7298 s ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_1268 ec53842_526_1_1008 (ec53842_526_1_7246 s ec53842_526_1_281 ec53842_526_1_1696 ec53842_526_1_1855 (ec53842_526_1_7784 s)) (ec53842_526_1_8405 s) ec53842_526_1_3878)))

private theorem ec53842_526_1_9052 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_7247 s p) (ec53842_526_1_7219 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p)

private theorem ec53842_526_1_9063 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_703 (ec53842_526_1_7696 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_703 (ec53842_526_1_6760 s) (ec53842_526_1_7696 s B) (ec53842_526_1_9009 s B)

private theorem ec53842_526_1_9067 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7911 s) ec53842_526_1_114 (ec53842_526_1_7227 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7917 s ec53842_526_1_114 (ec53842_526_1_7116 s) (ec53842_526_1_7227 s) (ec53842_526_1_9034 s)

private theorem ec53842_526_1_9109 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1574 (ec53842_526_1_8185 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_1574 (ec53842_526_1_6522 s) (ec53842_526_1_8185 s) (ec53842_526_1_8963 s)

private theorem ec53842_526_1_9110 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1732 ec53842_526_1_1574) :=
  fun (s : Nat) ↦ ec53842_526_1_8374 s ec53842_526_1_1574 (ec53842_526_1_6522 s) (ec53842_526_1_8185 s) (ec53842_526_1_8963 s)

private theorem ec53842_526_1_9121 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1567 (ec53842_526_1_8229 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_1567 (ec53842_526_1_6647 s) (ec53842_526_1_8229 s p) (ec53842_526_1_9013 s p)

private theorem ec53842_526_1_9123 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_455 (ec53842_526_1_7560 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_455 (ec53842_526_1_6946 s B) (ec53842_526_1_7560 s B) (ec53842_526_1_9063 s B)

private theorem ec53842_526_1_9144 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_203 (ec53842_526_1_7466 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_203 (ec53842_526_1_6445 B) (ec53842_526_1_7466 s B) (ec53842_526_1_9123 s B)

private theorem ec53842_526_1_9160 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1410 (ec53842_526_1_8088 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_1410 (ec53842_526_1_6720 s) (ec53842_526_1_8088 s) (ec53842_526_1_9109 s)

private theorem ec53842_526_1_9166 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2878 (ec53842_526_1_8782 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2878 (ec53842_526_1_7281 s p) (ec53842_526_1_8782 s p) (ec53842_526_1_8869 s p)

private theorem ec53842_526_1_9173 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_110 (ec53842_526_1_7119 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8032 s B ec53842_526_1_110 (ec53842_526_1_6779 s) (ec53842_526_1_7119 s B) (ec53842_526_1_9144 s B)

private theorem ec53842_526_1_9175 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1760 ec53842_526_1_1470) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8499 s p ec53842_526_1_1470 (ec53842_526_1_6522 s) (ec53842_526_1_8170 s p) (ec53842_526_1_9121 s p)

private theorem ec53842_526_1_9176 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1470 (ec53842_526_1_8170 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_1470 (ec53842_526_1_6522 s) (ec53842_526_1_8170 s p) (ec53842_526_1_9121 s p)

private theorem ec53842_526_1_9201 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1248 (ec53842_526_1_7950 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_1248 (ec53842_526_1_6918 s) (ec53842_526_1_7950 s) (ec53842_526_1_9160 s)

private theorem ec53842_526_1_9220 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) :=
  fun (s : Nat) ↦ ec53842_526_1_753 (ec53842_526_1_7377 s) ec53842_526_1_4027 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_726 (ec53842_526_1_7463 s) (ec53842_526_1_8594 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7458 s ec53842_526_1_1094 ec53842_526_1_3452 Bool.false Bool.true (ec53842_526_1_7465 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_953 (ec53842_526_1_7449 s) (ec53842_526_1_8340 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7458 s ec53842_526_1_1298 ec53842_526_1_2590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7419 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_7449 s) (ec53842_526_1_7966 s) ec53842_526_1_3672) (ec53842_526_1_9042 s)))

private theorem ec53842_526_1_9226 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1262 (ec53842_526_1_8043 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_1262 (ec53842_526_1_6797 p) (ec53842_526_1_8043 s p) (ec53842_526_1_9176 s p)

private theorem ec53842_526_1_9230 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6747 s) (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7301 s p).1 (ec53842_526_1_9220 s) ((ec53842_526_1_6907 s p).1 (ec53842_526_1_7160 p))

private theorem ec53842_526_1_9251 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_1151 (ec53842_526_1_7853 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_1151 (ec53842_526_1_6739 s) (ec53842_526_1_7853 s) (ec53842_526_1_9201 s)

private theorem ec53842_526_1_9281 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_1095 (ec53842_526_1_7887 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_1095 (ec53842_526_1_7100 s p) (ec53842_526_1_7887 s p) (ec53842_526_1_9226 s p)

private theorem ec53842_526_1_9295 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2764 (ec53842_526_1_8750 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2764 (ec53842_526_1_6794 s) (ec53842_526_1_8750 s p) (ec53842_526_1_9166 s p)

private theorem ec53842_526_1_9299 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_958 (ec53842_526_1_7612 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_958 (ec53842_526_1_7206 s) (ec53842_526_1_7612 s) (ec53842_526_1_9251 s)

private theorem ec53842_526_1_9302 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6647 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6851 s (ec53842_526_1_7388 s (ec53842_526_1_6876 s (ec53842_526_1_6838 s (ec53842_526_1_6861 s (ec53842_526_1_7520 s genericMarker)))) (ec53842_526_1_8921 s (ec53842_526_1_9045 s (ec53842_526_1_7450 s (ec53842_526_1_8749 s (ec53842_526_1_7015 s (ec53842_526_1_6994 s (ec53842_526_1_6884 s (ec53842_526_1_7520 s genericMarker))))) (ec53842_526_1_8677 s)))))

private theorem ec53842_526_1_9319 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_931 (ec53842_526_1_7671 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_931 (ec53842_526_1_7111 s p) (ec53842_526_1_7671 s) (ec53842_526_1_9281 s p)

private theorem ec53842_526_1_9327 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_716 (ec53842_526_1_7540 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_716 ec53842_526_1_1696 (ec53842_526_1_7540 s) (ec53842_526_1_9299 s)

private theorem ec53842_526_1_9347 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_608 (ec53842_526_1_7624 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_608 ec53842_526_1_1696 (ec53842_526_1_7624 s) (ec53842_526_1_9319 s p)

private theorem ec53842_526_1_9351 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_413 (ec53842_526_1_7204 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_413 (ec53842_526_1_6675 s) (ec53842_526_1_7204 s) (ec53842_526_1_9327 s)

private theorem ec53842_526_1_9375 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_211 (ec53842_526_1_7003 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_211 ec53842_526_1_496 (ec53842_526_1_7003 s) (ec53842_526_1_9351 s)

private theorem ec53842_526_1_9378 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_449 (ec53842_526_1_7559 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_449 ec53842_526_1_496 (ec53842_526_1_7559 s) (ec53842_526_1_9347 s p)

private theorem ec53842_526_1_9388 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2599 (ec53842_526_1_8714 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2599 (ec53842_526_1_6916 s) (ec53842_526_1_8714 s p) (ec53842_526_1_9295 s p)

private theorem ec53842_526_1_9397 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) ec53842_526_1_14 ec53842_526_1_909 :=
  fun (s : Nat) ↦ ec53842_526_1_8372 s ec53842_526_1_14 (ec53842_526_1_6677 s) ec53842_526_1_909 (ec53842_526_1_9375 s)

private theorem ec53842_526_1_9402 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_265 (ec53842_526_1_7258 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_265 (ec53842_526_1_6672 s) (ec53842_526_1_7258 s) (ec53842_526_1_9378 s p)

private theorem ec53842_526_1_9413 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1732 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8374 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347432032)) (ec53842_526_1_9397 s)

private theorem ec53842_526_1_9422 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1760 ec53842_526_1_144) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8499 s p ec53842_526_1_144 ec53842_526_1_335 (ec53842_526_1_7041 s) (ec53842_526_1_9402 s p)

private theorem ec53842_526_1_9423 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) ec53842_526_1_144 (ec53842_526_1_7041 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8511 s p ec53842_526_1_144 ec53842_526_1_335 (ec53842_526_1_7041 s) (ec53842_526_1_9402 s p)

private theorem ec53842_526_1_9448 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2542 (ec53842_526_1_8674 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2542 (ec53842_526_1_7350 s p) (ec53842_526_1_8674 s p) (ec53842_526_1_9388 s p)

private theorem ec53842_526_1_9496 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2388 (ec53842_526_1_8625 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2388 (ec53842_526_1_7341 s p) (ec53842_526_1_8625 s p) (ec53842_526_1_9448 s p)

private theorem ec53842_526_1_9522 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2161 (ec53842_526_1_8586 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2161 (ec53842_526_1_6931 s) (ec53842_526_1_8586 s p) (ec53842_526_1_9496 s p)

private theorem ec53842_526_1_9535 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2025 (ec53842_526_1_8563 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_2025 (ec53842_526_1_6482 s) (ec53842_526_1_8563 s p) (ec53842_526_1_9522 s p)

private theorem ec53842_526_1_9553 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1908 (ec53842_526_1_8413 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1908 (ec53842_526_1_7091 s) (ec53842_526_1_8413 s p) (ec53842_526_1_9535 s p)

private theorem ec53842_526_1_9570 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1751 (ec53842_526_1_8287 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1751 (ec53842_526_1_6675 s) (ec53842_526_1_8287 s p) (ec53842_526_1_9553 s p)

private theorem ec53842_526_1_9582 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1627 (ec53842_526_1_8224 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1627 (ec53842_526_1_6480 s) (ec53842_526_1_8224 s p) (ec53842_526_1_9570 s p)

private theorem ec53842_526_1_9597 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1582 (ec53842_526_1_8153 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1582 (ec53842_526_1_6647 s) (ec53842_526_1_8153 s p) (ec53842_526_1_9582 s p)

private theorem ec53842_526_1_9605 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_572 (ec53842_526_1_6708 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 221360928884514619392) ec53842_526_1_481 (ec53842_526_1_7194 s) (Nat.add ec53842_526_1_1919 ec53842_526_1_2806) ec53842_526_1_572 (ec53842_526_1_6708 s) (Nat.mul (nat_lit 18446744073709551615) ec53842_526_1_704) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7340 s) ec53842_526_1_335 ec53842_526_1_704 (nat_lit 18446744073709551615) (ec53842_526_1_8337 s)) (ec53842_526_1_7379 s (ec53842_526_1_6529 s) ec53842_526_1_804 (nat_lit 18446744073709551616) (ec53842_526_1_7342 s ec53842_526_1_78 (ec53842_526_1_6529 s) ec53842_526_1_813 (ec53842_526_1_7872 s))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7340 s) ec53842_526_1_1919 ec53842_526_1_2806 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7340 s) (ec53842_526_1_6567 s) ec53842_526_1_335 ec53842_526_1_1328 ec53842_526_1_704 (ec53842_526_1_7379 s (ec53842_526_1_6433 s) ec53842_526_1_1085 (nat_lit 18446744073709551616) (ec53842_526_1_7342 s ec53842_526_1_275 (ec53842_526_1_6433 s) (ec53842_526_1_6853 s) (ec53842_526_1_7338 s))) (ec53842_526_1_8337 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec53842_526_1_335 (ec53842_526_1_6567 s) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec53842_526_1_335 (ec53842_526_1_6567 s)) ec53842_526_1_496 (ec53842_526_1_6774 s) (ec53842_526_1_337 ec53842_526_1_335 (ec53842_526_1_6433 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36028522136862984) ec53842_526_1_599 (ec53842_526_1_6911 s) (Nat.add ec53842_526_1_3942 ec53842_526_1_2443) (ec53842_526_1_6774 s) ec53842_526_1_496 (Nat.add ec53842_526_1_1488 ec53842_526_1_1450) (ec53842_526_1_770 ec53842_526_1_135) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7109 s) (ec53842_526_1_6577 s) ec53842_526_1_1812 ec53842_526_1_1488 ec53842_526_1_1450 (ec53842_526_1_7092 s ec53842_526_1_388 (ec53842_526_1_6577 s) ec53842_526_1_3520 (ec53842_526_1_7121 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7109 s) ec53842_526_1_1696 ec53842_526_1_1352 (nat_lit 64) (ec53842_526_1_7092 s ec53842_526_1_301 ec53842_526_1_1696 ec53842_526_1_1822 (ec53842_526_1_7661 s)))) (ec53842_526_1_7102 s ec53842_526_1_135 ec53842_526_1_496 ec53842_526_1_825 (ec53842_526_1_7871 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7152 s ec53842_526_1_3942 ec53842_526_1_2443 Bool.true Bool.true (ec53842_526_1_7152 s ec53842_526_1_2346 ec53842_526_1_2266 Bool.true Bool.false (ec53842_526_1_7169 s (ec53842_526_1_6577 s) ec53842_526_1_627 ec53842_526_1_1418 ec53842_526_1_1066 (ec53842_526_1_7102 s ec53842_526_1_388 (ec53842_526_1_6577 s) ec53842_526_1_3520 (ec53842_526_1_7121 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7109 s) ec53842_526_1_335 ec53842_526_1_992 (nat_lit 9007130534215680) (ec53842_526_1_7102 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862984)) (ec53842_526_1_8035 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36028522136862728) ec53842_526_1_467 (ec53842_526_1_7315 s) (Nat.add ec53842_526_1_1793 ec53842_526_1_1936) (ec53842_526_1_6577 s) ec53842_526_1_627 (ec53842_526_1_523 ec53842_526_1_249) ec53842_526_1_806 (ec53842_526_1_7439 s ec53842_526_1_249 (ec53842_526_1_6577 s) (ec53842_526_1_6886 s) (ec53842_526_1_7417 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7412 s) ec53842_526_1_514 ec53842_526_1_806 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7412 s) ec53842_526_1_335 ec53842_526_1_643 (nat_lit 9007130534215680) (ec53842_526_1_7439 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862728)) (ec53842_526_1_8217 s)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7412 s) ec53842_526_1_1793 ec53842_526_1_1936 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7412 s) ec53842_526_1_514 (ec53842_526_1_6522 s) ec53842_526_1_949 ec53842_526_1_854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7412 s) ec53842_526_1_335 ec53842_526_1_605 (nat_lit 9007130534215680) (ec53842_526_1_7428 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862728)) (ec53842_526_1_8217 s))) (ec53842_526_1_7439 s ec53842_526_1_151 (ec53842_526_1_6522 s) ec53842_526_1_904 (ec53842_526_1_7941 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 36028522141319172) ec53842_526_1_394 (ec53842_526_1_7355 s) (Nat.add ec53842_526_1_2133 ec53842_526_1_2916) ec53842_526_1_514 (ec53842_526_1_6522 s) (Nat.mul (nat_lit 9007130534215680) ec53842_526_1_683) (ec53842_526_1_510 ec53842_526_1_17) (ec53842_526_1_7531 s (nat_lit 9007130534215680) (ec53842_526_1_8550 s)) (ec53842_526_1_7442 s ec53842_526_1_17 (ec53842_526_1_6522 s) ec53842_526_1_842 (ec53842_526_1_7958 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7440 s) ec53842_526_1_2133 ec53842_526_1_2916 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7440 s) ec53842_526_1_1889 Bool.true (nat_lit 65535) (ec53842_526_1_7491 s ec53842_526_1_525 (ec53842_526_1_6647 s) ec53842_526_1_867 ec53842_526_1_1056 (ec53842_526_1_7485 s ec53842_526_1_335 ec53842_526_1_711 (nat_lit 137437904896) (ec53842_526_1_7442 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522141319172)) (ec53842_526_1_8244 s))) (ec53842_526_1_7455 s ec53842_526_1_252 (ec53842_526_1_6647 s) (ec53842_526_1_6847 s) (ec53842_526_1_7467 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 549756076036) ec53842_526_1_376 (ec53842_526_1_7490 s) (Nat.add ec53842_526_1_2130 ec53842_526_1_2896) ec53842_526_1_525 (ec53842_526_1_6647 s) (Nat.mul (nat_lit 137437904896) ec53842_526_1_679) (ec53842_526_1_507 ec53842_526_1_99) (ec53842_526_1_7615 s (nat_lit 137437904896) (ec53842_526_1_8623 s)) (ec53842_526_1_7548 s ec53842_526_1_99 (ec53842_526_1_6647 s) ec53842_526_1_967 (ec53842_526_1_8100 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7553 s) ec53842_526_1_2130 ec53842_526_1_2896 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7553 s) ec53842_526_1_1961 Bool.true (nat_lit 65535) (ec53842_526_1_7575 s ec53842_526_1_537 (ec53842_526_1_6866 s) ec53842_526_1_966 ec53842_526_1_1219 (ec53842_526_1_7572 s ec53842_526_1_335 ec53842_526_1_660 (nat_lit 2097152) (ec53842_526_1_7548 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 549756076036)) (ec53842_526_1_8474 s))) (ec53842_526_1_7558 s ec53842_526_1_310 (ec53842_526_1_6866 s) (ec53842_526_1_6999 s) (ec53842_526_1_7561 s)) (ec53842_526_1_7935 s genericMarker))) (ec53842_526_1_7575 s (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) ec53842_526_1_1293 ec53842_526_1_1803 (ec53842_526_1_7572 s (ec53842_526_1_6866 s) ec53842_526_1_1195 (nat_lit 65536) (ec53842_526_1_7548 s ec53842_526_1_310 (ec53842_526_1_6866 s) (ec53842_526_1_6999 s) (ec53842_526_1_7561 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7553 s) (ec53842_526_1_6647 s) ec53842_526_1_512 ec53842_526_1_1026 ec53842_526_1_1005 (ec53842_526_1_7558 s ec53842_526_1_99 (ec53842_526_1_6647 s) ec53842_526_1_967 (ec53842_526_1_8100 s)) (ec53842_526_1_7615 s (nat_lit 1048576) (ec53842_526_1_8623 s))) (ec53842_526_1_6957 s (ec53842_526_1_6831 s (ec53842_526_1_7754 s genericMarker)))))))) (ec53842_526_1_7491 s (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_1240 ec53842_526_1_1805 (ec53842_526_1_7485 s (ec53842_526_1_6647 s) ec53842_526_1_1163 (nat_lit 65536) (ec53842_526_1_7442 s ec53842_526_1_252 (ec53842_526_1_6647 s) (ec53842_526_1_6847 s) (ec53842_526_1_7467 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7440 s) (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_1016 ec53842_526_1_881 (ec53842_526_1_7455 s ec53842_526_1_17 (ec53842_526_1_6522 s) ec53842_526_1_842 (ec53842_526_1_7958 s)) (ec53842_526_1_7531 s (nat_lit 1048576) (ec53842_526_1_8550 s))) (ec53842_526_1_7807 s genericMarker))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7412 s) (ec53842_526_1_6577 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6522 s)) ec53842_526_1_1177 ec53842_526_1_815 (ec53842_526_1_7428 s ec53842_526_1_249 (ec53842_526_1_6577 s) (ec53842_526_1_6886 s) (ec53842_526_1_7417 s)) (ec53842_526_1_7428 s ec53842_526_1_151 (ec53842_526_1_6522 s) ec53842_526_1_904 (ec53842_526_1_7941 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec53842_526_1_140 s)).1)))) (ec53842_526_1_7164 s ec53842_526_1_2060 Bool.false (nat_lit 63) (ec53842_526_1_7166 s ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_1287 ec53842_526_1_805 (ec53842_526_1_7102 s ec53842_526_1_301 ec53842_526_1_1696 ec53842_526_1_1822 (ec53842_526_1_7661 s)) (ec53842_526_1_8211 s) ec53842_526_1_3878))) (ec53842_526_1_7152 s ec53842_526_1_1358 ec53842_526_1_1373 Bool.false Bool.true (ec53842_526_1_7166 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_496 (nat_lit 0) ec53842_526_1_1228 (ec53842_526_1_7154 s) (ec53842_526_1_7092 s ec53842_526_1_135 ec53842_526_1_496 ec53842_526_1_825 (ec53842_526_1_7871 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_526_1_496 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_526_1_7164 s ec53842_526_1_1061 Bool.true (nat_lit 9007130534215615) (ec53842_526_1_7169 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_805 (ec53842_526_1_7154 s) (ec53842_526_1_8211 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7340 s) ec53842_526_1_2638 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7340 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_335 (ec53842_526_1_6470 s)) (ec53842_526_1_6529 s) ec53842_526_1_1741 ec53842_526_1_947 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_7340 s) ec53842_526_1_335 (ec53842_526_1_6470 s) ec53842_526_1_692 ec53842_526_1_1197 (ec53842_526_1_7342 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392)) (ec53842_526_1_8146 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7340 s) (ec53842_526_1_6433 s) ec53842_526_1_1197 (ec53842_526_1_7345 s ec53842_526_1_275 (ec53842_526_1_6433 s) (ec53842_526_1_6853 s) (ec53842_526_1_7338 s)))) (ec53842_526_1_7345 s ec53842_526_1_78 (ec53842_526_1_6529 s) ec53842_526_1_813 (ec53842_526_1_7872 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule ec53842_526_1_335 (ec53842_526_1_6433 s)))))

private theorem ec53842_526_1_9607 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1415 (ec53842_526_1_8058 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1415 (ec53842_526_1_6473 s) (ec53842_526_1_8058 s p) (ec53842_526_1_9597 s p)

private theorem ec53842_526_1_9621 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1277 (ec53842_526_1_7960 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1277 (ec53842_526_1_6522 s) (ec53842_526_1_7960 s p) (ec53842_526_1_9607 s p)

private theorem ec53842_526_1_9632 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_1206 (ec53842_526_1_7891 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_1206 (ec53842_526_1_6690 s) (ec53842_526_1_7891 s p) (ec53842_526_1_9621 s p)

private theorem ec53842_526_1_9642 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) (ec53842_526_1_6469 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2987 ec53842_526_1_950) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8872 s p ec53842_526_1_950 (ec53842_526_1_6469 s) (ec53842_526_1_7787 s p) (ec53842_526_1_9632 s p)

private theorem ec53842_526_1_9643 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_950 (ec53842_526_1_7787 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_950 (ec53842_526_1_6469 s) (ec53842_526_1_7787 s p) (ec53842_526_1_9632 s p)

private theorem ec53842_526_1_9656 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_686 (ec53842_526_1_7708 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_686 (ec53842_526_1_140 s) (ec53842_526_1_7708 s p) (ec53842_526_1_9643 s p)

private theorem ec53842_526_1_9665 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_436 (ec53842_526_1_7599 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_436 (ec53842_526_1_6707 s) (ec53842_526_1_7599 s p) (ec53842_526_1_9656 s p)

private theorem ec53842_526_1_9676 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_248 (ec53842_526_1_7168 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_248 (ec53842_526_1_6979 s p) (ec53842_526_1_7168 s p) (ec53842_526_1_9665 s p)

private theorem ec53842_526_1_9684 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_27 ec53842_526_1_1007 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8879 s p ec53842_526_1_27 (ec53842_526_1_6927 s p) ec53842_526_1_1007 (ec53842_526_1_9676 s p)

private theorem ec53842_526_1_9692 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2987 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8872 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 494383734089009466610515255009216960)) (ec53842_526_1_9684 s p)

private theorem ec53842_526_1_9699 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3068) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8890 s p ec53842_526_1_335 ec53842_526_1_3068 (nat_lit 1048576) (ec53842_526_1_9692 s p)

private theorem ec53842_526_1_9712 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6529 s) (ec53842_526_1_6794 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_7161 s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 147573952589676412924) ec53842_526_1_199 (ec53842_526_1_6860 s) (Nat.add ec53842_526_1_1691 ec53842_526_1_1049) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6529 s) (nat_lit 0) (ec53842_526_1_313 ec53842_526_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7071 s)) (ec53842_526_1_7057 s ec53842_526_1_55 (ec53842_526_1_6529 s) ec53842_526_1_894 (ec53842_526_1_7066 s)) (nat_lit 18446744073709551615) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7071 s) ec53842_526_1_1691 ec53842_526_1_1049 Bool.true Bool.true (ec53842_526_1_7113 s ec53842_526_1_572 (ec53842_526_1_6708 s) ec53842_526_1_706 ec53842_526_1_809 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7071 s) ec53842_526_1_335 ec53842_526_1_398 (nat_lit 18446744073709551615) (ec53842_526_1_7057 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec53842_526_1_7619 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7071 s) (ec53842_526_1_6529 s) ec53842_526_1_722 (nat_lit 18446744073709551616) (ec53842_526_1_7059 s ec53842_526_1_55 (ec53842_526_1_6529 s) ec53842_526_1_894 (ec53842_526_1_7066 s))) (ec53842_526_1_9605 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7071 s) ec53842_526_1_615 Bool.true (nat_lit 18446744073709551614) (ec53842_526_1_7113 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_445 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7071 s)) (ec53842_526_1_7059 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec53842_526_1_7619 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 5497558134685700) ec53842_526_1_304 (ec53842_526_1_7058 s) (Nat.add ec53842_526_1_1536 ec53842_526_1_1041) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6794 s) (nat_lit 0) (ec53842_526_1_359 ec53842_526_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_526_1_7190 s)) (ec53842_526_1_7185 s ec53842_526_1_43 (ec53842_526_1_6794 s) ec53842_526_1_990 (ec53842_526_1_7212 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7190 s) ec53842_526_1_1536 ec53842_526_1_1041 Bool.true Bool.true (ec53842_526_1_7244 s ec53842_526_1_516 (ec53842_526_1_6794 s) ec53842_526_1_630 ec53842_526_1_639 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_526_1_7190 s) ec53842_526_1_335 ec53842_526_1_391 (nat_lit 1374389533671424) (ec53842_526_1_7185 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558134685700)) (ec53842_526_1_7723 s))) (ec53842_526_1_7201 s ec53842_526_1_43 (ec53842_526_1_6794 s) ec53842_526_1_990 (ec53842_526_1_7212 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 5497558139142148) ec53842_526_1_486 (ec53842_526_1_7544 s) (Nat.add ec53842_526_1_2141 ec53842_526_1_2838) ec53842_526_1_516 (ec53842_526_1_6794 s) (Nat.mul (nat_lit 1374389533671424) ec53842_526_1_727) (ec53842_526_1_571 ec53842_526_1_145) (ec53842_526_1_7634 s (nat_lit 1374389533671424) (ec53842_526_1_8654 s)) (ec53842_526_1_7583 s ec53842_526_1_145 (ec53842_526_1_6794 s) ec53842_526_1_858 (ec53842_526_1_8178 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7588 s) ec53842_526_1_2141 ec53842_526_1_2838 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7588 s) ec53842_526_1_1965 Bool.true (nat_lit 65535) (ec53842_526_1_7614 s ec53842_526_1_530 (ec53842_526_1_6918 s) ec53842_526_1_920 ec53842_526_1_1217 (ec53842_526_1_7617 s ec53842_526_1_335 ec53842_526_1_707 (nat_lit 20971520000) (ec53842_526_1_7583 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558139142148)) (ec53842_526_1_8556 s))) (ec53842_526_1_7595 s ec53842_526_1_276 (ec53842_526_1_6918 s) (ec53842_526_1_7047 s) (ec53842_526_1_7594 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec53842_526_1_530 (ec53842_526_1_6675 s) (ec53842_526_1_6918 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 83886120004) ec53842_526_1_402 (ec53842_526_1_7360 s) (Nat.add ec53842_526_1_2139 ec53842_526_1_2071) ec53842_526_1_530 (ec53842_526_1_6675 s) (Nat.mul (nat_lit 20971520000) ec53842_526_1_584) (ec53842_526_1_559 ec53842_526_1_107) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7446 s) ec53842_526_1_335 ec53842_526_1_584 (nat_lit 20971520000) (ec53842_526_1_7469 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886120004)) (ec53842_526_1_8252 s))) (ec53842_526_1_7457 s ec53842_526_1_107 (ec53842_526_1_6675 s) ec53842_526_1_1027 (ec53842_526_1_7959 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7446 s) ec53842_526_1_2139 ec53842_526_1_2071 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7446 s) ec53842_526_1_1991 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7446 s) ec53842_526_1_537 (ec53842_526_1_6522 s) ec53842_526_1_895 ec53842_526_1_1174 (ec53842_526_1_7482 s ec53842_526_1_335 ec53842_526_1_662 (nat_lit 2097152) (ec53842_526_1_7457 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83886120004)) (ec53842_526_1_8252 s))) (ec53842_526_1_7469 s ec53842_526_1_215 (ec53842_526_1_6522 s) (ec53842_526_1_6973 s) (ec53842_526_1_7453 s)) (ec53842_526_1_2898 (ec53842_526_1_6522 s) ec53842_526_1_6386 (ec53842_526_1_7516 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7446 s) (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_1324 ec53842_526_1_802 (ec53842_526_1_7482 s (ec53842_526_1_6522 s) ec53842_526_1_1157 (nat_lit 10000) (ec53842_526_1_7457 s ec53842_526_1_215 (ec53842_526_1_6522 s) (ec53842_526_1_6973 s) (ec53842_526_1_7453 s))) (ec53842_526_1_7469 s ec53842_526_1_107 (ec53842_526_1_6675 s) ec53842_526_1_1027 (ec53842_526_1_7959 s)) (ec53842_526_1_6965 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6918 s) (ec53842_526_1_6675 s) (ec53842_526_1_8613 s))))) (ec53842_526_1_7614 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6918 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6794 s) ec53842_526_1_512) ec53842_526_1_1355 ec53842_526_1_1768 (ec53842_526_1_7617 s (ec53842_526_1_6918 s) ec53842_526_1_1170 (nat_lit 65536) (ec53842_526_1_7583 s ec53842_526_1_276 (ec53842_526_1_6918 s) (ec53842_526_1_7047 s) (ec53842_526_1_7594 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7588 s) (ec53842_526_1_6794 s) ec53842_526_1_512 ec53842_526_1_978 ec53842_526_1_1011 (ec53842_526_1_7595 s ec53842_526_1_145 (ec53842_526_1_6794 s) ec53842_526_1_858 (ec53842_526_1_8178 s)) (ec53842_526_1_7634 s (nat_lit 1048576) (ec53842_526_1_8654 s))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_526_1_6794 s)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6707 s) (ec53842_526_1_6794 s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6469 s) (ec53842_526_1_6707 s) (ec53842_526_1_6547 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6707 s) (ec53842_526_1_6469 s) (ec53842_526_1_6621 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6794 s) (ec53842_526_1_6707 s) (ec53842_526_1_7256 s)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_526_1_7190 s) ec53842_526_1_628 Bool.true (nat_lit 1374389533671423) (ec53842_526_1_7244 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_468 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7190 s)) (ec53842_526_1_7201 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5497558134685700)) (ec53842_526_1_7723 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec53842_526_1_9749 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add ec53842_526_1_4393 ec53842_526_1_2642) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8401 s (ec53842_526_1_6771 s (ec53842_526_1_6918 s)) (ec53842_526_1_7206 s) ec53842_526_1_4393 ec53842_526_1_2642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8386 s) (ec53842_526_1_6739 s) (ec53842_526_1_6918 s) ec53842_526_1_2785 ec53842_526_1_2823 (ec53842_526_1_8389 s ec53842_526_1_1151 (ec53842_526_1_6739 s) (ec53842_526_1_7853 s) (ec53842_526_1_9201 s)) (ec53842_526_1_8389 s ec53842_526_1_1248 (ec53842_526_1_6918 s) (ec53842_526_1_7950 s) (ec53842_526_1_9160 s))) (ec53842_526_1_8374 s ec53842_526_1_958 (ec53842_526_1_7206 s) (ec53842_526_1_7612 s) (ec53842_526_1_9251 s)) ((ec53842_526_1_7161 s).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_9712 s genericMarker))

private theorem ec53842_526_1_9760 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) ec53842_526_1_4890 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add ec53842_526_1_5072 ec53842_526_1_4890) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8398 s ec53842_526_1_5072 ec53842_526_1_4890 Bool.false Bool.true (ec53842_526_1_9749 s genericMarker)

private theorem ec53842_526_1_9769 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7341 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6916 s) (ec53842_526_1_6927 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5197 ec53842_526_1_4296) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8894 s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6916 s) (ec53842_526_1_6927 s p)) (ec53842_526_1_7341 s p) ec53842_526_1_5197 ec53842_526_1_4296 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8871 s p) (ec53842_526_1_6916 s) (ec53842_526_1_6927 s p) ec53842_526_1_4394 ec53842_526_1_3247 (ec53842_526_1_8874 s p ec53842_526_1_2599 (ec53842_526_1_6916 s) (ec53842_526_1_8714 s p) (ec53842_526_1_9295 s p)) (ec53842_526_1_8874 s p ec53842_526_1_27 (ec53842_526_1_6927 s p) ec53842_526_1_1007 (ec53842_526_1_9676 s p))) (ec53842_526_1_8872 s p ec53842_526_1_2388 (ec53842_526_1_7341 s p) (ec53842_526_1_8625 s p) (ec53842_526_1_9448 s p))

private theorem ec53842_526_1_9816 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3992 ec53842_526_1_3176) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8883 s p (ec53842_526_1_6480 s) ec53842_526_1_512 ec53842_526_1_3992 ec53842_526_1_3176 (ec53842_526_1_8872 s p ec53842_526_1_1627 (ec53842_526_1_6480 s) (ec53842_526_1_8224 s p) (ec53842_526_1_9570 s p)) (ec53842_526_1_9699 s p)

private theorem ec53842_526_1_9847 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6647 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3219 ec53842_526_1_3887) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8898 s p ec53842_526_1_543 (ec53842_526_1_6647 s) ec53842_526_1_3219 ec53842_526_1_3887 (ec53842_526_1_8889 s p ec53842_526_1_335 ec53842_526_1_3113 (nat_lit 18446744073709551616) (ec53842_526_1_8874 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 494383734089009466610515255009216960)) (ec53842_526_1_9684 s p))) (ec53842_526_1_8872 s p ec53842_526_1_1582 (ec53842_526_1_6647 s) (ec53842_526_1_8153 s p) (ec53842_526_1_9582 s p))

private theorem ec53842_526_1_9869 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6707 s) (ec53842_526_1_6469 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3425 ec53842_526_1_3550) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8896 s p (ec53842_526_1_6707 s) (ec53842_526_1_6469 s) ec53842_526_1_3425 ec53842_526_1_3550 (ec53842_526_1_8874 s p ec53842_526_1_436 (ec53842_526_1_6707 s) (ec53842_526_1_7599 s p) (ec53842_526_1_9656 s p)) (ec53842_526_1_9642 s p)

private theorem ec53842_526_1_9872 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3425 ec53842_526_1_3550) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9869 s p (ec53842_526_1_6621 s)

private theorem ec53842_526_1_9882 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5197 ec53842_526_1_4296) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9769 s p ((ec53842_526_1_7301 s p).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_9230 s p))

private theorem ec53842_526_1_9902 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.mul (Nat.succ (nat_lit 99)) ec53842_526_1_4887) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8886 s p ec53842_526_1_4887 Bool.false (nat_lit 99) (ec53842_526_1_9872 s p)

private theorem ec53842_526_1_9920 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) ec53842_526_1_512) (Nat.add ec53842_526_1_3756 ec53842_526_1_3176) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8883 s p (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_3756 ec53842_526_1_3176 (ec53842_526_1_8872 s p ec53842_526_1_1277 (ec53842_526_1_6522 s) (ec53842_526_1_7960 s p) (ec53842_526_1_9607 s p)) (ec53842_526_1_9699 s p)

private theorem ec53842_526_1_9922 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5461 ec53842_526_1_5288) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5461 ec53842_526_1_5288 Bool.false Bool.false (ec53842_526_1_8896 s p (ec53842_526_1_6931 s) (ec53842_526_1_6949 s) ec53842_526_1_4196 ec53842_526_1_4523 (ec53842_526_1_8874 s p ec53842_526_1_2161 (ec53842_526_1_6931 s) (ec53842_526_1_8586 s p) (ec53842_526_1_9496 s p)) (ec53842_526_1_8890 s p (ec53842_526_1_6794 s) ec53842_526_1_4441 (nat_lit 100) (ec53842_526_1_8872 s p ec53842_526_1_2764 (ec53842_526_1_6794 s) (ec53842_526_1_8750 s p) (ec53842_526_1_9166 s p))) (ec53842_526_1_7137 s)) (ec53842_526_1_8886 s p ec53842_526_1_5255 Bool.false (nat_lit 99) (ec53842_526_1_8896 s p (ec53842_526_1_6794 s) (ec53842_526_1_6707 s) ec53842_526_1_4456 ec53842_526_1_3396 (ec53842_526_1_8874 s p ec53842_526_1_2764 (ec53842_526_1_6794 s) (ec53842_526_1_8750 s p) (ec53842_526_1_9166 s p)) (ec53842_526_1_8872 s p ec53842_526_1_436 (ec53842_526_1_6707 s) (ec53842_526_1_7599 s p) (ec53842_526_1_9656 s p)) (ec53842_526_1_7256 s)))

private theorem ec53842_526_1_9923 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5498 ec53842_526_1_5164) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5498 ec53842_526_1_5164 Bool.false Bool.false (ec53842_526_1_8894 s p (ec53842_526_1_7350 s p) (ec53842_526_1_7281 s p) ec53842_526_1_4317 ec53842_526_1_4527 (ec53842_526_1_8874 s p ec53842_526_1_2542 (ec53842_526_1_7350 s p) (ec53842_526_1_8674 s p) (ec53842_526_1_9388 s p)) (ec53842_526_1_8872 s p ec53842_526_1_2878 (ec53842_526_1_7281 s p) (ec53842_526_1_8782 s p) (ec53842_526_1_8869 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p))) (ec53842_526_1_8896 s p (ec53842_526_1_6482 s) (ec53842_526_1_140 s) ec53842_526_1_4132 ec53842_526_1_3457 (ec53842_526_1_8874 s p ec53842_526_1_2025 (ec53842_526_1_6482 s) (ec53842_526_1_8563 s p) (ec53842_526_1_9522 s p)) (ec53842_526_1_8872 s p ec53842_526_1_686 (ec53842_526_1_140 s) (ec53842_526_1_7708 s p) (ec53842_526_1_9643 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_526_1_1576 s (@Eq.refl Real ec53842_526_1_1576)).2)

private theorem ec53842_526_1_9930 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4939 ec53842_526_1_5087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_4939 ec53842_526_1_5087 Bool.false Bool.false (ec53842_526_1_9902 s p)

private theorem ec53842_526_1_9935 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6636 s) (ec53842_526_1_6979 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3645 ec53842_526_1_3350) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8898 s p (ec53842_526_1_6636 s) (ec53842_526_1_6979 s p) ec53842_526_1_3645 ec53842_526_1_3350 (ec53842_526_1_8889 s p (ec53842_526_1_6469 s) ec53842_526_1_3542 (nat_lit 256) (ec53842_526_1_8874 s p ec53842_526_1_950 (ec53842_526_1_6469 s) (ec53842_526_1_7787 s p) (ec53842_526_1_9632 s p))) (ec53842_526_1_8872 s p ec53842_526_1_248 (ec53842_526_1_6979 s p) (ec53842_526_1_7168 s p) (ec53842_526_1_9665 s p))

private theorem ec53842_526_1_9950 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_6058 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_6012 ec53842_526_1_6058) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_6012 ec53842_526_1_6058 Bool.false Bool.false (ec53842_526_1_9922 s p)

private theorem ec53842_526_1_9954 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add ec53842_526_1_4059 ec53842_526_1_5784) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8530 s p ec53842_526_1_4059 ec53842_526_1_5784 Bool.true Bool.false (ec53842_526_1_8530 s p ec53842_526_1_2444 ec53842_526_1_2460 Bool.true Bool.false (ec53842_526_1_8518 s p ec53842_526_1_2171 Bool.true (nat_lit 12089258196146291736575999991) (ec53842_526_1_8517 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2076 (ec53842_526_1_8521 s p) (ec53842_526_1_9422 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8524 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_496 (nat_lit 0) ec53842_526_1_2381 (ec53842_526_1_8521 s p) (ec53842_526_1_8499 s p ec53842_526_1_449 ec53842_526_1_496 (ec53842_526_1_7559 s) (ec53842_526_1_9347 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true))) (ec53842_526_1_8530 s p ec53842_526_1_4007 ec53842_526_1_5394 Bool.false Bool.false (ec53842_526_1_8518 s p ec53842_526_1_3935 Bool.false (nat_lit 7) (ec53842_526_1_8535 s p ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_2526 ec53842_526_1_2076 (ec53842_526_1_8507 s p ec53842_526_1_608 ec53842_526_1_1696 (ec53842_526_1_7624 s) (ec53842_526_1_9319 s p)) (ec53842_526_1_9422 s p) ec53842_526_1_2445)) (ec53842_526_1_8530 s p ec53842_526_1_3600 ec53842_526_1_4696 Bool.false Bool.false (ec53842_526_1_8535 s p (ec53842_526_1_6672 s) (ec53842_526_1_6675 s) ec53842_526_1_2214 ec53842_526_1_1981 (ec53842_526_1_8507 s p ec53842_526_1_265 (ec53842_526_1_6672 s) (ec53842_526_1_7258 s) (ec53842_526_1_9378 s p)) (ec53842_526_1_8499 s p (nat_lit 1) (ec53842_526_1_6675 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166990868560060)) (ec53842_526_1_9423 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6469 s) (ec53842_526_1_6480 s) (ec53842_526_1_6437 s))) (ec53842_526_1_8524 s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20000) (ec53842_526_1_6522 s)) (ec53842_526_1_6698 s) ec53842_526_1_3128 ec53842_526_1_3181 (ec53842_526_1_8525 s p (ec53842_526_1_6522 s) ec53842_526_1_2978 (nat_lit 20000) (ec53842_526_1_8507 s p ec53842_526_1_1470 (ec53842_526_1_6522 s) (ec53842_526_1_8170 s p) (ec53842_526_1_9121 s p))) (ec53842_526_1_8499 s p ec53842_526_1_1624 (ec53842_526_1_6698 s) (ec53842_526_1_8317 s p) (ec53842_526_1_8504 s p)) (ec53842_526_1_6908 s).2.1)))

private theorem ec53842_526_1_9978 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) ec53842_526_1_6236 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add ec53842_526_1_5988 ec53842_526_1_6236) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8530 s p ec53842_526_1_5988 ec53842_526_1_6236 Bool.true Bool.true (ec53842_526_1_9954 s p)

private theorem ec53842_526_1_9997 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3219 ec53842_526_1_3887) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_9847 s p (ec53842_526_1_9302 s genericMarker)

private theorem ec53842_526_1_10021 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.mul (Nat.succ (nat_lit 6700148981759999)) ec53842_526_1_4973) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8886 s p ec53842_526_1_4973 Bool.true (nat_lit 6700148981759999) (ec53842_526_1_9997 s genericMarker p)

private theorem ec53842_526_1_10035 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6927 s p) (ec53842_526_1_6979 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3300 ec53842_526_1_3240) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8894 s p (ec53842_526_1_6979 s p) (ec53842_526_1_6927 s p) ec53842_526_1_3300 ec53842_526_1_3240 (ec53842_526_1_8874 s p ec53842_526_1_248 (ec53842_526_1_6979 s p) (ec53842_526_1_7168 s p) (ec53842_526_1_9665 s p)) (ec53842_526_1_8872 s p ec53842_526_1_27 (ec53842_526_1_6927 s p) ec53842_526_1_1007 (ec53842_526_1_9676 s p))

private theorem ec53842_526_1_10036 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3300 ec53842_526_1_3240) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10035 s p (ec53842_526_1_6907 s p).2.1

private theorem ec53842_526_1_10047 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5889 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5027 ec53842_526_1_5889) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5027 ec53842_526_1_5889 Bool.true Bool.true (ec53842_526_1_10021 s genericMarker p)

private theorem ec53842_526_1_10053 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_830 (ec53842_526_1_7852 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9009 s B

private theorem ec53842_526_1_10055 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1347 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8040 s B

private theorem ec53842_526_1_10056 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7529 s genericMarker

private theorem ec53842_526_1_10058 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_203 (ec53842_526_1_7466 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9144 s B

private theorem ec53842_526_1_10062 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8047 s B

private theorem ec53842_526_1_10063 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_703 (ec53842_526_1_7696 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9063 s B

private theorem ec53842_526_1_10064 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_110 (ec53842_526_1_7119 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9173 s B

private theorem ec53842_526_1_10067 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1347 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8030 s B

private theorem ec53842_526_1_10069 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_455 (ec53842_526_1_7560 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9123 s B

private theorem ec53842_526_1_10070 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_1152 (ec53842_526_1_7939 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8745 s B

private theorem ec53842_526_1_10071 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) ec53842_526_1_1347 (ec53842_526_1_7994 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8028 s B

private theorem ec53842_526_1_10072 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8033 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8044 s B

private theorem ec53842_526_1_10073 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8033 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8045 s B

private theorem ec53842_526_1_10074 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_6832 s B (ec53842_526_1_6750 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_6832 s B (ec53842_526_1_6750 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 24178516392292583495434360008) ec53842_526_1_833 (ec53842_526_1_7706 s) (Nat.add ec53842_526_1_4719 ec53842_526_1_5382) (ec53842_526_1_7765 s ec53842_526_1_4719 ec53842_526_1_5382 Bool.true Bool.true (ec53842_526_1_7765 s ec53842_526_1_2518 ec53842_526_1_3688 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7732 s) (ec53842_526_1_6650 s) (ec53842_526_1_6717 s) ec53842_526_1_1301 ec53842_526_1_1402 (ec53842_526_1_7751 s ec53842_526_1_85 (ec53842_526_1_6650 s) ec53842_526_1_1022 (ec53842_526_1_8905 s)) (ec53842_526_1_7744 s ec53842_526_1_296 (ec53842_526_1_6717 s) (ec53842_526_1_7001 s) (ec53842_526_1_8728 s)) (ec53842_526_1_355 (ec53842_526_1_6502 s) (ec53842_526_1_6537 s) (ec53842_526_1_6941 s (ec53842_526_1_6512 s (ec53842_526_1_6494 s (ec53842_526_1_7146 s genericMarker)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 28) ec53842_526_1_1347 (ec53842_526_1_7994 s B) (Nat.add ec53842_526_1_4894 ec53842_526_1_5613) (ec53842_526_1_6502 s) (ec53842_526_1_6537 s) (ec53842_526_1_1361 ec53842_526_1_830) (ec53842_526_1_1364 ec53842_526_1_1152) (ec53842_526_1_10067 s B ec53842_526_1_830 (ec53842_526_1_6502 s) (ec53842_526_1_10059 s B) (ec53842_526_1_10070 s B)) (ec53842_526_1_10055 s B ec53842_526_1_1152 (ec53842_526_1_6537 s) (ec53842_526_1_10057 s B) (ec53842_526_1_10071 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10073 s B ec53842_526_1_4894 ec53842_526_1_5613 Bool.false Bool.true (ec53842_526_1_10073 s B ec53842_526_1_3298 ec53842_526_1_3630 Bool.false Bool.false (ec53842_526_1_10072 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_2116 ec53842_526_1_1572 (ec53842_526_1_10055 s B ec53842_526_1_830 (ec53842_526_1_6502 s) (ec53842_526_1_10059 s B) (ec53842_526_1_10070 s B)) (ec53842_526_1_10067 s B ec53842_526_1_110 (ec53842_526_1_6779 s) (ec53842_526_1_10052 s B) (ec53842_526_1_10058 s B)) (ec53842_526_1_6618 s)) (ec53842_526_1_10062 s B (ec53842_526_1_6760 s) (ec53842_526_1_6537 s) ec53842_526_1_1918 ec53842_526_1_2174 (ec53842_526_1_10055 s B ec53842_526_1_703 (ec53842_526_1_6760 s) (ec53842_526_1_10061 s B) (ec53842_526_1_10053 s B)) (ec53842_526_1_10067 s B ec53842_526_1_1152 (ec53842_526_1_6537 s) (ec53842_526_1_10057 s B) (ec53842_526_1_10071 s B)) (ec53842_526_1_6623 s))) (ec53842_526_1_10073 s B ec53842_526_1_2946 ec53842_526_1_5279 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_10065 s B) (ec53842_526_1_10066 s B) (ec53842_526_1_10054 s B) ec53842_526_1_1437 ec53842_526_1_1814 (ec53842_526_1_10055 s B (nat_lit 1) (ec53842_526_1_10066 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_10064 s B)) (ec53842_526_1_10067 s B ec53842_526_1_455 (ec53842_526_1_10054 s B) (ec53842_526_1_10068 s B) (ec53842_526_1_10063 s B)) (ec53842_526_1_6928 s B (ec53842_526_1_10060 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_10060 s B) (ec53842_526_1_6750 s B) h) (ec53842_526_1_7370 s B hB))) (ec53842_526_1_10073 s B ec53842_526_1_3820 ec53842_526_1_4226 Bool.false Bool.false (ec53842_526_1_10072 s B (ec53842_526_1_7070 s B) (ec53842_526_1_10066 s B) ec53842_526_1_3020 ec53842_526_1_1409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_10065 s B) (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_1584 ec53842_526_1_1698 (ec53842_526_1_10055 s B ec53842_526_1_110 (ec53842_526_1_6779 s) (ec53842_526_1_10052 s B) (ec53842_526_1_10058 s B)) (ec53842_526_1_10055 s B ec53842_526_1_203 (ec53842_526_1_6445 B) (ec53842_526_1_10051 s B) (ec53842_526_1_10069 s B))) (ec53842_526_1_10067 s B (nat_lit 1) (ec53842_526_1_10066 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_10064 s B)) (ec53842_526_1_7669 s B hB)) (ec53842_526_1_10062 s B (ec53842_526_1_10054 s B) (ec53842_526_1_7044 s B) ec53842_526_1_1797 ec53842_526_1_3349 (ec53842_526_1_10055 s B ec53842_526_1_455 (ec53842_526_1_10054 s B) (ec53842_526_1_10068 s B) (ec53842_526_1_10063 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_10065 s B) (ec53842_526_1_6760 s) (ec53842_526_1_6445 B) ec53842_526_1_1902 ec53842_526_1_1704 (ec53842_526_1_10067 s B ec53842_526_1_703 (ec53842_526_1_6760 s) (ec53842_526_1_10061 s B) (ec53842_526_1_10053 s B)) (ec53842_526_1_10067 s B ec53842_526_1_203 (ec53842_526_1_6445 B) (ec53842_526_1_10051 s B) (ec53842_526_1_10069 s B))) (ec53842_526_1_7667 s B hB)))))))) (ec53842_526_1_7765 s ec53842_526_1_1506 ec53842_526_1_2737 Bool.true Bool.false (ec53842_526_1_7773 s ec53842_526_1_1313 Bool.true (nat_lit 6044629098073145868287999999) (ec53842_526_1_7768 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1184 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7732 s)) (ec53842_526_1_9026 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7732 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_1671 ec53842_526_1_1252 (ec53842_526_1_7776 s (ec53842_526_1_6523 s) ec53842_526_1_1521 (nat_lit 30000) (ec53842_526_1_7751 s ec53842_526_1_415 (ec53842_526_1_6523 s) (ec53842_526_1_7426 s) (ec53842_526_1_8559 s))) (ec53842_526_1_7744 s ec53842_526_1_85 (ec53842_526_1_6650 s) ec53842_526_1_1022 (ec53842_526_1_8905 s)) (ec53842_526_1_6959 s)))) (ec53842_526_1_7765 s ec53842_526_1_2913 ec53842_526_1_4883 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_526_1_7732 s) (ec53842_526_1_6717 s) (ec53842_526_1_6724 s) ec53842_526_1_1425 ec53842_526_1_1641 (ec53842_526_1_7751 s ec53842_526_1_296 (ec53842_526_1_6717 s) (ec53842_526_1_7001 s) (ec53842_526_1_8728 s)) (ec53842_526_1_7766 s (ec53842_526_1_6523 s) ec53842_526_1_1569 (nat_lit 25000) (ec53842_526_1_8735 s)) (ec53842_526_1_6968 s)) (ec53842_526_1_7765 s ec53842_526_1_3944 ec53842_526_1_2924 Bool.true Bool.true (ec53842_526_1_7773 s ec53842_526_1_3815 Bool.true (nat_lit 4999) (ec53842_526_1_7768 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_1788 ec53842_526_1_2682 (ec53842_526_1_7776 s (ec53842_526_1_6726 s) ec53842_526_1_1685 (nat_lit 65536) (ec53842_526_1_7751 s ec53842_526_1_740 (ec53842_526_1_6726 s) (ec53842_526_1_7593 s) (ec53842_526_1_7752 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7732 s) (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1569 ec53842_526_1_1337 (ec53842_526_1_8735 s) (ec53842_526_1_7766 s ec53842_526_1_335 ec53842_526_1_1184 (nat_lit 1048576) (ec53842_526_1_9026 s))) (ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6697 s (ec53842_526_1_6696 s (ec53842_526_1_7331 s genericMarker))))))) (ec53842_526_1_7773 s ec53842_526_1_2768 Bool.true (nat_lit 327679999) (ec53842_526_1_7768 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1260 ec53842_526_1_1620 (ec53842_526_1_7776 s ec53842_526_1_335 ec53842_526_1_1129 (nat_lit 18446744073709551616) (ec53842_526_1_7751 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24178516392292583495434360008)) (ec53842_526_1_8961 s))) (ec53842_526_1_7744 s ec53842_526_1_740 (ec53842_526_1_6726 s) (ec53842_526_1_7593 s) (ec53842_526_1_7752 s)) (ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6869 s (ec53842_526_1_6824 s (ec53842_526_1_10056 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_6984 s (ec53842_526_1_6975 s (ec53842_526_1_6843 s (ec53842_526_1_10056 s genericMarker)))))) (ec53842_526_1_8590 s))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10082 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6832 s B (ec53842_526_1_6750 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_6832 s B (ec53842_526_1_6750 s B)) (ec53842_526_1_10074 s genericMarker B hB)

private theorem ec53842_526_1_10088 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5829 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4766 ec53842_526_1_5829) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_4766 ec53842_526_1_5829 Bool.false Bool.false (ec53842_526_1_10036 s p)

private theorem ec53842_526_1_10092 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_6511 s B (ec53842_526_1_6478 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_6511 s B (ec53842_526_1_6478 s B)) (ec53842_526_1_6832 s B (ec53842_526_1_6750 s B)) (@id (@Eq Prop (ec53842_526_1_6511 s B (ec53842_526_1_6478 s B)) (ec53842_526_1_6832 s B (ec53842_526_1_6750 s B))) (@ec53842_526_1_117 (ec53842_526_1_6511 s B) (ec53842_526_1_6832 s B) (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) (@ec53842_526_1_178 (ec53842_526_1_6442 s B) (ec53842_526_1_6802 s B) ec53842_526_1_16 (ec53842_526_1_6441 s B)) (ec53842_526_1_7503 s B))) (ec53842_526_1_10082 s genericMarker B hB)

private theorem ec53842_526_1_10214 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6830 s) (ec53842_526_1_6705 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4105 ec53842_526_1_5005) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8898 s p (ec53842_526_1_6830 s) (ec53842_526_1_6705 s) ec53842_526_1_4105 ec53842_526_1_5005 (ec53842_526_1_8889 s p (ec53842_526_1_6675 s) ec53842_526_1_4019 (nat_lit 65536) (ec53842_526_1_8874 s p ec53842_526_1_1751 (ec53842_526_1_6675 s) (ec53842_526_1_8287 s p) (ec53842_526_1_9553 s p))) (ec53842_526_1_9816 s p)

private theorem ec53842_526_1_10215 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4105 ec53842_526_1_5005) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10214 s p (ec53842_526_1_7179 s)

private theorem ec53842_526_1_10225 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.mul (Nat.succ (nat_lit 155)) ec53842_526_1_5639) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8886 s p ec53842_526_1_5639 Bool.true (nat_lit 155) (ec53842_526_1_10215 s p)

private theorem ec53842_526_1_10236 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5778 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5652 ec53842_526_1_5778) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5652 ec53842_526_1_5778 Bool.true Bool.false (ec53842_526_1_10225 s p)

private theorem ec53842_526_1_10276 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3955 ec53842_526_1_4884) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8898 s p (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_3955 ec53842_526_1_4884 (ec53842_526_1_8889 s p (ec53842_526_1_6647 s) ec53842_526_1_3917 (nat_lit 65536) (ec53842_526_1_8874 s p ec53842_526_1_1582 (ec53842_526_1_6647 s) (ec53842_526_1_8153 s p) (ec53842_526_1_9582 s p))) (ec53842_526_1_9920 s p)

private theorem ec53842_526_1_10280 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3955 ec53842_526_1_4884) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10276 s p (ec53842_526_1_7806 s genericMarker)

private theorem ec53842_526_1_10300 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.mul (Nat.succ (nat_lit 102236159999)) ec53842_526_1_5577) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8886 s p ec53842_526_1_5577 Bool.true (nat_lit 102236159999) (ec53842_526_1_10280 s genericMarker p)

private theorem ec53842_526_1_10309 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5736 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5600 ec53842_526_1_5736) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5600 ec53842_526_1_5736 Bool.true Bool.false (ec53842_526_1_10300 s genericMarker p)

private theorem ec53842_526_1_10342 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add ec53842_526_1_5957 ec53842_526_1_5977) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8530 s p ec53842_526_1_5957 ec53842_526_1_5977 Bool.true Bool.true (ec53842_526_1_8530 s p ec53842_526_1_4129 ec53842_526_1_5723 Bool.false Bool.true (ec53842_526_1_8535 s p (ec53842_526_1_6675 s) (ec53842_526_1_6657 s) ec53842_526_1_1899 ec53842_526_1_3093 (ec53842_526_1_8507 s p (nat_lit 1) (ec53842_526_1_6675 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166990868560060)) (ec53842_526_1_9423 s p)) (ec53842_526_1_8514 s p (ec53842_526_1_6522 s) ec53842_526_1_3019 (nat_lit 10000) (ec53842_526_1_9175 s p)) (ec53842_526_1_6965 s)) (ec53842_526_1_8530 s p ec53842_526_1_4260 ec53842_526_1_5155 Bool.false Bool.true (ec53842_526_1_8524 s p (ec53842_526_1_7100 s p) (ec53842_526_1_7111 s p) ec53842_526_1_2739 ec53842_526_1_2681 (ec53842_526_1_8507 s p ec53842_526_1_1095 (ec53842_526_1_7100 s p) (ec53842_526_1_7887 s p) (ec53842_526_1_9226 s p)) (ec53842_526_1_8499 s p ec53842_526_1_931 (ec53842_526_1_7111 s p) (ec53842_526_1_7671 s) (ec53842_526_1_9281 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6979 s p) (ec53842_526_1_6969 s p) (ec53842_526_1_8908 s p))) (ec53842_526_1_8518 s p ec53842_526_1_5121 Bool.true (nat_lit 9999) (ec53842_526_1_8517 s p (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_3231 ec53842_526_1_4203 (ec53842_526_1_8525 s p (ec53842_526_1_6647 s) ec53842_526_1_3110 (nat_lit 65536) (ec53842_526_1_8507 s p ec53842_526_1_1567 (ec53842_526_1_6647 s) (ec53842_526_1_8229 s p) (ec53842_526_1_9013 s p))) (ec53842_526_1_8515 s p (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_3019 ec53842_526_1_2197 (ec53842_526_1_9175 s p) (ec53842_526_1_8514 s p ec53842_526_1_335 ec53842_526_1_2076 (nat_lit 1048576) (ec53842_526_1_9422 s p))) (ec53842_526_1_7806 s genericMarker))))) (ec53842_526_1_8530 s p ec53842_526_1_5198 ec53842_526_1_5410 Bool.false Bool.true (ec53842_526_1_8524 s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6797 p) (ec53842_526_1_6698 s)) (ec53842_526_1_7100 s p) ec53842_526_1_4627 ec53842_526_1_2791 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_8502 s p) (ec53842_526_1_6797 p) (ec53842_526_1_6698 s) ec53842_526_1_2870 ec53842_526_1_3257 (ec53842_526_1_8507 s p ec53842_526_1_1262 (ec53842_526_1_6797 p) (ec53842_526_1_8043 s p) (ec53842_526_1_9176 s p)) (ec53842_526_1_8507 s p ec53842_526_1_1624 (ec53842_526_1_6698 s) (ec53842_526_1_8317 s p) (ec53842_526_1_8504 s p))) (ec53842_526_1_8499 s p ec53842_526_1_1095 (ec53842_526_1_7100 s p) (ec53842_526_1_7887 s p) (ec53842_526_1_9226 s p)) ((ec53842_526_1_7054 s p).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_8130 s genericMarker p))) (ec53842_526_1_8530 s p ec53842_526_1_4352 ec53842_526_1_4209 Bool.true Bool.false (ec53842_526_1_8518 s p ec53842_526_1_4279 Bool.true (nat_lit 655359999) (ec53842_526_1_8517 s p ec53842_526_1_543 (ec53842_526_1_6647 s) ec53842_526_1_2253 ec53842_526_1_3136 (ec53842_526_1_8525 s p ec53842_526_1_335 ec53842_526_1_2054 (nat_lit 18446744073709551616) (ec53842_526_1_8507 s p ec53842_526_1_144 ec53842_526_1_335 (ec53842_526_1_7041 s) (ec53842_526_1_9402 s p))) (ec53842_526_1_8499 s p ec53842_526_1_1567 (ec53842_526_1_6647 s) (ec53842_526_1_8229 s p) (ec53842_526_1_9013 s p)) (ec53842_526_1_9302 s genericMarker))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8502 s p) ec53842_526_1_496 (ec53842_526_1_6797 p) ec53842_526_1_2365 ec53842_526_1_2905 (ec53842_526_1_8507 s p ec53842_526_1_449 ec53842_526_1_496 (ec53842_526_1_7559 s) (ec53842_526_1_9347 s p)) (ec53842_526_1_8499 s p ec53842_526_1_1262 (ec53842_526_1_6797 p) (ec53842_526_1_8043 s p) (ec53842_526_1_9176 s p)) (ec53842_526_1_324 ec53842_526_1_335 (ec53842_526_1_6580 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec53842_526_1_335 ec53842_526_1_1696 (ec53842_526_1_6580 p) ec53842_526_1_3874 (ec53842_526_1_7216 p))))))

private theorem ec53842_526_1_10392 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5162 ec53842_526_1_5252) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5162 ec53842_526_1_5252 Bool.false Bool.false (ec53842_526_1_8886 s p ec53842_526_1_5118 Bool.false (nat_lit 155) (ec53842_526_1_8894 s p (ec53842_526_1_6480 s) (ec53842_526_1_6469 s) ec53842_526_1_3962 ec53842_526_1_3550 (ec53842_526_1_8874 s p ec53842_526_1_1627 (ec53842_526_1_6480 s) (ec53842_526_1_8224 s p) (ec53842_526_1_9570 s p)) (ec53842_526_1_9642 s p) (ec53842_526_1_6437 s))) (ec53842_526_1_8886 s p ec53842_526_1_5221 Bool.false (nat_lit 10223615) (ec53842_526_1_8894 s p (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_3813 ec53842_526_1_4043 (ec53842_526_1_8889 s p (ec53842_526_1_6522 s) ec53842_526_1_3708 (nat_lit 10000) (ec53842_526_1_8874 s p ec53842_526_1_1277 (ec53842_526_1_6522 s) (ec53842_526_1_7960 s p) (ec53842_526_1_9607 s p))) (ec53842_526_1_8872 s p ec53842_526_1_1751 (ec53842_526_1_6675 s) (ec53842_526_1_8287 s p) (ec53842_526_1_9553 s p)) (ec53842_526_1_6965 s)))

private theorem ec53842_526_1_10401 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_6240 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5916 ec53842_526_1_6240) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_5916 ec53842_526_1_6240 Bool.false Bool.true (ec53842_526_1_10392 s p)

private theorem ec53842_526_1_10403 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add ec53842_526_1_5072 ec53842_526_1_4890) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9760 s genericMarker (ec53842_526_1_8394 s ec53842_526_1_496 (ec53842_526_1_6771 s ec53842_526_1_1737) ec53842_526_1_2252 ec53842_526_1_4258 (ec53842_526_1_8389 s ec53842_526_1_211 ec53842_526_1_496 (ec53842_526_1_7003 s) (ec53842_526_1_9351 s)) (ec53842_526_1_8392 s (ec53842_526_1_6739 s) ec53842_526_1_1737 ec53842_526_1_2744 ec53842_526_1_2622 (ec53842_526_1_8374 s ec53842_526_1_1151 (ec53842_526_1_6739 s) (ec53842_526_1_7853 s) (ec53842_526_1_9201 s)) (ec53842_526_1_8399 s ec53842_526_1_1696 ec53842_526_1_2530 (nat_lit 1) (ec53842_526_1_8374 s ec53842_526_1_716 ec53842_526_1_1696 (ec53842_526_1_7540 s) (ec53842_526_1_9299 s)))) (ec53842_526_1_264 (nat_lit 1) ec53842_526_1_335 (ec53842_526_1_6529 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 295147905179352825848) ec53842_526_1_239 (ec53842_526_1_6845 s) (Nat.add ec53842_526_1_1851 ec53842_526_1_1036) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6529 s)) ec53842_526_1_434 (Nat.mul (nat_lit 2) ec53842_526_1_702) (ec53842_526_1_7835 s) (ec53842_526_1_7126 s (ec53842_526_1_6529 s) ec53842_526_1_702 (nat_lit 2) (ec53842_526_1_7051 s ec53842_526_1_142 (ec53842_526_1_6529 s) ec53842_526_1_824 (ec53842_526_1_7069 s))) (nat_lit 18446744073709551615) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_526_1_7077 s) ec53842_526_1_1851 ec53842_526_1_1036 Bool.true Bool.true (ec53842_526_1_7095 s ec53842_526_1_1680 Bool.true (nat_lit 1) (ec53842_526_1_7123 s ec53842_526_1_572 (ec53842_526_1_6708 s) ec53842_526_1_601 ec53842_526_1_841 (ec53842_526_1_7126 s ec53842_526_1_335 ec53842_526_1_382 (nat_lit 18446744073709551615) (ec53842_526_1_7051 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825848)) (ec53842_526_1_7618 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7077 s) (ec53842_526_1_6529 s) ec53842_526_1_720 (nat_lit 18446744073709551616) (ec53842_526_1_7062 s ec53842_526_1_142 (ec53842_526_1_6529 s) ec53842_526_1_824 (ec53842_526_1_7069 s))) (ec53842_526_1_9605 s genericMarker))) (ec53842_526_1_7095 s ec53842_526_1_691 Bool.true (nat_lit 18446744073709551613) (ec53842_526_1_7123 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_434 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7077 s)) (ec53842_526_1_7835 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_526_1_10482 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4939 ec53842_526_1_5087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9930 s p (ec53842_526_1_8894 s p (ec53842_526_1_6473 s) (ec53842_526_1_6690 s) ec53842_526_1_3848 ec53842_526_1_3667 (ec53842_526_1_8874 s p ec53842_526_1_1415 (ec53842_526_1_6473 s) (ec53842_526_1_8058 s p) (ec53842_526_1_9597 s p)) (ec53842_526_1_8872 s p ec53842_526_1_1206 (ec53842_526_1_6690 s) (ec53842_526_1_7891 s p) (ec53842_526_1_9621 s p)) (ec53842_526_1_6613 s).2)

private theorem ec53842_526_1_10537 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add ec53842_526_1_4349 ec53842_526_1_5813) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8398 s ec53842_526_1_4349 ec53842_526_1_5813 Bool.true Bool.true (ec53842_526_1_8400 s ec53842_526_1_4282 Bool.true (nat_lit 262143999) (ec53842_526_1_8394 s ec53842_526_1_543 (ec53842_526_1_6647 s) ec53842_526_1_2084 ec53842_526_1_3214 (ec53842_526_1_8396 s ec53842_526_1_335 ec53842_526_1_1972 (nat_lit 18446744073709551616) (ec53842_526_1_8389 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19342813113834066796347432032)) (ec53842_526_1_9397 s))) (ec53842_526_1_8374 s ec53842_526_1_1614 (ec53842_526_1_6647 s) (ec53842_526_1_8243 s) (ec53842_526_1_8383 s)) (ec53842_526_1_6851 s (ec53842_526_1_7388 s (ec53842_526_1_6876 s (ec53842_526_1_7754 s genericMarker)) (ec53842_526_1_8921 s (ec53842_526_1_9045 s (ec53842_526_1_7450 s (ec53842_526_1_8749 s (ec53842_526_1_7935 s genericMarker)) (ec53842_526_1_8677 s)))))))) (ec53842_526_1_10403 s genericMarker)

private theorem ec53842_526_1_10671 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5600 ec53842_526_1_5736) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10309 s genericMarker p (ec53842_526_1_9882 s p)

private theorem ec53842_526_1_10674 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_6099 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_6124 ec53842_526_1_6099) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_6124 ec53842_526_1_6099 Bool.true Bool.true (ec53842_526_1_10671 s genericMarker p)

private theorem ec53842_526_1_10695 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8502 s p) (Nat.add ec53842_526_1_5988 ec53842_526_1_6236) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_9978 s p (ec53842_526_1_10342 s genericMarker p)

private theorem ec53842_526_1_10697 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8386 s) (Nat.add ec53842_526_1_5983 ec53842_526_1_6027) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8398 s ec53842_526_1_5983 ec53842_526_1_6027 Bool.true Bool.true (ec53842_526_1_8398 s ec53842_526_1_4265 ec53842_526_1_5747 Bool.false Bool.true (ec53842_526_1_8402 s (ec53842_526_1_6677 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec53842_526_1_6522 s)) ec53842_526_1_2126 ec53842_526_1_3251 (ec53842_526_1_8389 s ec53842_526_1_14 (ec53842_526_1_6677 s) ec53842_526_1_909 (ec53842_526_1_9375 s)) (ec53842_526_1_8399 s (ec53842_526_1_6522 s) ec53842_526_1_3057 (nat_lit 6000) (ec53842_526_1_9110 s)) (ec53842_526_1_6468 s ec53842_526_1_229 (@Eq.refl Bool Bool.true)).2.2.1) (ec53842_526_1_8398 s ec53842_526_1_4364 ec53842_526_1_5181 Bool.false Bool.true (ec53842_526_1_8401 s (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_3241 ec53842_526_1_2295 (ec53842_526_1_8396 s (ec53842_526_1_6522 s) ec53842_526_1_3123 (nat_lit 10000) (ec53842_526_1_8389 s ec53842_526_1_1574 (ec53842_526_1_6522 s) (ec53842_526_1_8185 s) (ec53842_526_1_8963 s))) (ec53842_526_1_8374 s ec53842_526_1_413 (ec53842_526_1_6675 s) (ec53842_526_1_7204 s) (ec53842_526_1_9327 s)) (ec53842_526_1_6965 s)) (ec53842_526_1_8400 s ec53842_526_1_5143 Bool.true (nat_lit 3999) (ec53842_526_1_8394 s (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_3331 ec53842_526_1_4229 (ec53842_526_1_8396 s (ec53842_526_1_6647 s) ec53842_526_1_3249 (nat_lit 65536) (ec53842_526_1_8389 s ec53842_526_1_1614 (ec53842_526_1_6647 s) (ec53842_526_1_8243 s) (ec53842_526_1_8383 s))) (ec53842_526_1_8392 s (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_3057 ec53842_526_1_2104 (ec53842_526_1_9110 s) (ec53842_526_1_8399 s ec53842_526_1_335 ec53842_526_1_1911 (nat_lit 1048576) (ec53842_526_1_9413 s))) (ec53842_526_1_7807 s genericMarker))))) (ec53842_526_1_10537 s genericMarker)

private theorem ec53842_526_1_10753 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6854 s) (ec53842_526_1_7111 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 48357032784585166990868560060) ec53842_526_1_1760 (ec53842_526_1_8448 s p) (Nat.add ec53842_526_1_5988 ec53842_526_1_6236) (ec53842_526_1_6854 s) (ec53842_526_1_7111 s p) (Nat.add ec53842_526_1_2168 ec53842_526_1_2604) (ec53842_526_1_1847 ec53842_526_1_931) (ec53842_526_1_8515 s p (ec53842_526_1_6672 s) ec53842_526_1_1811 ec53842_526_1_2168 ec53842_526_1_2604 (ec53842_526_1_8499 s p ec53842_526_1_265 (ec53842_526_1_6672 s) (ec53842_526_1_7258 s) (ec53842_526_1_9378 s p)) (ec53842_526_1_8514 s p ec53842_526_1_1696 ec53842_526_1_2492 (nat_lit 8) (ec53842_526_1_8499 s p ec53842_526_1_608 ec53842_526_1_1696 (ec53842_526_1_7624 s) (ec53842_526_1_9319 s p)))) (ec53842_526_1_8507 s p ec53842_526_1_931 (ec53842_526_1_7111 s p) (ec53842_526_1_7671 s) (ec53842_526_1_9281 s p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_10695 s genericMarker p)

private theorem ec53842_526_1_10755 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4766 ec53842_526_1_5829) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10088 s p (ec53842_526_1_10482 s p)

private theorem ec53842_526_1_10759 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6979 s p) (ec53842_526_1_6636 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6979 s p) (ec53842_526_1_6636 s)) (ec53842_526_1_7111 s p) (ec53842_526_1_6854 s) (ec53842_526_1_187 (nat_lit 8) (ec53842_526_1_6979 s p) (ec53842_526_1_6469 s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6969 s p) (ec53842_526_1_6979 s p) (ec53842_526_1_8130 s genericMarker p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6979 s p) (ec53842_526_1_6969 s p) (ec53842_526_1_8908 s p)))) (ec53842_526_1_10753 s genericMarker p)

private theorem ec53842_526_1_10760 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6636 s) (ec53842_526_1_6979 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_526_1_6979 s p) (ec53842_526_1_6636 s) (ec53842_526_1_10759 s genericMarker p)

private theorem ec53842_526_1_10840 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_6012 ec53842_526_1_6058) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9950 s p (ec53842_526_1_10755 s p)

private theorem ec53842_526_1_10843 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_3645 ec53842_526_1_3350) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_9935 s p (ec53842_526_1_10760 s genericMarker p)

private theorem ec53842_526_1_10844 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) ec53842_526_1_5302 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4882 ec53842_526_1_5302) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p ec53842_526_1_4882 ec53842_526_1_5302 Bool.true Bool.true (ec53842_526_1_10843 s genericMarker p)

private theorem ec53842_526_1_10905 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → Not (ec53842_526_1_6635 s (ec53842_526_1_6978 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (h : Not (ec53842_526_1_6635 s (ec53842_526_1_6978 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 19342813113834066796347432032) ec53842_526_1_1732 (ec53842_526_1_8325 s) (Nat.add ec53842_526_1_6090 ec53842_526_1_6250) (ec53842_526_1_8398 s ec53842_526_1_6090 ec53842_526_1_6250 Bool.true Bool.true (ec53842_526_1_8398 s ec53842_526_1_5359 ec53842_526_1_5749 Bool.true Bool.false (ec53842_526_1_8398 s ec53842_526_1_4397 ec53842_526_1_3947 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_8386 s) (ec53842_526_1_7206 s) (ec53842_526_1_6720 s) ec53842_526_1_2635 ec53842_526_1_2994 (ec53842_526_1_8389 s ec53842_526_1_958 (ec53842_526_1_7206 s) (ec53842_526_1_7612 s) (ec53842_526_1_9251 s)) (ec53842_526_1_8374 s ec53842_526_1_1410 (ec53842_526_1_6720 s) (ec53842_526_1_8088 s) (ec53842_526_1_9109 s)) (ec53842_526_1_324 (ec53842_526_1_7116 s) (ec53842_526_1_6493 s) (ec53842_526_1_9712 s genericMarker) (ec53842_526_1_1128 (ec53842_526_1_7911 s) (Nat.add ec53842_526_1_4454 ec53842_526_1_3906) (ec53842_526_1_7116 s) (ec53842_526_1_6493 s) ec53842_526_1_1314 ec53842_526_1_1673 (ec53842_526_1_7922 s ec53842_526_1_114 (ec53842_526_1_7116 s) (ec53842_526_1_7227 s) (ec53842_526_1_9034 s)) (ec53842_526_1_7928 s ec53842_526_1_590 (ec53842_526_1_6493 s) (ec53842_526_1_7832 s) (ec53842_526_1_7924 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_7933 s ec53842_526_1_4454 ec53842_526_1_3906 Bool.false Bool.true (ec53842_526_1_7933 s ec53842_526_1_2720 ec53842_526_1_2974 Bool.false Bool.false (ec53842_526_1_7930 s (ec53842_526_1_6755 s) (ec53842_526_1_6681 s) ec53842_526_1_1485 ec53842_526_1_1553 (ec53842_526_1_7928 s ec53842_526_1_224 (ec53842_526_1_6755 s) (ec53842_526_1_7620 s) (ec53842_526_1_8915 s)) (ec53842_526_1_7922 s ec53842_526_1_487 (ec53842_526_1_6681 s) (ec53842_526_1_7710 s) (ec53842_526_1_8666 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6609 s) (ec53842_526_1_6495 s) (ec53842_526_1_312 (ec53842_526_1_6455 s)))) (ec53842_526_1_7930 s (ec53842_526_1_6681 s) (ec53842_526_1_6493 s) ec53842_526_1_1527 ec53842_526_1_1646 (ec53842_526_1_7928 s ec53842_526_1_487 (ec53842_526_1_6681 s) (ec53842_526_1_7710 s) (ec53842_526_1_8666 s)) (ec53842_526_1_7922 s ec53842_526_1_590 (ec53842_526_1_6493 s) (ec53842_526_1_7832 s) (ec53842_526_1_7924 s)) (ec53842_526_1_659 (ec53842_526_1_6455 s) ec53842_526_1_784).2)) (ec53842_526_1_7933 s ec53842_526_1_2164 ec53842_526_1_2322 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_526_1_7927 s) (ec53842_526_1_7116 s) (ec53842_526_1_7114 s) ec53842_526_1_1284 ec53842_526_1_1090 (ec53842_526_1_7928 s ec53842_526_1_114 (ec53842_526_1_7116 s) (ec53842_526_1_7227 s) (ec53842_526_1_9034 s)) (ec53842_526_1_7922 s (nat_lit 1) (ec53842_526_1_7114 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_526_1_9067 s)) ((ec53842_526_1_7079 s).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6514 s)).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7927 s) (ec53842_526_1_7114 s) (ec53842_526_1_6755 s) ec53842_526_1_1145 ec53842_526_1_1380 (ec53842_526_1_7928 s (nat_lit 1) (ec53842_526_1_7114 s) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_526_1_9067 s)) (ec53842_526_1_7922 s ec53842_526_1_224 (ec53842_526_1_6755 s) (ec53842_526_1_7620 s) (ec53842_526_1_8915 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_526_1_6978 s) (ec53842_526_1_6609 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_6609 s) (ec53842_526_1_6978 s) h) ((ec53842_526_1_7079 s).1 (ec53842_526_1_7658 s))))))))) (ec53842_526_1_8398 s ec53842_526_1_2282 ec53842_526_1_2313 Bool.true Bool.false (ec53842_526_1_8400 s ec53842_526_1_2075 Bool.true (nat_lit 4835703278458516694630399998) (ec53842_526_1_8394 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1911 (ec53842_526_1_8397 s) (ec53842_526_1_9413 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_8401 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_496 (nat_lit 0) ec53842_526_1_2249 (ec53842_526_1_8397 s) (ec53842_526_1_8374 s ec53842_526_1_211 ec53842_526_1_496 (ec53842_526_1_7003 s) (ec53842_526_1_9351 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)))) (ec53842_526_1_8398 s ec53842_526_1_3811 ec53842_526_1_5369 Bool.false Bool.false (ec53842_526_1_8402 s ec53842_526_1_1696 ec53842_526_1_335 ec53842_526_1_2531 ec53842_526_1_1911 (ec53842_526_1_8389 s ec53842_526_1_716 ec53842_526_1_1696 (ec53842_526_1_7540 s) (ec53842_526_1_9299 s)) (ec53842_526_1_9413 s) ec53842_526_1_2445) (ec53842_526_1_8398 s ec53842_526_1_4171 ec53842_526_1_4219 Bool.false Bool.false (ec53842_526_1_8402 s (ec53842_526_1_6720 s) (ec53842_526_1_6677 s) ec53842_526_1_2986 ec53842_526_1_2121 (ec53842_526_1_8389 s ec53842_526_1_1410 (ec53842_526_1_6720 s) (ec53842_526_1_8088 s) (ec53842_526_1_9109 s)) (ec53842_526_1_8374 s ec53842_526_1_14 (ec53842_526_1_6677 s) ec53842_526_1_909 (ec53842_526_1_9375 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6493 s) (ec53842_526_1_6531 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_229))) (ec53842_526_1_8401 s (ec53842_526_1_6675 s) (ec53842_526_1_6918 s) ec53842_526_1_2399 ec53842_526_1_2833 (ec53842_526_1_8389 s ec53842_526_1_413 (ec53842_526_1_6675 s) (ec53842_526_1_7204 s) (ec53842_526_1_9327 s)) (ec53842_526_1_8374 s ec53842_526_1_1248 (ec53842_526_1_6918 s) (ec53842_526_1_7950 s) (ec53842_526_1_9160 s)) (ec53842_526_1_8613 s))))) (ec53842_526_1_10697 s genericMarker)) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10908 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_6635 s (ec53842_526_1_6978 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ @Classical.byContradiction (ec53842_526_1_6635 s (ec53842_526_1_6978 s)) (ec53842_526_1_10905 s genericMarker)

private theorem ec53842_526_1_10909 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_6489 s (ec53842_526_1_6616 s p B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @Eq.mpr (ec53842_526_1_6489 s (ec53842_526_1_6616 s p B)) (ec53842_526_1_6635 s (ec53842_526_1_6978 s)) (@id (@Eq Prop (ec53842_526_1_6489 s (ec53842_526_1_6616 s p B)) (ec53842_526_1_6635 s (ec53842_526_1_6978 s))) (@ec53842_526_1_117 (ec53842_526_1_6489 s) (ec53842_526_1_6635 s) (ec53842_526_1_6616 s p B) (ec53842_526_1_6978 s) (@ec53842_526_1_178 (ec53842_526_1_6446 s) (ec53842_526_1_6609 s) ec53842_526_1_16 (@ec53842_526_1_80 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s) (ec53842_526_1_6477 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth_def s))) (@ec53842_526_1_29 (ec53842_526_1_544 (ec53842_526_1_6710 s p B)) (ec53842_526_1_6641 s) (@ec53842_526_1_170 (ec53842_526_1_6710 s p B) (ec53842_526_1_6602 s) ec53842_526_1_544 (ec53842_526_1_7167 s p B)) (ec53842_526_1_6529 s)))) (ec53842_526_1_10908 s genericMarker)

private theorem ec53842_526_1_10911 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_4882 ec53842_526_1_5302) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10844 s genericMarker p (ec53842_526_1_8898 s p (ec53842_526_1_6690 s) (ec53842_526_1_6916 s) ec53842_526_1_3623 ec53842_526_1_4384 (ec53842_526_1_8874 s p ec53842_526_1_1206 (ec53842_526_1_6690 s) (ec53842_526_1_7891 s p) (ec53842_526_1_9621 s p)) (ec53842_526_1_8872 s p ec53842_526_1_2599 (ec53842_526_1_6916 s) (ec53842_526_1_8714 s p) (ec53842_526_1_9295 s p)) (ec53842_526_1_264 (nat_lit 0) (ec53842_526_1_6526 s) (ec53842_526_1_6747 s) (ec53842_526_1_6613 s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec53842_526_1_882 (ec53842_526_1_7513 s) (Nat.add ec53842_526_1_4341 ec53842_526_1_4207) (ec53842_526_1_6526 s) (ec53842_526_1_6747 s) ec53842_526_1_1314 ec53842_526_1_1485 (ec53842_526_1_7541 s ec53842_526_1_114 (ec53842_526_1_6526 s) ec53842_526_1_849 (ec53842_526_1_8671 s)) (ec53842_526_1_7532 s ec53842_526_1_224 (ec53842_526_1_6747 s) (ec53842_526_1_6667 s) (ec53842_526_1_8565 s)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7551 s ec53842_526_1_4341 ec53842_526_1_4207 Bool.true Bool.false (ec53842_526_1_7551 s ec53842_526_1_1272 ec53842_526_1_3859 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_526_1_7537 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7537 s)) (ec53842_526_1_7541 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_526_1_8743 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (ec53842_526_1_7556 s (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_2998 ec53842_526_1_1380 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_526_1_7537 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_1527 ec53842_526_1_1673 (ec53842_526_1_7532 s ec53842_526_1_487 (ec53842_526_1_6607 s) (ec53842_526_1_7203 s) (ec53842_526_1_8137 s)) (ec53842_526_1_7532 s ec53842_526_1_590 ec53842_526_1_563 (ec53842_526_1_7472 s) (ec53842_526_1_7534 s))) (ec53842_526_1_7541 s ec53842_526_1_224 (ec53842_526_1_6747 s) (ec53842_526_1_6667 s) (ec53842_526_1_8565 s)) (ec53842_526_1_6684 s))) (ec53842_526_1_7551 s ec53842_526_1_2595 ec53842_526_1_2637 Bool.false Bool.false (ec53842_526_1_7556 s (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ec53842_526_1_1284 ec53842_526_1_1553 (ec53842_526_1_7532 s ec53842_526_1_114 (ec53842_526_1_6526 s) ec53842_526_1_849 (ec53842_526_1_8671 s)) (ec53842_526_1_7541 s ec53842_526_1_487 (ec53842_526_1_6607 s) (ec53842_526_1_7203 s) (ec53842_526_1_8137 s)) (ec53842_526_1_6506 s)) (ec53842_526_1_7556 s ec53842_526_1_335 ec53842_526_1_563 ec53842_526_1_1145 ec53842_526_1_1646 (ec53842_526_1_7532 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec53842_526_1_8743 s)) (ec53842_526_1_7541 s ec53842_526_1_590 ec53842_526_1_563 (ec53842_526_1_7472 s) (ec53842_526_1_7534 s)) ec53842_526_1_1820))))))

private theorem ec53842_526_1_10967 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_5027 ec53842_526_1_5889) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10047 s genericMarker p (ec53842_526_1_10911 s genericMarker p)

private theorem ec53842_526_1_11003 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add ec53842_526_1_6124 ec53842_526_1_6099) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10674 s genericMarker p (ec53842_526_1_10967 s genericMarker p)

private theorem ec53842_526_1_11178 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8871 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8898 s p

private theorem ec53842_526_1_11180 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8871 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8895 s p

private theorem ec53842_526_1_11182 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2987 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8872 s p

private theorem ec53842_526_1_11184 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) ec53842_526_1_2025 (ec53842_526_1_8563 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9535 s p

private theorem ec53842_526_1_11185 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 494383734089009466610515255009216960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 494383734089009466610515255009216960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 494383734089009466610515255009216960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2987 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8874 s p

private theorem ec53842_526_1_11187 :
    ∀ (s : Nat) (p : Nat.Primes), Not (ec53842_526_1_7042 s (ec53842_526_1_7187 s p)) → @LT.lt Real Real.instLT (ec53842_526_1_11183 s p) (ec53842_526_1_7005 s) :=
  fun (s : Nat) (p : Nat.Primes) (h : Not (ec53842_526_1_7042 s (ec53842_526_1_7187 s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_526_1_7005 s) (ec53842_526_1_11183 s p) h

private theorem ec53842_526_1_11188 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), Not (ec53842_526_1_7042 s (ec53842_526_1_7187 s p)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (h : Not (ec53842_526_1_7042 s (ec53842_526_1_7187 s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 24173680689014124978735173160) ec53842_526_1_853 (ec53842_526_1_7700 s) (Nat.add ec53842_526_1_4723 ec53842_526_1_5367) (ec53842_526_1_7777 s ec53842_526_1_4723 ec53842_526_1_5367 Bool.true Bool.true (ec53842_526_1_7777 s ec53842_526_1_2789 ec53842_526_1_3531 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_526_1_7748 s) (ec53842_526_1_6683 s) (ec53842_526_1_6522 s) ec53842_526_1_1451 ec53842_526_1_1557 (ec53842_526_1_7738 s ec53842_526_1_309 (ec53842_526_1_6683 s) (ec53842_526_1_7027 s) (ec53842_526_1_8727 s)) (ec53842_526_1_8731 s) (ec53842_526_1_324 (ec53842_526_1_6473 s) (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6472 s) (ec53842_526_1_6473 s) ((ec53842_526_1_6900 s).1 (ec53842_526_1_7475 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6438 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 494383734089009466610515255009216960) ec53842_526_1_2987 (ec53842_526_1_8865 s p) (Nat.add ec53842_526_1_6330 ec53842_526_1_6358) (ec53842_526_1_6473 s) (ec53842_526_1_140 s) (ec53842_526_1_3035 ec53842_526_1_1415) (ec53842_526_1_3050 ec53842_526_1_686) (ec53842_526_1_11182 s p ec53842_526_1_1415 (ec53842_526_1_6473 s) (ec53842_526_1_8058 s p) (ec53842_526_1_9597 s p)) (ec53842_526_1_11185 s p ec53842_526_1_686 (ec53842_526_1_140 s) (ec53842_526_1_7708 s p) (ec53842_526_1_9643 s p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11180 s p ec53842_526_1_6330 ec53842_526_1_6358 Bool.true Bool.true (ec53842_526_1_11180 s p ec53842_526_1_6201 ec53842_526_1_6259 Bool.true Bool.false (ec53842_526_1_11180 s p ec53842_526_1_5739 ec53842_526_1_5997 Bool.true Bool.false (ec53842_526_1_11180 s p ec53842_526_1_5416 ec53842_526_1_3365 Bool.true Bool.true (ec53842_526_1_11178 s p (ec53842_526_1_11181 s p) (ec53842_526_1_7091 s) ec53842_526_1_4509 ec53842_526_1_4100 (ec53842_526_1_11185 s p ec53842_526_1_2878 (ec53842_526_1_11181 s p) (ec53842_526_1_8782 s p) (ec53842_526_1_8869 s p)) (ec53842_526_1_11182 s p ec53842_526_1_1908 (ec53842_526_1_7091 s) (ec53842_526_1_11179 s p) (ec53842_526_1_11184 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_526_1_11183 s p) (ec53842_526_1_7005 s) (ec53842_526_1_11187 s p h) (ec53842_526_1_7663 s p (ec53842_526_1_7676 s p (ec53842_526_1_9230 s p) (ec53842_526_1_9052 s p)) (ec53842_526_1_7840 s p)))) (ec53842_526_1_8886 s p ec53842_526_1_3255 Bool.true (nat_lit 123595933522252366538726178652422143) (ec53842_526_1_11178 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3068 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_8871 s p)) (ec53842_526_1_9692 s p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec53842_526_1_9923 s p)) (ec53842_526_1_10840 s p)) (ec53842_526_1_11180 s p ec53842_526_1_6302 ec53842_526_1_6284 Bool.true Bool.true (ec53842_526_1_10401 s p (ec53842_526_1_11180 s p ec53842_526_1_5426 ec53842_526_1_6147 Bool.false Bool.true (ec53842_526_1_8894 s p (ec53842_526_1_11186 s p) (ec53842_526_1_11177 s p) ec53842_526_1_4284 ec53842_526_1_4332 (ec53842_526_1_11185 s p ec53842_526_1_2388 (ec53842_526_1_11186 s p) (ec53842_526_1_8625 s p) (ec53842_526_1_9448 s p)) (ec53842_526_1_11182 s p ec53842_526_1_2542 (ec53842_526_1_11177 s p) (ec53842_526_1_8674 s p) (ec53842_526_1_9388 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_7219 s p) (ec53842_526_1_7247 s p) (ec53842_526_1_9036 s p))) (ec53842_526_1_10236 s p (ec53842_526_1_8896 s p (ec53842_526_1_7091 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6482 s) (ec53842_526_1_6931 s)) ec53842_526_1_4088 ec53842_526_1_5366 (ec53842_526_1_11185 s p ec53842_526_1_1908 (ec53842_526_1_7091 s) (ec53842_526_1_11179 s p) (ec53842_526_1_11184 s p)) (ec53842_526_1_8883 s p (ec53842_526_1_6482 s) (ec53842_526_1_6931 s) ec53842_526_1_4155 ec53842_526_1_4222 (ec53842_526_1_11182 s p ec53842_526_1_2025 (ec53842_526_1_6482 s) (ec53842_526_1_8563 s p) (ec53842_526_1_9522 s p)) (ec53842_526_1_11182 s p ec53842_526_1_2161 (ec53842_526_1_6931 s) (ec53842_526_1_8586 s p) (ec53842_526_1_9496 s p))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_526_1_2410 s) (ec53842_526_1_6763 s)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11183 s p) (ec53842_526_1_7005 s) (ec53842_526_1_7214 s p) (ec53842_526_1_11187 s p h))))))) (ec53842_526_1_11003 s genericMarker p)))))) (ec53842_526_1_7777 s ec53842_526_1_1517 ec53842_526_1_2490 Bool.true Bool.false (ec53842_526_1_7760 s ec53842_526_1_1249 Bool.true (nat_lit 6043420172253531239114342399) (ec53842_526_1_7761 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1139 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_526_1_7748 s)) (ec53842_526_1_9027 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec53842_526_1_7769 s (ec53842_526_1_6734 s) (ec53842_526_1_6683 s) ec53842_526_1_1310 ec53842_526_1_1464 (ec53842_526_1_7738 s ec53842_526_1_128 (ec53842_526_1_6734 s) ec53842_526_1_932 (ec53842_526_1_8906 s)) (ec53842_526_1_7737 s ec53842_526_1_309 (ec53842_526_1_6683 s) (ec53842_526_1_7027 s) (ec53842_526_1_8727 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6438 s))))) (ec53842_526_1_7777 s ec53842_526_1_2742 ec53842_526_1_4881 Bool.false Bool.true (ec53842_526_1_7769 s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5000) (ec53842_526_1_6522 s)) (ec53842_526_1_6734 s) ec53842_526_1_1701 ec53842_526_1_1245 (ec53842_526_1_7771 s (ec53842_526_1_6522 s) ec53842_526_1_1575 (nat_lit 5000) (ec53842_526_1_7738 s ec53842_526_1_393 (ec53842_526_1_6522 s) (ec53842_526_1_7437 s) (ec53842_526_1_8557 s))) (ec53842_526_1_7737 s ec53842_526_1_128 (ec53842_526_1_6734 s) ec53842_526_1_932 (ec53842_526_1_8906 s)) (ec53842_526_1_6900 s).2.1) (ec53842_526_1_7777 s ec53842_526_1_3946 ec53842_526_1_2933 Bool.true Bool.true (ec53842_526_1_7760 s ec53842_526_1_3845 Bool.true (nat_lit 4998) (ec53842_526_1_7761 s (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_1773 ec53842_526_1_2676 (ec53842_526_1_7771 s (ec53842_526_1_6647 s) ec53842_526_1_1681 (nat_lit 65536) (ec53842_526_1_7738 s ec53842_526_1_620 (ec53842_526_1_6647 s) (ec53842_526_1_7600 s) (ec53842_526_1_7741 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_526_1_7748 s) (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_1557 ec53842_526_1_1346 (ec53842_526_1_8731 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_526_1_7748 s) ec53842_526_1_335 ec53842_526_1_1139 (nat_lit 1048576) (ec53842_526_1_9027 s))) (ec53842_526_1_7806 s genericMarker))) (ec53842_526_1_7760 s ec53842_526_1_2716 Bool.true (nat_lit 327614463) (ec53842_526_1_7761 s ec53842_526_1_543 (ec53842_526_1_6647 s) ec53842_526_1_1250 ec53842_526_1_1688 (ec53842_526_1_7771 s ec53842_526_1_335 ec53842_526_1_1196 (nat_lit 18446744073709551616) (ec53842_526_1_7738 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24173680689014124978735173160)) (ec53842_526_1_8960 s))) (ec53842_526_1_7737 s ec53842_526_1_620 (ec53842_526_1_6647 s) (ec53842_526_1_7600 s) (ec53842_526_1_7741 s)) (ec53842_526_1_9302 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11189 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_7042 s (ec53842_526_1_7187 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ @Classical.byContradiction (ec53842_526_1_7042 s (ec53842_526_1_7187 s p)) (ec53842_526_1_11188 s genericMarker p)

private theorem ec53842_526_1_11190 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_6947 s (ec53842_526_1_6530 s p) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ @Eq.mpr (ec53842_526_1_6947 s (ec53842_526_1_6530 s p)) (ec53842_526_1_7042 s (ec53842_526_1_7187 s p)) (@id (@Eq Prop (ec53842_526_1_6947 s (ec53842_526_1_6530 s p)) (ec53842_526_1_7042 s (ec53842_526_1_7187 s p))) (@ec53842_526_1_117 (ec53842_526_1_6947 s) (ec53842_526_1_7042 s) (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) (@ec53842_526_1_178 (ec53842_526_1_6842 s) (ec53842_526_1_7005 s) ec53842_526_1_16 (@ec53842_526_1_91 (ec53842_526_1_6558 s) (ec53842_526_1_6763 s) (ec53842_526_1_6448 s) (ec53842_526_1_7672 s))) (ec53842_526_1_8103 s p))) (ec53842_526_1_11189 s genericMarker p)

private theorem ec53842_526_1_11420 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p)))) (OAI.NumberTheory.Transcendence.LoopD.overhead s B) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11419_s841 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11190 s genericMarker p)

private theorem ec53842_526_1_11421 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.LoopD.overhead s B) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11420 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11394_s841 s genericMarker p hp B hB)

private theorem ec53842_526_1_11422 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.lastWidth s)) (OAI.NumberTheory.Transcendence.Mobile.Config.planeCount (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11421 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_10092 s genericMarker B hB)

private theorem ec53842_526_1_11423_s841_oai :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.primary s p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11422 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_10909 s genericMarker p B)

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11423_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.ec53842_526_1_11423_s841_oai
