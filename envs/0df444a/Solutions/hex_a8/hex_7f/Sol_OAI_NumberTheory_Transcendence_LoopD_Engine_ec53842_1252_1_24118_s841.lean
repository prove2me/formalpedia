-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24118_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:55:27.196591+00:00
-- url     : https://prove2.me/submissions/b1589c7f-a194-4c3a-addb-b5c23ada6d4f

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
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_24.hex_21.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_17750_s841
import Theorems.hex_f1.hex_fa.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18250_s841
import Theorems.hex_2e.hex_cb.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18435_s841
import Theorems.hex_2a.hex_cb.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18753_s841
import Theorems.hex_3e.hex_c7.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18754_s841
import Theorems.hex_28.hex_c5.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19159_s841
import Theorems.hex_6b.hex_2c.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22222_s841
import Theorems.hex_2a.hex_4b.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_22538_s841
import Theorems.hex_8d.hex_2c.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23001_s841
import Theorems.hex_55.hex_f1.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23400_s841
import Theorems.hex_0d.hex_84.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23402_s841
import Theorems.hex_39.hex_3f.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23442_s841
import Theorems.hex_c8.hex_7d.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23516_s841
import Theorems.hex_b6.hex_27.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_23862_s841
import Theorems.hex_d1.hex_4a.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_24117_s841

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

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl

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

private theorem pos {n d : Nat} (h : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    0 < (n : ℝ) ∧ 0 < (d : ℝ) :=
  ⟨Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1),
   Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).2)⟩

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

private theorem Kpow (b : Bool) (n k : Nat) :
    L b ↑(n ^ k : Nat) = k ⋆ₗ K b n 1 := by
  simp [K, L_eq, Real.log_pow, RealTerm.scale, mul_div_assoc]

theorem Kpower (b : Bool) (n k u : Nat) (e : n.beq (u ^ k) = true) :
    K b n 1 = k ⋆ₗ K b u 1 := by
  rw [Nat.eq_of_beq_eq_true e, K, Nat.cast_one, div_one, Kpow]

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_1252_1_28 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_1252_1_155 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_1252_1_208 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_1252_1_273 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_1252_1_283 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_1252_1_305 :
    ∀ {f₁ f₂ : Real → Real} {a₁ a₂ : Real}, @Eq (Real → Real) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Real (f₁ a₁) (f₂ a₂) :=
  @congr Real Real

private theorem ec53842_1252_1_332 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_1252_1_334 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_1252_1_339 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_1252_1_361 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec53842_1252_1_132 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_368 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_1252_1_332 (nat_lit 0)

private theorem ec53842_1252_1_429 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_1252_1_278 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_1252_1_278

private theorem ec53842_1252_1_438 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_497 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_514 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 s ec53842_1252_1_132 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4) ec53842_1252_1_132

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_608 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_1252_1_368 (nat_lit 64)

private theorem ec53842_1252_1_623 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_1252_1_368 (nat_lit 0)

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

private theorem ec53842_1252_1_924 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_976 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → @LE.le Real Real.instLE ec53842_1252_1_576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1282 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1335 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_1252_1_886

private theorem ec53842_1252_1_1809 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1819 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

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

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_3593 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_576 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 ec53842_1252_1_576) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_2813 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_1252_1_2813 ec53842_1252_1_576

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4677 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_664 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4685 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_664 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4694 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_664 ec53842_1252_1_3912 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4705 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 317544) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 317544) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 317544) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912

private theorem ec53842_1252_1_4731 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4687 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4687 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4766 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4829 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4687 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_4687

private theorem ec53842_1252_1_4864 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_1252_1_4813 → @LE.le Real Real.instLE x ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_1252_1_4813

private theorem ec53842_1252_1_4867 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_1252_1_4813 → @LE.le Real Real.instLE y ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_1252_1_4813

private theorem ec53842_1252_1_4870 :
    @LE.le Real Real.instLE ec53842_1252_1_4813 ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_1252_1_4813

private theorem ec53842_1252_1_4977 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4993 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 n x → @LT.lt Real Real.instLT ec53842_1252_1_4813 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_1252_1_4813

private theorem ec53842_1252_1_4994 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_1252_1_4813 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_1252_1_4813) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_1252_1_4813) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_1252_1_4813 (nat_lit 1048576)

private theorem ec53842_1252_1_4996 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 → @LT.lt Real Real.instLT ec53842_1252_1_4813 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813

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

private theorem ec53842_1252_1_5802 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_1164 ec53842_1252_1_5025 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5830 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5839 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26296400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26296400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26296400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1164 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025

private theorem ec53842_1252_1_5883 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5886 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5888 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5894 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5895 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5853

private theorem ec53842_1252_1_5901 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_672 ec53842_1252_1_5328 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5931 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_733 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_5954 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5981 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_672 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_5992 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6000 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_733 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6001 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_672 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328

private theorem ec53842_1252_1_6018 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_733 ec53842_1252_1_5320 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320

private theorem ec53842_1252_1_6026 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5994 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5994 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6027 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6028 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5994

private theorem ec53842_1252_1_6030 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5988

private theorem ec53842_1252_1_6035 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5988 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5988

private theorem ec53842_1252_1_6404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  ec53842_1252_1_755 ec53842_1252_1_5910

private theorem ec53842_1252_1_6414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_378 ec53842_1252_1_5910 :=
  ec53842_1252_1_803 ec53842_1252_1_5910

private theorem ec53842_1252_1_6424 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  ec53842_1252_1_789 ec53842_1252_1_5910

private theorem ec53842_1252_1_6982 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) ec53842_1252_1_1654 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5853 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576)) (Nat.mul n ec53842_1252_1_1654) :=
  ec53842_1252_1_5888 ec53842_1252_1_576 ec53842_1252_1_1654

private theorem ec53842_1252_1_7169 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_753 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_753 ec53842_1252_1_6650 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7208 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_753 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7216 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 168363582464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 168363582464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 168363582464) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650

private theorem ec53842_1252_1_7222 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_7237 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_7242 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_7179

private theorem ec53842_1252_1_8481 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_399 ec53842_1252_1_2745 :=
  ec53842_1252_1_4705 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694

private theorem ec53842_1252_1_8871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_1670 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039

private theorem ec53842_1252_1_8890 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_1658 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043

private theorem ec53842_1252_1_8897 :
    @LE.le Real Real.instLE ec53842_1252_1_3971 ec53842_1252_1_4813 :=
  ec53842_1252_1_4867 ec53842_1252_1_960 ec53842_1252_1_3971 ec53842_1252_1_4870

private theorem ec53842_1252_1_9414 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_819 ec53842_1252_1_3886 :=
  ec53842_1252_1_5839 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802

private theorem ec53842_1252_1_9538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_420 ec53842_1252_1_4415 :=
  ec53842_1252_1_5954 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901

private theorem ec53842_1252_1_9543 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_377 ec53842_1252_1_4434 :=
  ec53842_1252_1_5992 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018

private theorem ec53842_1252_1_9672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 ec53842_1252_1_211 ec53842_1252_1_1601 :=
  ec53842_1252_1_4705 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481

private theorem ec53842_1252_1_9927 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_1697 :=
  ec53842_1252_1_826 ec53842_1252_1_5910 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414

private theorem ec53842_1252_1_10322 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_444 ec53842_1252_1_2728 :=
  ec53842_1252_1_7216 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186

private theorem ec53842_1252_1_10462 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_396 ec53842_1252_1_2741 :=
  ec53842_1252_1_5839 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414

private theorem ec53842_1252_1_10567 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 ec53842_1252_1_224 ec53842_1252_1_1390 :=
  ec53842_1252_1_5954 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538

private theorem ec53842_1252_1_10569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 ec53842_1252_1_91 ec53842_1252_1_1651 :=
  ec53842_1252_1_5992 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543

private theorem ec53842_1252_1_10872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 ec53842_1252_1_243 ec53842_1252_1_1759 :=
  ec53842_1252_1_5839 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462

private theorem ec53842_1252_1_10892 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 ec53842_1252_1_59 ec53842_1252_1_1501 :=
  ec53842_1252_1_7216 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322

private theorem ec53842_1252_1_11063 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1164 (nat_lit 1)) :=
  ec53842_1252_1_5830 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_1252_1_10872

private theorem ec53842_1252_1_11549 :
    @LT.lt Real Real.instLT ec53842_1252_1_3043 ec53842_1252_1_917 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec53842_1252_1_502 ec53842_1252_1_4340 (Nat.add ec53842_1252_1_1386 ec53842_1252_1_1256) ec53842_1252_1_3043 ec53842_1252_1_917 (Nat.mul (nat_lit 10) ec53842_1252_1_1127) (Nat.mul (nat_lit 7) ec53842_1252_1_752) (ec53842_1252_1_5160 ec53842_1252_1_2813 ec53842_1252_1_1127 (nat_lit 10) (ec53842_1252_1_5036 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5065 ec53842_1252_1_576 ec53842_1252_1_752 (nat_lit 7) (ec53842_1252_1_5047 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5049 ec53842_1252_1_3016 ec53842_1252_1_956 ec53842_1252_1_1386 ec53842_1252_1_1256 (ec53842_1252_1_5065 ec53842_1252_1_2813 ec53842_1252_1_1155 (nat_lit 100) (ec53842_1252_1_5047 ec53842_1252_1_133 ec53842_1252_1_2813 ec53842_1252_1_1670 ec53842_1252_1_5039)) (ec53842_1252_1_5160 ec53842_1252_1_576 ec53842_1252_1_709 (nat_lit 70) (ec53842_1252_1_5036 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_1252_1_8871)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)

private theorem ec53842_1252_1_11566 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 676) ec53842_1252_1_382 ec53842_1252_1_4484 (Nat.add ec53842_1252_1_1827 ec53842_1252_1_2804) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 (nat_lit 0) (ec53842_1252_1_597 ec53842_1252_1_244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_5034) (ec53842_1252_1_5030 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5034 ec53842_1252_1_1827 ec53842_1252_1_2804 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5034 ec53842_1252_1_1208 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5034 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_5034) (ec53842_1252_1_5042 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5034 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1139 ec53842_1252_1_1499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5034 ec53842_1252_1_576 ec53842_1252_1_683 (nat_lit 69) (ec53842_1252_1_5030 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_1252_1_8890)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5034 ec53842_1252_1_2813 ec53842_1252_1_1032 (nat_lit 100) (ec53842_1252_1_5042 ec53842_1252_1_244 ec53842_1252_1_2813 ec53842_1252_1_1658 ec53842_1252_1_5043)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1))

private theorem ec53842_1252_1_11574 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2813 ec53842_1252_1_11566

private theorem ec53842_1252_1_11637 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (ec53842_1252_1_794 ec53842_1252_1_5910 ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_4813 (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec53842_1252_1_6416) (ec53842_1252_1_6404 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_6416 ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_6416 ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_6416 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec53842_1252_1_6416) (ec53842_1252_1_6424 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_6416 ec53842_1252_1_965 ec53842_1252_1_4813 ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_6416 ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6404 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_1252_1_9927)) (ec53842_1252_1_6424 ec53842_1252_1_85 ec53842_1252_1_4813 ec53842_1252_1_1697 ec53842_1252_1_6414) (ec53842_1252_1_4994 ec53842_1252_1_576 (ec53842_1252_1_4864 ec53842_1252_1_960 ec53842_1252_1_3971 ec53842_1252_1_4870)).1)))

private theorem ec53842_1252_1_11701 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5853 (Nat.add ec53842_1252_1_4146 ec53842_1252_1_7746) (Bool.or Bool.true Bool.true) :=
  ec53842_1252_1_5894 ec53842_1252_1_4146 ec53842_1252_1_7746 Bool.true Bool.true (ec53842_1252_1_5895 ec53842_1252_1_3958 Bool.true (nat_lit 19199) (ec53842_1252_1_5883 ec53842_1252_1_998 ec53842_1252_1_562 ec53842_1252_1_2031 ec53842_1252_1_2448 (ec53842_1252_1_6982 (nat_lit 69) ec53842_1252_1_11063) (ec53842_1252_1_5886 ec53842_1252_1_327 ec53842_1252_1_2278 (nat_lit 100) (ec53842_1252_1_5844 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 1076) ec53842_1252_1_672 ec53842_1252_1_5328 (Nat.add ec53842_1252_1_3290 ec53842_1252_1_3580) ec53842_1252_1_998 ec53842_1252_1_562 (Nat.mul (nat_lit 69) ec53842_1252_1_1129) (Nat.mul (nat_lit 100) ec53842_1252_1_1996) (ec53842_1252_1_6035 ec53842_1252_1_576 ec53842_1252_1_1129 (nat_lit 69) (ec53842_1252_1_5981 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_1252_1_10567)) (ec53842_1252_1_6030 ec53842_1252_1_327 ec53842_1252_1_1996 (nat_lit 100) (ec53842_1252_1_6001 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5988 ec53842_1252_1_3290 ec53842_1252_1_3580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5988 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1363 ec53842_1252_1_1868 (ec53842_1252_1_6030 ec53842_1252_1_576 ec53842_1252_1_1100 (nat_lit 69) (ec53842_1252_1_6001 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec53842_1252_1_10567)) (ec53842_1252_1_6035 ec53842_1252_1_2813 ec53842_1252_1_1761 (nat_lit 100) (ec53842_1252_1_5981 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5988 ec53842_1252_1_3252 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_5988 ec53842_1252_1_2813 ec53842_1252_1_327 ec53842_1252_1_1615 ec53842_1252_1_2006 (ec53842_1252_1_6001 ec53842_1252_1_224 ec53842_1252_1_2813 ec53842_1252_1_1390 ec53842_1252_1_9538) (ec53842_1252_1_5981 ec53842_1252_1_420 ec53842_1252_1_327 ec53842_1252_1_4415 ec53842_1252_1_5901) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec53842_1252_1_5894 ec53842_1252_1_4324 ec53842_1252_1_5621 Bool.true Bool.false (ec53842_1252_1_5895 ec53842_1252_1_4061 Bool.true (nat_lit 99) (ec53842_1252_1_5883 ec53842_1252_1_902 ec53842_1252_1_566 ec53842_1252_1_1888 ec53842_1252_1_2645 (ec53842_1252_1_6982 (nat_lit 20493) ec53842_1252_1_11063) (ec53842_1252_1_5886 ec53842_1252_1_331 ec53842_1252_1_2475 (nat_lit 6400) (ec53842_1252_1_5844 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 317544) ec53842_1252_1_664 ec53842_1252_1_3912 (Nat.add ec53842_1252_1_3794 ec53842_1252_1_3775) ec53842_1252_1_902 ec53842_1252_1_566 (Nat.mul (nat_lit 20493) ec53842_1252_1_1262) (Nat.mul (nat_lit 6400) ec53842_1252_1_1419) (ec53842_1252_1_4829 ec53842_1252_1_576 ec53842_1252_1_1262 (nat_lit 20493) (ec53842_1252_1_4677 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_1252_1_9672)) (ec53842_1252_1_4766 ec53842_1252_1_331 ec53842_1252_1_1419 (nat_lit 6400) (ec53842_1252_1_4685 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4687 ec53842_1252_1_3794 ec53842_1252_1_3775 Bool.true Bool.false (ec53842_1252_1_4731 ec53842_1252_1_3475 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_4687 ec53842_1252_1_902 ec53842_1252_1_584 ec53842_1252_1_1398 ec53842_1252_1_2130 (ec53842_1252_1_4766 ec53842_1252_1_576 ec53842_1252_1_1017 (nat_lit 20493) (ec53842_1252_1_4685 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 317544)) ec53842_1252_1_9672)) (ec53842_1252_1_4829 ec53842_1252_1_328 ec53842_1252_1_1839 (nat_lit 12800) (ec53842_1252_1_4677 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 503944) ec53842_1252_1_733 ec53842_1252_1_5320 (Nat.add ec53842_1252_1_3559 ec53842_1252_1_3990) ec53842_1252_1_902 ec53842_1252_1_584 (Nat.mul (nat_lit 20493) ec53842_1252_1_1291) (Nat.mul (nat_lit 12800) ec53842_1252_1_1837) (ec53842_1252_1_6027 ec53842_1252_1_576 ec53842_1252_1_1291 (nat_lit 20493) (ec53842_1252_1_5931 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_1252_1_10569)) (ec53842_1252_1_6028 ec53842_1252_1_328 ec53842_1252_1_1837 (nat_lit 12800) (ec53842_1252_1_6000 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5994 ec53842_1252_1_3559 ec53842_1252_1_3990 Bool.true Bool.false (ec53842_1252_1_6026 ec53842_1252_1_3273 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_5994 ec53842_1252_1_998 ec53842_1252_1_3016 ec53842_1252_1_1569 ec53842_1252_1_1880 (ec53842_1252_1_6028 ec53842_1252_1_576 ec53842_1252_1_1105 (nat_lit 69) (ec53842_1252_1_6000 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec53842_1252_1_10569)) (ec53842_1252_1_6027 ec53842_1252_1_2813 ec53842_1252_1_1362 (nat_lit 100) (ec53842_1252_1_5931 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.1)) (ec53842_1252_1_6026 ec53842_1252_1_3737 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5994 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_1252_1_2813) ec53842_1252_1_628 ec53842_1252_1_2040 ec53842_1252_1_2193 (ec53842_1252_1_6028 ec53842_1252_1_2813 ec53842_1252_1_1679 (nat_lit 594) (ec53842_1252_1_6000 ec53842_1252_1_91 ec53842_1252_1_2813 ec53842_1252_1_1651 ec53842_1252_1_9543)) (ec53842_1252_1_6027 ec53842_1252_1_328 ec53842_1252_1_1861 (nat_lit 256) (ec53842_1252_1_5931 ec53842_1252_1_377 ec53842_1252_1_328 ec53842_1252_1_4434 ec53842_1252_1_6018)) ec53842_1252_1_1809.1)))))) (ec53842_1252_1_4731 ec53842_1252_1_3504 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4687 ec53842_1252_1_618 ec53842_1252_1_331 ec53842_1252_1_2285 ec53842_1252_1_1728 (ec53842_1252_1_4766 ec53842_1252_1_328 ec53842_1252_1_2018 (nat_lit 2) (ec53842_1252_1_4685 ec53842_1252_1_399 ec53842_1252_1_328 ec53842_1252_1_2745 ec53842_1252_1_4694)) (ec53842_1252_1_4677 ec53842_1252_1_211 ec53842_1252_1_331 ec53842_1252_1_1601 ec53842_1252_1_8481) ec53842_1252_1_924)))))) (ec53842_1252_1_5895 ec53842_1252_1_5335 Bool.false (nat_lit 639999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_5853 ec53842_1252_1_1683 ec53842_1252_1_326 ec53842_1252_1_4220 ec53842_1252_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 ec53842_1252_1_5853 ec53842_1252_1_572 ec53842_1252_1_331 ec53842_1252_1_2500 ec53842_1252_1_2531 (ec53842_1252_1_5888 ec53842_1252_1_327 ec53842_1252_1_2260 (nat_lit 3) (ec53842_1252_1_5830 ec53842_1252_1_396 ec53842_1252_1_327 ec53842_1252_1_2741 ec53842_1252_1_9414)) (ec53842_1252_1_5830 ec53842_1252_1_819 ec53842_1252_1_331 ec53842_1252_1_3886 ec53842_1252_1_5802)) (ec53842_1252_1_5844 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462) ec53842_1252_1_1819)))

private theorem ec53842_1252_1_11704 :
    @LT.lt Real Real.instLT ec53842_1252_1_944 ec53842_1252_1_592 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26296400) ec53842_1252_1_1164 ec53842_1252_1_5025 (Nat.add ec53842_1252_1_4146 ec53842_1252_1_7746) ec53842_1252_1_944 ec53842_1252_1_592 (Nat.mul (nat_lit 33741) ec53842_1252_1_1609) (Nat.mul (nat_lit 6400) ec53842_1252_1_1835) (ec53842_1252_1_5886 ec53842_1252_1_576 ec53842_1252_1_1609 (nat_lit 33741) (ec53842_1252_1_5844 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26296400)) ec53842_1252_1_10872)) (ec53842_1252_1_5888 ec53842_1252_1_326 ec53842_1252_1_1835 (nat_lit 6400) (ec53842_1252_1_5830 ec53842_1252_1_243 ec53842_1252_1_326 ec53842_1252_1_1759 ec53842_1252_1_10462)) (nat_lit 99) (@Eq.refl Bool Bool.true) ec53842_1252_1_11701

private theorem ec53842_1252_1_11706 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_1369 ec53842_1252_1_1960) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec53842_1252_1_7179 ec53842_1252_1_944 ec53842_1252_1_592 ec53842_1252_1_1369 ec53842_1252_1_1960 (ec53842_1252_1_7222 ec53842_1252_1_576 ec53842_1252_1_1093 (nat_lit 33741) (ec53842_1252_1_7169 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_1252_1_10892)) (ec53842_1252_1_7242 ec53842_1252_1_326 ec53842_1252_1_1774 (nat_lit 6400) (ec53842_1252_1_7208 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322)) ec53842_1252_1_11704

private theorem ec53842_1252_1_11708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_1252_1_3163) Bool.true :=
  ec53842_1252_1_7237 ec53842_1252_1_3163 Bool.true (nat_lit 1048575) ec53842_1252_1_11706

private theorem ec53842_1252_1_11709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 ec53842_1252_1_3787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_7179 ec53842_1252_1_3570 ec53842_1252_1_3787 Bool.true Bool.false ec53842_1252_1_11708

private theorem ec53842_1252_1_11710 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_7179 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) (Bool.or Bool.true Bool.false) :=
  ec53842_1252_1_11709 (ec53842_1252_1_7237 ec53842_1252_1_3518 Bool.false (nat_lit 6399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_7179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_326) ec53842_1252_1_4813 ec53842_1252_1_2092 ec53842_1252_1_1954 (ec53842_1252_1_7222 ec53842_1252_1_326 ec53842_1252_1_1543 (nat_lit 1048576) (ec53842_1252_1_7169 ec53842_1252_1_59 ec53842_1252_1_326 ec53842_1252_1_1501 ec53842_1252_1_10322)) (ec53842_1252_1_7208 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186) (ec53842_1252_1_4994 ec53842_1252_1_326 (ec53842_1252_1_4867 ec53842_1252_1_3276 ec53842_1252_1_625 ec53842_1252_1_8897)).1))

private theorem ec53842_1252_1_11711 :
    @LT.lt Real Real.instLT ec53842_1252_1_993 ec53842_1252_1_5001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 168363582464) ec53842_1252_1_753 ec53842_1252_1_6650 (Nat.add ec53842_1252_1_3570 ec53842_1252_1_3787) ec53842_1252_1_993 ec53842_1252_1_5001 (Nat.mul (nat_lit 138203136) ec53842_1252_1_1007) (Nat.mul (nat_lit 25) ec53842_1252_1_2100) (ec53842_1252_1_7242 ec53842_1252_1_576 ec53842_1252_1_1007 (nat_lit 138203136) (ec53842_1252_1_7208 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 168363582464)) ec53842_1252_1_10892)) (ec53842_1252_1_7222 ec53842_1252_1_4813 ec53842_1252_1_2100 (nat_lit 25) (ec53842_1252_1_7169 ec53842_1252_1_444 ec53842_1252_1_4813 ec53842_1252_1_2728 ec53842_1252_1_7186)) (nat_lit 255) (@Eq.refl Bool Bool.true) ec53842_1252_1_11710

private theorem ec53842_1252_1_11739 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_10674 ι ec_h0 c) ec53842_1252_1_2204) ec53842_1252_1_4230)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.2

private theorem ec53842_1252_1_11749 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_379)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_379) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_379

private theorem ec53842_1252_1_11797 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5267 c) (ec53842_1252_1_5677 c)) ec53842_1252_1_9202) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6943 c) (ec53842_1252_1_7247 c)) ec53842_1252_1_9202)) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11739 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11821 :
    ∀ (ι : Type) (d : Nat) {β : Type} [inst : Fintype (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)] [inst_1 : Fintype β], @Eq Nat (@Fintype.card (Sum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) β) (@instFintypeSum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) β inst inst_1)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fintype.card (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) inst) (@Fintype.card β inst_1)) :=
  fun (ι : Type) (d : Nat) ↦ @Fintype.card_sum (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)

private theorem ec53842_1252_1_11867 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) (ec53842_1252_1_10674 ι ec_h0 c)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11797 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11919 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11935 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_886 → @LE.le Real Real.instLE ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_1335 (ec53842_1252_1_11744 s)).2

private theorem ec53842_1252_1_11936 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 ec53842_1252_1_5371 ec53842_1252_1_5850) ec53842_1252_1_7666) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11867 ι ec_h0 C c S k genericMarker).1

private theorem ec53842_1252_1_11983 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_1252_1_11923 s))) (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec53842_1252_1_11923 s)

private theorem ec53842_1252_1_12018 :
    ∀ (s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_239 s) (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 s) (ec53842_1252_1_239 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_239 s) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_12020 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_11908 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_11908 s)

private theorem ec53842_1252_1_12059 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_1252_1_11923 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11983 s).1

private theorem ec53842_1252_1_12065 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_886)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11935 s).2.1

private theorem ec53842_1252_1_12229 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11895 k)

private theorem ec53842_1252_1_12293 :
    ∀ (s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11970 s)

private theorem ec53842_1252_1_12306 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11908 s) → @LE.le Real Real.instLE (ec53842_1252_1_11908 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_1252_1_1340 → @LE.le Real Real.instLE ec53842_1252_1_1340 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11908 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11908 s) ec53842_1252_1_1340)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11908 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_1252_1_1340))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec53842_1252_1_11908 s) ec53842_1252_1_1340

private theorem ec53842_1252_1_12313 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11895 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_11895 k)).2.1

private theorem ec53842_1252_1_12381 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12169 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12409 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12169 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12169 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_608 (ec53842_1252_1_12169 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12470 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11919 s ec53842_1252_1_379 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_12571 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_12470 s).2.1

private theorem ec53842_1252_1_12692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12546 ι ec_h0 C c d)).1

private theorem ec53842_1252_1_12758 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_12925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_5022 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_5022 (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 ec53842_1252_1_5371 ec53842_1252_1_5850 k (ec53842_1252_1_11936 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_514 (ec53842_1252_1_12901 ι ec_h0 C c d)

private theorem ec53842_1252_1_13184 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13019 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13019 ι ec_h0 C c d)

private theorem ec53842_1252_1_13262 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4977 (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_12925 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13308 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12414 k) ec53842_1252_1_3988) → @LT.lt Real Real.instLT ec53842_1252_1_3988 (ec53842_1252_1_12414 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12169 k) ec53842_1252_1_945) (ec53842_1252_1_12414 k) ec53842_1252_1_3988

private theorem ec53842_1252_1_13311 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_12000 s) (ec53842_1252_1_12815 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12000 s) (ec53842_1252_1_12815 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_12000 s) (ec53842_1252_1_12815 ι ec_h0 d)

private theorem ec53842_1252_1_13474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13502 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12758 ι ec_h0 d (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13516 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13291 ι ec_h0 d s) (ec53842_1252_1_239 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13291 ι ec_h0 d s) (ec53842_1252_1_239 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_13291 ι ec_h0 d s) (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_13614 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_4813 (ec53842_1252_1_11895 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4993 (nat_lit 2) (ec53842_1252_1_11895 k) (ec53842_1252_1_13262 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13617 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_1252_1_4813 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4977 (nat_lit 1) (ec53842_1252_1_11895 k) (ec53842_1252_1_13262 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13625 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) d t :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13630 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_634 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13634 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 552812744) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 552812744) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 552812744) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_634 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13635 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec53842_1252_1_12128 s)).2.1 ((ec53842_1252_1_12306 s).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11744 s)).1 ec53842_1252_1_11574)

private theorem ec53842_1252_1_13636 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_634 (ec53842_1252_1_13492 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k)

private theorem ec53842_1252_1_13671 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13643 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13691 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13697 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13643 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13643 k)

private theorem ec53842_1252_1_13800 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13813 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13818 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) d t :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13826 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5528191440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5528191440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5528191440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1034 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13845 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13852 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13861 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13797 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13867 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_13874 :
    ∀ (k : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13797 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13797 k)

private theorem ec53842_1252_1_14001 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13532 ι ec_h0 d s) (ec53842_1252_1_12815 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13532 ι ec_h0 d s) (ec53842_1252_1_12815 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_13532 ι ec_h0 d s) (ec53842_1252_1_12815 ι ec_h0 d)

private theorem ec53842_1252_1_14170 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_4996 (ec53842_1252_1_12169 k) ec53842_1252_1_11637 (ec53842_1252_1_4993 (nat_lit 1) (ec53842_1252_1_12169 k) (ec53842_1252_1_13617 ι ec_h0 C c S k genericMarker))

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14238 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12313 k (ec53842_1252_1_12229 k (ec53842_1252_1_4996 (ec53842_1252_1_11895 k) ec53842_1252_1_11637 (ec53842_1252_1_13614 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14393 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_14363 ι ec_h0 C c d)

private theorem ec53842_1252_1_14410 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) k s → @LE.le Real Real.instLE x y :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_14363 ι ec_h0 C c d)

private theorem ec53842_1252_1_14413 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_14363 ι ec_h0 C c d)

private theorem ec53842_1252_1_14416 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_14363 ι ec_h0 C c d)

private theorem ec53842_1252_1_14420 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_14363 ι ec_h0 C c d)

private theorem ec53842_1252_1_14427 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14391 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_14391 ι ec_h0 C c d)

private theorem ec53842_1252_1_14443 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_14391 ι ec_h0 C c d)

private theorem ec53842_1252_1_14450 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14391 ι ec_h0 C c d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14391 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_14391 ι ec_h0 C c d)

private theorem ec53842_1252_1_14454 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14391 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_14391 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_14391 ι ec_h0 C c d)

private theorem ec53842_1252_1_14466 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) ec53842_1252_1_4241 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) (Nat.add ec53842_1252_1_4241 l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14443 ι ec_h0 C c d ec53842_1252_1_4241

private theorem ec53842_1252_1_14741 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_557 (ec53842_1252_1_13252 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13625 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k)

private theorem ec53842_1252_1_14903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12705 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_623 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14214 ι ec_h0 d)

private theorem ec53842_1252_1_14942 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_718 (ec53842_1252_1_13504 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k)

private theorem ec53842_1252_1_15248 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) ec53842_1252_1_263 (ec53842_1252_1_12985 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13625 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k)

private theorem ec53842_1252_1_15307 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_455 (ec53842_1252_1_13272 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)

private theorem ec53842_1252_1_15334 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15337 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15339 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15341 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15342 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15343 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15345 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_15359 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) ec53842_1252_1_2978 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576)) (Nat.mul n ec53842_1252_1_2978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15340 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_2978

private theorem ec53842_1252_1_15394 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14420 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d)

private theorem ec53842_1252_1_15396 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14416 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d)

private theorem ec53842_1252_1_15419 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_12128 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11944 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (ec53842_1252_1_2921 (ec53842_1252_1_11908 s) (ec53842_1252_1_11825 s) (ec53842_1252_1_12128 s) (ec53842_1252_1_11944 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_3572 (ec53842_1252_1_11908 s)) (ec53842_1252_1_12128 s) (ec53842_1252_1_12258 s) (ec53842_1252_1_2906 (ec53842_1252_1_11908 s) ec53842_1252_1_4156 (ec53842_1252_1_12074 s) (ec53842_1252_1_12258 s) ec53842_1252_1_2904 (ec53842_1252_1_12020 s) (ec53842_1252_1_3593 (ec53842_1252_1_12074 s) (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12074 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_11908 s) ec53842_1252_1_2813 (ec53842_1252_1_12074 s) ec53842_1252_1_4156 (ec53842_1252_1_12258 s) (ec53842_1252_1_12020 s) ec53842_1252_1_2904 (ec53842_1252_1_2907 (ec53842_1252_1_12074 s) ec53842_1252_1_576 (ec53842_1252_1_12074 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12074 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_11944 s)) (ec53842_1252_1_11749 s))

private theorem ec53842_1252_1_15467 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) ec53842_1252_1_183 (ec53842_1252_1_12904 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13818 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k)

private theorem ec53842_1252_1_15469 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1034 ec53842_1252_1_183) :=
  fun (k : Nat) ↦ ec53842_1252_1_13813 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k)

private theorem ec53842_1252_1_15551 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_361 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_748 (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_13184 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13019 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_13184 ι ec_h0 C c d) (ec53842_1252_1_497 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_12692 ι ec_h0 C c d))

private theorem ec53842_1252_1_15717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14420 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)

private theorem ec53842_1252_1_15718 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14393 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)

private theorem ec53842_1252_1_15912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14416 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15717 ι ec_h0 C c d)

private theorem ec53842_1252_1_16057 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2396 (ec53842_1252_1_15299 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_2396 (ec53842_1252_1_12169 k) (ec53842_1252_1_15299 ι ec_h0 C c k d s) (ec53842_1252_1_15339 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16127 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (a : Real), @Eq Real (ec53842_1252_1_14458 ι ec_h0 d a) (ec53842_1252_1_14025 ι ec_h0 d a) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ @ec53842_1252_1_28 (ec53842_1252_1_14458 ι ec_h0 d) (ec53842_1252_1_14025 ι ec_h0 d) (@ec53842_1252_1_334 (ec53842_1252_1_14438 ι ec_h0 d) (ec53842_1252_1_13976 ι ec_h0 d) ec53842_1252_1_782 (@ec53842_1252_1_208 (ec53842_1252_1_14425 ι ec_h0 d) (ec53842_1252_1_13925 ι ec_h0 d) ec53842_1252_1_239 (@Eq.trans Nat (ec53842_1252_1_14425 ι ec_h0 d) (ec53842_1252_1_12695 ι ec_h0 d (ec53842_1252_1_13785 ι ec_h0 d)) (ec53842_1252_1_13925 ι ec_h0 d) (@ec53842_1252_1_11821 ι d (ec53842_1252_1_11909 ι d (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d)) (ec53842_1252_1_12227 ι ec_h0 d) (ec53842_1252_1_13365 ι ec_h0 d)) (@ec53842_1252_1_283 (ec53842_1252_1_13785 ι ec_h0 d) (ec53842_1252_1_13524 ι ec_h0 d) (ec53842_1252_1_12695 ι ec_h0 d) (@ec53842_1252_1_11821 ι d (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (ec53842_1252_1_12227 ι ec_h0 d))))))

private theorem ec53842_1252_1_16199 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_2253 (ec53842_1252_1_15276 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_2253 (ec53842_1252_1_11895 k) (ec53842_1252_1_15276 ι ec_h0 C c d s) (ec53842_1252_1_16057 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2926 ec53842_1252_1_1732) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14391 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2926 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14391 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1097 ec53842_1252_1_1832 (ec53842_1252_1_14393 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15717 ι ec_h0 C c d)) (ec53842_1252_1_14393 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d))) (ec53842_1252_1_14416 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)) (ec53842_1252_1_13474 ι ec_h0 C c d)

private theorem ec53842_1252_1_16318 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1849 (ec53842_1252_1_15085 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1849 (ec53842_1252_1_13659 ι ec_h0 C c d) (ec53842_1252_1_15085 ι ec_h0 C c d s) (ec53842_1252_1_16199 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16339 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_993 (ec53842_1252_1_12621 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 552812744) ec53842_1252_1_634 (ec53842_1252_1_13492 k) (Nat.add ec53842_1252_1_3615 ec53842_1252_1_3362) ec53842_1252_1_993 (ec53842_1252_1_12621 k) (Nat.mul (nat_lit 138203136) ec53842_1252_1_1495) (Nat.mul (nat_lit 25) ec53842_1252_1_1281) (ec53842_1252_1_13697 k ec53842_1252_1_576 ec53842_1252_1_1495 (nat_lit 138203136) (ec53842_1252_1_13634 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k))) (ec53842_1252_1_13691 k (ec53842_1252_1_12414 k) ec53842_1252_1_1281 (nat_lit 25) (ec53842_1252_1_13630 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_1252_1_15248 k))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13643 k) ec53842_1252_1_3615 ec53842_1252_1_3362 Bool.true Bool.true (ec53842_1252_1_13671 k ec53842_1252_1_993 ec53842_1252_1_5001 ec53842_1252_1_2036 ec53842_1252_1_2258 (ec53842_1252_1_13691 k ec53842_1252_1_576 ec53842_1252_1_1741 (nat_lit 138203136) (ec53842_1252_1_13630 k ec53842_1252_1_263 ec53842_1252_1_576 (ec53842_1252_1_12985 k) (ec53842_1252_1_14741 k))) (ec53842_1252_1_13697 k ec53842_1252_1_4813 ec53842_1252_1_2002 (nat_lit 25) (ec53842_1252_1_13634 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k))) ec53842_1252_1_11711) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13643 k) ec53842_1252_1_2956 Bool.true (nat_lit 24) (ec53842_1252_1_13671 k ec53842_1252_1_4813 (ec53842_1252_1_12414 k) ec53842_1252_1_1847 ec53842_1252_1_1246 (ec53842_1252_1_13630 k ec53842_1252_1_557 ec53842_1252_1_4813 (ec53842_1252_1_13252 k) (ec53842_1252_1_13636 k)) (ec53842_1252_1_13634 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 552812744)) (ec53842_1252_1_15248 k)) (ec53842_1252_1_4993 (nat_lit 0) (ec53842_1252_1_12414 k) (ec53842_1252_1_4977 (nat_lit 0) (ec53842_1252_1_12169 k) (ec53842_1252_1_13617 ι ec_h0 C c S k genericMarker))))))

private theorem ec53842_1252_1_16376 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1534 (ec53842_1252_1_14963 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1534 (ec53842_1252_1_11878 s) (ec53842_1252_1_14963 ι ec_h0 C c d) (ec53842_1252_1_16318 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16428 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_1197 (ec53842_1252_1_14532 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_1197 (ec53842_1252_1_13604 ι ec_h0 C c d) (ec53842_1252_1_14532 ι ec_h0 C c d) (ec53842_1252_1_16376 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16456 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_848 (ec53842_1252_1_13723 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_848 (ec53842_1252_1_13694 ι ec_h0 C c d) (ec53842_1252_1_13723 ι ec_h0 d) (ec53842_1252_1_16428 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16471 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_358 (ec53842_1252_1_13547 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_358 ec53842_1252_1_2813 (ec53842_1252_1_13547 ι ec_h0 d) (ec53842_1252_1_16456 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16486 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 ec53842_1252_1_270) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15334 ι ec_h0 C c k d s ec53842_1252_1_270 ec53842_1252_1_576 (ec53842_1252_1_13307 ι ec_h0 d) (ec53842_1252_1_16471 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16487 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_270 (ec53842_1252_1_13307 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15337 ι ec_h0 C c k d s ec53842_1252_1_270 ec53842_1252_1_576 (ec53842_1252_1_13307 ι ec_h0 d) (ec53842_1252_1_16471 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16504 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14410 ι ec_h0 C c d (ec53842_1252_1_4331 ec53842_1252_1_1773) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2012 ec53842_1252_1_1565 (ec53842_1252_1_15396 ι ec_h0 C c d) (ec53842_1252_1_15718 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14466 ι ec_h0 C c d ec53842_1252_1_1773 Bool.false Bool.false (ec53842_1252_1_16291 ι ec_h0 C c d) (ec53842_1252_1_14454 ι ec_h0 C c d (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1146 (nat_lit 0) (ec53842_1252_1_14450 ι ec_h0 C c d (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_1146 (ec53842_1252_1_15912 ι ec_h0 C c d)) (ec53842_1252_1_14427 ι ec_h0 C c d) (ec53842_1252_1_15551 ι ec_h0 C c d)))

private theorem ec53842_1252_1_16513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14903 ι ec_h0 C c d (ec53842_1252_1_16504 ι ec_h0 C c d)

private theorem ec53842_1252_1_16578 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12381 k (ec53842_1252_1_13308 k (ec53842_1252_1_12409 k (ec53842_1252_1_14170 ι ec_h0 C c S k genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 5528191440) ec53842_1252_1_1034 (ec53842_1252_1_13662 k) (Nat.add ec53842_1252_1_6070 ec53842_1252_1_5507) ec53842_1252_1_3988 (ec53842_1252_1_12414 k) (Nat.add ec53842_1252_1_2199 ec53842_1252_1_2643) (ec53842_1252_1_1351 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13797 k) ec53842_1252_1_984 ec53842_1252_1_3063 ec53842_1252_1_2199 ec53842_1252_1_2643 (ec53842_1252_1_13813 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)) (ec53842_1252_1_13874 k ec53842_1252_1_2813 ec53842_1252_1_2499 (nat_lit 64) (ec53842_1252_1_13813 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k)))) (ec53842_1252_1_13826 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_1252_1_15467 k)) (nat_lit 249) (@Eq.refl Bool Bool.true) (ec53842_1252_1_13852 k ec53842_1252_1_6070 ec53842_1252_1_5507 Bool.true Bool.true (ec53842_1252_1_13852 k ec53842_1252_1_2743 ec53842_1252_1_4500 Bool.false Bool.true (ec53842_1252_1_13861 k ec53842_1252_1_2441 Bool.false (nat_lit 249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13797 k) ec53842_1252_1_984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2128 (nat_lit 0) (ec53842_1252_1_13826 k ec53842_1252_1_455 ec53842_1252_1_984 (ec53842_1252_1_13272 k) (ec53842_1252_1_14942 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13797 k)) ec53842_1252_1_1829)) (ec53842_1252_1_13861 k ec53842_1252_1_4253 Bool.true (nat_lit 1599) (ec53842_1252_1_13845 k ec53842_1252_1_3043 ec53842_1252_1_917 ec53842_1252_1_2719 ec53842_1252_1_2197 (ec53842_1252_1_13867 k ec53842_1252_1_2813 ec53842_1252_1_2471 (nat_lit 10) (ec53842_1252_1_13826 k ec53842_1252_1_718 ec53842_1252_1_2813 (ec53842_1252_1_13504 k) (ec53842_1252_1_13800 k))) (ec53842_1252_1_13874 k ec53842_1252_1_576 ec53842_1252_1_1854 (nat_lit 7) (ec53842_1252_1_15469 k)) ec53842_1252_1_11549))) (ec53842_1252_1_13852 k ec53842_1252_1_3991 ec53842_1252_1_2562 Bool.true Bool.true (ec53842_1252_1_13861 k ec53842_1252_1_3640 Bool.true (nat_lit 9) (ec53842_1252_1_13845 k ec53842_1252_1_993 (ec53842_1252_1_12621 k) ec53842_1252_1_2179 ec53842_1252_1_2034 (ec53842_1252_1_13867 k ec53842_1252_1_576 ec53842_1252_1_1995 (nat_lit 138203136) (ec53842_1252_1_13826 k ec53842_1252_1_183 ec53842_1252_1_576 (ec53842_1252_1_12904 k) (ec53842_1252_1_15307 k))) (ec53842_1252_1_13874 k (ec53842_1252_1_12414 k) ec53842_1252_1_1581 (nat_lit 25) (ec53842_1252_1_13813 k (nat_lit 1) (ec53842_1252_1_12414 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5528191440)) (ec53842_1252_1_15467 k))) (ec53842_1252_1_16339 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_13861 k ec53842_1252_1_2132 Bool.true (nat_lit 1382020159) (ec53842_1252_1_13845 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_1854 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13797 k)) (ec53842_1252_1_15469 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))

private theorem ec53842_1252_1_19684 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11970 s) → @LE.le Real Real.instLE (ec53842_1252_1_11970 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_12293 s B

private theorem ec53842_1252_1_19767 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (a : Real), @Eq Real (ec53842_1252_1_14458 ι ec_h0 d a) (ec53842_1252_1_14025 ι ec_h0 d a) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16127 ι ec_h0 d

private theorem ec53842_1252_1_19786 :
    ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_976 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 hB

private theorem ec53842_1252_1_19901 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_16513 ι ec_h0 C c d

private theorem ec53842_1252_1_19964 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15336 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19967 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15342 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19971 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15341 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19982 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11895 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_14238 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_19985 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_270 (ec53842_1252_1_13307 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16487 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19998 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15345 ι ec_h0 C c k d s

private theorem ec53842_1252_1_20010 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_16578 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_20013 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_15334 ι ec_h0 C c k d s

private theorem ec53842_1252_1_20044 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).1 (ec53842_1252_1_12059 s) (ec53842_1252_1_19786 B hB)

private theorem ec53842_1252_1_20051 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_888 (ec53842_1252_1_19703 s B)) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_888 (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))

private theorem ec53842_1252_1_20125 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_519 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_742 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20132 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_653 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20140 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_519 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_776 (ec53842_1252_1_20113 s B)

private theorem ec53842_1252_1_20208 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_1252_1_11728 s B) (ec53842_1252_1_12085 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_28 (ec53842_1252_1_11728 s) (ec53842_1252_1_12085 s) (@ec53842_1252_1_334 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_1252_1_11970 s) ec53842_1252_1_800 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_1252_1_20211 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real), @Eq Nat (ec53842_1252_1_12873 ι ec_h0 d (ec53842_1252_1_19829 s p B)) (ec53842_1252_1_12873 ι ec_h0 d (ec53842_1252_1_11892 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_1252_1_283 (ec53842_1252_1_19829 s p B) (ec53842_1252_1_11892 s) (ec53842_1252_1_12873 ι ec_h0 d) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_1252_1_20319 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_11970 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_11970 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ (ec53842_1252_1_19684 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_1252_1_20044 s B hB)

private theorem ec53842_1252_1_20354 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real) {a₁ a₂ : Real}, @Eq (Real → Real) (ec53842_1252_1_800 (ec53842_1252_1_20171 ι ec_h0 d s p B)) (ec53842_1252_1_13351 ι ec_h0 d s) → @Eq Real a₁ a₂ → @Eq Real (ec53842_1252_1_800 (ec53842_1252_1_20171 ι ec_h0 d s p B) a₁) (ec53842_1252_1_13351 ι ec_h0 d s a₂) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_1252_1_305 (ec53842_1252_1_800 (ec53842_1252_1_20171 ι ec_h0 d s p B)) (ec53842_1252_1_13351 ι ec_h0 d s)

private theorem ec53842_1252_1_20375 :
    ∀ (s : Nat) (B : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_19775 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) (ec53842_1252_1_19703 s B))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19703 s B) Bool.false (nat_lit 2) (nat_lit 0) (ec53842_1252_1_20051 s B)

private theorem ec53842_1252_1_20378 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_1252_1_2145 (ec53842_1252_1_19687 s B)) (ec53842_1252_1_2145 (ec53842_1252_1_19703 s B)) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_1252_1_273 (ec53842_1252_1_19687 s B) (ec53842_1252_1_19703 s B) ec53842_1252_1_2145 (ec53842_1252_1_20208 s B)

private theorem ec53842_1252_1_20544 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_519 (ec53842_1252_1_20113 s B) ec53842_1252_1_62 (ec53842_1252_1_19892 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_1252_1_850 (ec53842_1252_1_20113 s B) ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)

private theorem ec53842_1252_1_20658 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real), @Eq (Real → Real) (ec53842_1252_1_800 (ec53842_1252_1_20171 ι ec_h0 d s p B)) (ec53842_1252_1_800 (ec53842_1252_1_19840 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (p : Nat.Primes) (B : Real) ↦ @ec53842_1252_1_334 (ec53842_1252_1_20171 ι ec_h0 d s p B) (ec53842_1252_1_19840 ι ec_h0 d s) ec53842_1252_1_800 (@ec53842_1252_1_208 (ec53842_1252_1_20149 ι ec_h0 d s p B) (ec53842_1252_1_19805 ι ec_h0 d s) ec53842_1252_1_239 (ec53842_1252_1_20211 ι ec_h0 d s p B))

private theorem ec53842_1252_1_20912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20917 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20921 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20922 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20923 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20928 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20929 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20931 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20933 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_20938 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_2813 ec53842_1252_1_6242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_6242) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20921 ι ec_h0 C c k d s B ec53842_1252_1_2813 ec53842_1252_1_6242

private theorem ec53842_1252_1_20941 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_576 ec53842_1252_1_6010 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_6010) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20921 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_6010

private theorem ec53842_1252_1_21158 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21160 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21161 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21164 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21165 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21166 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21167 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21168 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21170 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21172 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21173 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21174 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21175 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_21162 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21179 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_2813 ec53842_1252_1_7353 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_7353) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21174 ι ec_h0 C c k d s B ec53842_1252_1_2813 ec53842_1252_1_7353

private theorem ec53842_1252_1_21181 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_576 ec53842_1252_1_7029 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_7029) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21174 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_7029

private theorem ec53842_1252_1_21196 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (ec53842_1252_1_19782 ι ec_h0 d) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19782 ι ec_h0 d) y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_19782 ι ec_h0 d)

private theorem ec53842_1252_1_21381 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5512 (ec53842_1252_1_20892 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5512 ec53842_1252_1_3009 (ec53842_1252_1_20892 ι ec_h0 C c k d s B) (ec53842_1252_1_20919 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21426 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_845 (ec53842_1252_1_20113 s B) ec53842_1252_1_3984 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) (nat_lit 0) ec53842_1252_1_1298 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_20131 s B)) (ec53842_1252_1_20140 s B ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_20131 s B) ec53842_1252_1_1800 ec53842_1252_1_2653 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_20131 s B) ec53842_1252_1_1124 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_20131 s B) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19703 s B) (nat_lit 0) ec53842_1252_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_20131 s B)) (ec53842_1252_1_20125 s B (nat_lit 1) (ec53842_1252_1_19703 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_20544 s B)) (ec53842_1252_1_20044 s B hB))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_20131 s B) (ec53842_1252_1_19828 s B) (ec53842_1252_1_19775 s B) ec53842_1252_1_1025 ec53842_1252_1_1018 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_20131 s B) (ec53842_1252_1_19703 s B) ec53842_1252_1_795 (nat_lit 2) (ec53842_1252_1_20140 s B (nat_lit 1) (ec53842_1252_1_19703 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_20544 s B))) (ec53842_1252_1_20125 s B ec53842_1252_1_62 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19892 s B) (ec53842_1252_1_20132 s B)) (ec53842_1252_1_20375 s B)))

private theorem ec53842_1252_1_21445 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6778 (ec53842_1252_1_21128 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6778 ec53842_1252_1_3009 (ec53842_1252_1_21128 ι ec_h0 C c k d s B) (ec53842_1252_1_21160 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21454 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5443 (ec53842_1252_1_20875 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5443 (ec53842_1252_1_12466 s) (ec53842_1252_1_20875 ι ec_h0 C c k d s B) (ec53842_1252_1_21381 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21489 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5309 (ec53842_1252_1_20858 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5309 (ec53842_1252_1_12128 s) (ec53842_1252_1_20858 ι ec_h0 C c k d s B) (ec53842_1252_1_21454 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21490 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_5309) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_5309 (ec53842_1252_1_12128 s) (ec53842_1252_1_20858 ι ec_h0 C c k d s B) (ec53842_1252_1_21454 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21493 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6703 (ec53842_1252_1_21108 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6703 (ec53842_1252_1_12466 s) (ec53842_1252_1_21108 ι ec_h0 C c k d s B) (ec53842_1252_1_21445 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_5163 (ec53842_1252_1_20822 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_5163 (ec53842_1252_1_12121 s) (ec53842_1252_1_20822 ι ec_h0 C c k d s B) (ec53842_1252_1_21489 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21535 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6573 (ec53842_1252_1_21088 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6573 (ec53842_1252_1_12000 s) (ec53842_1252_1_21088 ι ec_h0 C c k d s B) (ec53842_1252_1_21493 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21548 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4889 (ec53842_1252_1_20779 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4889 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20779 ι ec_h0 C c k d s B) (ec53842_1252_1_21517 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21565 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (ec53842_1252_1_11878 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_4850) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_4850 (ec53842_1252_1_11878 s) (ec53842_1252_1_20744 ι ec_h0 C c k d s B) (ec53842_1252_1_21548 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21566 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4850 (ec53842_1252_1_20744 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4850 (ec53842_1252_1_11878 s) (ec53842_1252_1_20744 ι ec_h0 C c k d s B) (ec53842_1252_1_21548 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21567 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (ec53842_1252_1_12128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_6445) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_6445 (ec53842_1252_1_12128 s) (ec53842_1252_1_21040 ι ec_h0 C c k d s B) (ec53842_1252_1_21535 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21568 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6445 (ec53842_1252_1_21040 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6445 (ec53842_1252_1_12128 s) (ec53842_1252_1_21040 ι ec_h0 C c k d s B) (ec53842_1252_1_21535 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21584 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4643 (ec53842_1252_1_20704 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4643 (ec53842_1252_1_11923 s) (ec53842_1252_1_20704 ι ec_h0 C c k d s B) (ec53842_1252_1_21566 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21596 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6313 (ec53842_1252_1_20985 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6313 (ec53842_1252_1_12121 s) (ec53842_1252_1_20985 ι ec_h0 C c k d s B) (ec53842_1252_1_21568 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21603 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4398 (ec53842_1252_1_20671 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4398 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_20671 ι ec_h0 C c k d s B) (ec53842_1252_1_21584 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21622 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4223 (ec53842_1252_1_20624 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4223 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20624 ι ec_h0 C c k d s B) (ec53842_1252_1_21603 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21629 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6202 (ec53842_1252_1_20966 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6202 (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_20966 ι ec_h0 C c k d s B) (ec53842_1252_1_21596 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21635 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4032 (ec53842_1252_1_20583 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_4032 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20583 ι ec_h0 C c k d s B) (ec53842_1252_1_21622 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21656 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3861 (ec53842_1252_1_20510 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3861 (ec53842_1252_1_19893 ι ec_h0 C c d) (ec53842_1252_1_20510 ι ec_h0 C c k d s B) (ec53842_1252_1_21635 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21657 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (ec53842_1252_1_19788 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_6136) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_6136 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20913 ι ec_h0 C c k d s B) (ec53842_1252_1_21629 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21658 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_6136 (ec53842_1252_1_20913 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_6136 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20913 ι ec_h0 C c k d s B) (ec53842_1252_1_21629 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3719 (ec53842_1252_1_20430 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3719 (ec53842_1252_1_19754 B) (ec53842_1252_1_20430 ι ec_h0 C c k d s B) (ec53842_1252_1_21656 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5978 (ec53842_1252_1_20888 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5978 (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_20888 ι ec_h0 C c k d s B) (ec53842_1252_1_21658 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21693 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3542 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3542 ec53842_1252_1_327 (ec53842_1252_1_20373 ι ec_h0 C c k d s B) (ec53842_1252_1_21676 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21705 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_3324 (ec53842_1252_1_20270 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_3324 (ec53842_1252_1_12272 s) (ec53842_1252_1_20270 ι ec_h0 C c k d s B) (ec53842_1252_1_21693 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5823 (ec53842_1252_1_20866 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5823 (ec53842_1252_1_19764 ι ec_h0 d) (ec53842_1252_1_20866 ι ec_h0 C c k d s B) (ec53842_1252_1_21692 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21718 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2993 (ec53842_1252_1_19954 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2993 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19954 ι ec_h0 C c k d s) (ec53842_1252_1_21705 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21726 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2769 (ec53842_1252_1_19951 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2769 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_19951 ι ec_h0 C c k d s) (ec53842_1252_1_21718 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21735 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5711 (ec53842_1252_1_20833 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5711 (ec53842_1252_1_11878 s) (ec53842_1252_1_20833 ι ec_h0 C c k d s B) (ec53842_1252_1_21717 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21736 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2715 (ec53842_1252_1_20007 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2715 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_20007 ι ec_h0 C c k d s) (ec53842_1252_1_21726 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21747 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2515 (ec53842_1252_1_19955 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2515 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19955 ι ec_h0 C c k d s) (ec53842_1252_1_21736 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21758 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5493 (ec53842_1252_1_20784 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5493 (ec53842_1252_1_19861 ι ec_h0 d s) (ec53842_1252_1_20784 ι ec_h0 C c k d s B) (ec53842_1252_1_21735 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21759 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_2147 (ec53842_1252_1_19727 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_2147 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19727 k s) (ec53842_1252_1_21747 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21766 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1889 (ec53842_1252_1_19749 k s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1889 (ec53842_1252_1_12169 k) (ec53842_1252_1_19749 k s) (ec53842_1252_1_21759 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21772 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5406 (ec53842_1252_1_20739 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5406 (ec53842_1252_1_19781 ι ec_h0 d) (ec53842_1252_1_20739 ι ec_h0 C c k d s B) (ec53842_1252_1_21758 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21775 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1645 (ec53842_1252_1_13957 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1645 (ec53842_1252_1_11895 k) (ec53842_1252_1_13957 s) (ec53842_1252_1_21766 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21781 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_1227 (ec53842_1252_1_13574 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_1227 (ec53842_1252_1_12247 s) (ec53842_1252_1_13574 s) (ec53842_1252_1_21775 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21786 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5253 (ec53842_1252_1_20697 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5253 (ec53842_1252_1_11923 s) (ec53842_1252_1_20697 ι ec_h0 C c k d s B) (ec53842_1252_1_21772 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21790 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_674 (ec53842_1252_1_13390 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_674 ec53842_1252_1_2813 (ec53842_1252_1_13390 s) (ec53842_1252_1_21781 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21791 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_674) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_674 ec53842_1252_1_2813 (ec53842_1252_1_13390 s) (ec53842_1252_1_21781 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21801 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_347 (ec53842_1252_1_13159 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20912 ι ec_h0 C c k d s B ec53842_1252_1_347 ec53842_1252_1_984 (ec53842_1252_1_13159 s) (ec53842_1252_1_21790 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21807 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_5120 (ec53842_1252_1_20669 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_5120 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_20669 ι ec_h0 C c k d s B) (ec53842_1252_1_21786 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21809 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_204) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_204 ec53842_1252_1_576 (ec53842_1252_1_12778 s) (ec53842_1252_1_21801 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21817 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_6010) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20941 ι ec_h0 C c k d s B (nat_lit 1048576) (ec53842_1252_1_21809 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21823 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4980 (ec53842_1252_1_20614 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4980 (ec53842_1252_1_19880 s B) (ec53842_1252_1_20614 ι ec_h0 C c k d s B) (ec53842_1252_1_21807 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21835 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4777 (ec53842_1252_1_20572 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4777 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20572 ι ec_h0 C c k d s B) (ec53842_1252_1_21823 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21851 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (ec53842_1252_1_19803 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_4614) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_4614 (ec53842_1252_1_19803 ι ec_h0 d s) (ec53842_1252_1_20518 ι ec_h0 C c k d s B) (ec53842_1252_1_21835 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21852 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4614 (ec53842_1252_1_20518 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4614 (ec53842_1252_1_19803 ι ec_h0 d s) (ec53842_1252_1_20518 ι ec_h0 C c k d s B) (ec53842_1252_1_21835 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4395 (ec53842_1252_1_20422 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4395 (ec53842_1252_1_19754 B) (ec53842_1252_1_20422 ι ec_h0 C c k d s B) (ec53842_1252_1_21852 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21876 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4316 (ec53842_1252_1_20358 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4316 (ec53842_1252_1_12272 s) (ec53842_1252_1_20358 ι ec_h0 C c k d s B) (ec53842_1252_1_21864 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21890 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_4006 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_4006 ec53842_1252_1_327 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) (ec53842_1252_1_21876 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21902 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3896 (ec53842_1252_1_19960 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3896 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19960 ι ec_h0 C c k d s) (ec53842_1252_1_21890 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21914 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3679 (ec53842_1252_1_19990 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3679 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_19990 ι ec_h0 C c k d s) (ec53842_1252_1_21902 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21922 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3535 (ec53842_1252_1_19981 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3535 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_19981 ι ec_h0 C c k d s) (ec53842_1252_1_21914 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21932 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_3212 (ec53842_1252_1_19991 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_3212 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19991 ι ec_h0 C c k d s) (ec53842_1252_1_21922 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21939 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2991 (ec53842_1252_1_19987 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2991 (ec53842_1252_1_19887 ι ec_h0 C c d) (ec53842_1252_1_19987 ι ec_h0 C c k d s) (ec53842_1252_1_21932 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21948 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2856 (ec53842_1252_1_19975 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2856 (ec53842_1252_1_19895 ι ec_h0 C c d) (ec53842_1252_1_19975 ι ec_h0 C c k d s) (ec53842_1252_1_21939 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21955 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2591 (ec53842_1252_1_19961 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2591 (ec53842_1252_1_12169 k) (ec53842_1252_1_19961 ι ec_h0 C c k d s) (ec53842_1252_1_21948 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21962 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2482 (ec53842_1252_1_19919 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2482 (ec53842_1252_1_11895 k) (ec53842_1252_1_19919 ι ec_h0 C c d s) (ec53842_1252_1_21955 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21967 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2307 (ec53842_1252_1_19929 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2307 (ec53842_1252_1_12247 s) (ec53842_1252_1_19929 ι ec_h0 C c d s) (ec53842_1252_1_21962 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21969 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_2098 (ec53842_1252_1_19933 ι ec_h0 C c d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_2098 (ec53842_1252_1_19782 ι ec_h0 d) (ec53842_1252_1_19933 ι ec_h0 C c d s) (ec53842_1252_1_21967 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21970 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (ec53842_1252_1_19782 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_2098) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_2098 (ec53842_1252_1_19782 ι ec_h0 d) (ec53842_1252_1_19933 ι ec_h0 C c d s) (ec53842_1252_1_21967 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21977 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_1455 (ec53842_1252_1_13609 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_1455 (ec53842_1252_1_19913 ι ec_h0 C c d) (ec53842_1252_1_13609 s) (ec53842_1252_1_21969 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21981 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_1005 (ec53842_1252_1_13289 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_1005 (ec53842_1252_1_239 s) (ec53842_1252_1_13289 s) (ec53842_1252_1_21977 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21982 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (ec53842_1252_1_239 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_1005) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_1005 (ec53842_1252_1_239 s) (ec53842_1252_1_13289 s) (ec53842_1252_1_21977 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21984 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 ec53842_1252_1_727) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_727 ec53842_1252_1_2813 (ec53842_1252_1_13027 s) (ec53842_1252_1_21981 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21985 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2813) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931 ec53842_1252_1_727) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_727 ec53842_1252_1_2813 (ec53842_1252_1_13027 s) (ec53842_1252_1_21981 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21986 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_727 (ec53842_1252_1_13027 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_727 ec53842_1252_1_2813 (ec53842_1252_1_13027 s) (ec53842_1252_1_21981 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21991 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_367 (ec53842_1252_1_12635 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_367 ec53842_1252_1_984 (ec53842_1252_1_12635 s) (ec53842_1252_1_21986 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21996 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) ec53842_1252_1_105 ec53842_1252_1_1503 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21159 ι ec_h0 C c k d s B ec53842_1252_1_105 (ec53842_1252_1_12207 s) ec53842_1252_1_1503 (ec53842_1252_1_21991 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_21997 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83369143549551913809252967399098625141191480000)) (ec53842_1252_1_21996 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22001 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_7029) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21181 ι ec_h0 C c k d s B (nat_lit 1048576) (ec53842_1252_1_21997 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22044 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11321 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11041 ec53842_1252_1_11321) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11041 ec53842_1252_1_11321 Bool.true Bool.true (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_11032 Bool.true (nat_lit 26306663219199) (ec53842_1252_1_21164 ι ec_h0 C c k d s B (ec53842_1252_1_12664 s) (ec53842_1252_1_12463 s) ec53842_1252_1_9331 ec53842_1252_1_10287 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_12466 s) ec53842_1252_1_9286 (nat_lit 65536) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_6703 (ec53842_1252_1_12466 s) (ec53842_1252_1_21108 ι ec_h0 C c k d s B) (ec53842_1252_1_21445 ι ec_h0 C c k d s B))) (ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_12128 s) ec53842_1252_1_965 ec53842_1252_1_9206 ec53842_1252_1_7170 (ec53842_1252_1_21567 ι ec_h0 C c k d s B) (ec53842_1252_1_22001 ι ec_h0 C c k d s B)) (ec53842_1252_1_13635 s)))

private theorem ec53842_1252_1_22047 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_12207 s) (ec53842_1252_1_12150 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8995 ec53842_1252_1_7144) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21170 ι ec_h0 C c k d s B (ec53842_1252_1_12150 s) (ec53842_1252_1_12207 s) ec53842_1252_1_8995 ec53842_1252_1_7144 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_11878 s) ec53842_1252_1_8965 (nat_lit 10000) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_5711 (ec53842_1252_1_11878 s) (ec53842_1252_1_20833 ι ec_h0 C c k d s B) (ec53842_1252_1_21717 ι ec_h0 C c k d s B))) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_105 (ec53842_1252_1_12207 s) ec53842_1252_1_1503 (ec53842_1252_1_21991 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22048 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8995 ec53842_1252_1_7144) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22047 ι ec_h0 C c k d s B (ec53842_1252_1_12571 s)

private theorem ec53842_1252_1_22062 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 1724033480733491199)) ec53842_1252_1_10218) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10218 Bool.false (nat_lit 1724033480733491199) (ec53842_1252_1_22048 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22081 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_6700 ec53842_1252_1_8919) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20933 ι ec_h0 C c k d s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_6700 ec53842_1252_1_8919 (ec53842_1252_1_20932 ι ec_h0 C c k d s B (ec53842_1252_1_12169 k) ec53842_1252_1_6564 (nat_lit 65536) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_1889 (ec53842_1252_1_12169 k) (ec53842_1252_1_19749 k s) (ec53842_1252_1_21759 ι ec_h0 C c k d s B))) (ec53842_1252_1_20925 ι ec_h0 C c k d s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_6475 ec53842_1252_1_6069 (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_1645 (ec53842_1252_1_11895 k) (ec53842_1252_1_13957 s) (ec53842_1252_1_21766 ι ec_h0 C c k d s B)) (ec53842_1252_1_21817 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22082 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10242 ec53842_1252_1_11167) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_10242 ec53842_1252_1_11167 Bool.false Bool.false (ec53842_1252_1_22062 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22085 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_6700 ec53842_1252_1_8919) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_22081 ι ec_h0 C c k d s B (ec53842_1252_1_19982 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22096 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 196607999889)) ec53842_1252_1_10072) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_10072 Bool.true (nat_lit 196607999889) (ec53842_1252_1_22085 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22122 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11271 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10103 ec53842_1252_1_11271) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10103 ec53842_1252_1_11271 Bool.true Bool.true (ec53842_1252_1_22096 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22166 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_13508 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9048 ec53842_1252_1_10314) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_13508 ι ec_h0 d s) ec53842_1252_1_9048 ec53842_1252_1_10314 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_5978 (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_20888 ι ec_h0 C c k d s B) (ec53842_1252_1_21658 ι ec_h0 C c k d s B)) (ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_239 s) ec53842_1252_1_9115 ec53842_1252_1_7460 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_6202 (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_20966 ι ec_h0 C c k d s B) (ec53842_1252_1_21596 ι ec_h0 C c k d s B)) (ec53842_1252_1_21982 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22168 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9048 ec53842_1252_1_10314) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22166 ι ec_h0 C c k d s B (ec53842_1252_1_13516 ι ec_h0 d s)

private theorem ec53842_1252_1_22189 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_11802 s) (ec53842_1252_1_19803 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7531 ec53842_1252_1_8594) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21164 ι ec_h0 C c k d s B (ec53842_1252_1_11802 s) (ec53842_1252_1_19803 ι ec_h0 d s) ec53842_1252_1_7531 ec53842_1252_1_8594 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_239 s) ec53842_1252_1_7476 (nat_lit 16) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_1005 (ec53842_1252_1_239 s) (ec53842_1252_1_13289 s) (ec53842_1252_1_21977 ι ec_h0 C c k d s B))) (ec53842_1252_1_21851 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22192 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 131891199)) ec53842_1252_1_11008) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_11008 Bool.false (nat_lit 131891199) (ec53842_1252_1_22168 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22209 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9022 ec53842_1252_1_9802) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_9022 ec53842_1252_1_9802 Bool.true Bool.false (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_8954 Bool.true (nat_lit 12884901880791039) (ec53842_1252_1_20933 ι ec_h0 C c k d s B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_6049 ec53842_1252_1_6628 (ec53842_1252_1_20932 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_5921 (nat_lit 18446744073709551616) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_204 ec53842_1252_1_576 (ec53842_1252_1_12778 s) (ec53842_1252_1_21801 ι ec_h0 C c k d s B))) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_1889 (ec53842_1252_1_12169 k) (ec53842_1252_1_19749 k s) (ec53842_1252_1_21759 ι ec_h0 C c k d s B)) (ec53842_1252_1_20010 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_9748 Bool.false (nat_lit 99) (ec53842_1252_1_20922 ι ec_h0 C c k d s B (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_19888 ι ec_h0 C c d) ec53842_1252_1_8050 ec53842_1252_1_6918 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_4889 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20779 ι ec_h0 C c k d s B) (ec53842_1252_1_21517 ι ec_h0 C c k d s B)) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_2715 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_20007 ι ec_h0 C c k d s) (ec53842_1252_1_21726 ι ec_h0 C c k d s B)) (ec53842_1252_1_19901 ι ec_h0 C c d)))

private theorem ec53842_1252_1_22212 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_10752 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11018 ec53842_1252_1_10752) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11018 ec53842_1252_1_10752 Bool.false Bool.false (ec53842_1252_1_22192 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22224 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10849 ec53842_1252_1_11169) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10849 ec53842_1252_1_11169 Bool.true Bool.true (ec53842_1252_1_22209 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22256 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real ec53842_1252_1_327 ec53842_1252_1_2813 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7377 ec53842_1252_1_8433) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21170 ι ec_h0 C c k d s B ec53842_1252_1_2813 ec53842_1252_1_327 ec53842_1252_1_7377 ec53842_1252_1_8433 (ec53842_1252_1_21985 ι ec_h0 C c k d s B) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_4006 ec53842_1252_1_327 (ec53842_1252_1_20256 ι ec_h0 C c k d s B) (ec53842_1252_1_21876 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22257 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7377 ec53842_1252_1_8433) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22256 ι ec_h0 C c k d s B (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec53842_1252_1_22281 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 3758094745599)) ec53842_1252_1_9991) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_9991 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_22257 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22351 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19851 ι ec_h0 d s) ec53842_1252_1_3095) (Nat.add ec53842_1252_1_8154 ec53842_1252_1_7510) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_19851 ι ec_h0 d s) ec53842_1252_1_3095 ec53842_1252_1_8154 ec53842_1252_1_7510 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_3212 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_19991 ι ec_h0 C c k d s) (ec53842_1252_1_21922 ι ec_h0 C c k d s B)) (ec53842_1252_1_21179 ι ec_h0 C c k d s B (nat_lit 8) (ec53842_1252_1_21984 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22381 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19782 ι ec_h0 d) (ec53842_1252_1_19782 ι ec_h0 d)) (Nat.add ec53842_1252_1_7652 ec53842_1252_1_7652) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21196 ι ec_h0 C c k d s B (ec53842_1252_1_19782 ι ec_h0 d) ec53842_1252_1_7652 ec53842_1252_1_7652 (ec53842_1252_1_21970 ι ec_h0 C c k d s B) (ec53842_1252_1_21970 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22398 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10523 ec53842_1252_1_10694) (Bool.or Bool.false Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_10523 ec53842_1252_1_10694 Bool.false Bool.true (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_10502 Bool.false (nat_lit 99) (ec53842_1252_1_20923 ι ec_h0 C c k d s B (ec53842_1252_1_19860 s B) (ec53842_1252_1_19811 s B) ec53842_1252_1_9600 ec53842_1252_1_7148 (ec53842_1252_1_20931 ι ec_h0 C c k d s B (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_7255 ec53842_1252_1_7483 (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_3324 (ec53842_1252_1_12272 s) (ec53842_1252_1_20270 ι ec_h0 C c k d s B) (ec53842_1252_1_21693 ι ec_h0 C c k d s B)) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_3719 (ec53842_1252_1_19754 B) (ec53842_1252_1_20430 ι ec_h0 C c k d s B) (ec53842_1252_1_21656 ι ec_h0 C c k d s B))) (ec53842_1252_1_20917 ι ec_h0 C c k d s B ec53842_1252_1_2993 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19954 ι ec_h0 C c k d s) (ec53842_1252_1_21705 ι ec_h0 C c k d s B)) (ec53842_1252_1_20319 s B hB))) (ec53842_1252_1_20929 ι ec_h0 C c k d s B ec53842_1252_1_10671 Bool.true (nat_lit 299) (ec53842_1252_1_20933 ι ec_h0 C c k d s B (ec53842_1252_1_12664 s) (ec53842_1252_1_12463 s) ec53842_1252_1_8331 ec53842_1252_1_9562 (ec53842_1252_1_20932 ι ec_h0 C c k d s B (ec53842_1252_1_12466 s) ec53842_1252_1_8287 (nat_lit 65536) (ec53842_1252_1_20920 ι ec_h0 C c k d s B ec53842_1252_1_5443 (ec53842_1252_1_12466 s) (ec53842_1252_1_20875 ι ec_h0 C c k d s B) (ec53842_1252_1_21381 ι ec_h0 C c k d s B))) (ec53842_1252_1_20925 ι ec_h0 C c k d s B (ec53842_1252_1_12128 s) ec53842_1252_1_965 ec53842_1252_1_8187 ec53842_1252_1_6069 (ec53842_1252_1_21490 ι ec_h0 C c k d s B) (ec53842_1252_1_21817 ι ec_h0 C c k d s B)) (ec53842_1252_1_13635 s)))

private theorem ec53842_1252_1_22451 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (Nat.add (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) (Nat.mul (Nat.succ n) (Nat.add (ec53842_1252_1_6997 ec53842_1252_1_2098) (Nat.mul (nat_lit 2) ec53842_1252_1_7460))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) s_1 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 s)) (ec53842_1252_1_19782 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 s)) (ec53842_1252_1_19782 ι ec_h0 d) (Nat.mul (nat_lit 2) ec53842_1252_1_7460) (ec53842_1252_1_6997 ec53842_1252_1_2098) (ec53842_1252_1_21174 ι ec_h0 C c k d s B (ec53842_1252_1_239 s) ec53842_1252_1_7460 (nat_lit 2) (ec53842_1252_1_21982 ι ec_h0 C c k d s B)) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_2098 (ec53842_1252_1_19782 ι ec_h0 d) (ec53842_1252_1_19933 ι ec_h0 C c d s) (ec53842_1252_1_21967 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22453 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (Nat.add (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) (Nat.mul (Nat.succ (nat_lit 395673599)) (Nat.add (ec53842_1252_1_6997 ec53842_1252_1_2098) (Nat.mul (nat_lit 2) ec53842_1252_1_7460))))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) s_1 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 s)) (ec53842_1252_1_19782 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22451 ι ec_h0 C c k d s B (nat_lit 395673599)

private theorem ec53842_1252_1_22454 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) s_1 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 s)) (ec53842_1252_1_19782 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22453 ι ec_h0 C c k d s B (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_22455 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) Bool.true → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_239 s)) (ec53842_1252_1_19782 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22454 ι ec_h0 C c k d s B Bool.true

private theorem ec53842_1252_1_22468 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7191 ec53842_1252_1_7918) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21164 ι ec_h0 C c k d s B ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_7191 ec53842_1252_1_7918 (ec53842_1252_1_21165 ι ec_h0 C c k d s B ec53842_1252_1_576 ec53842_1252_1_7098 (nat_lit 18446744073709551616) (ec53842_1252_1_21158 ι ec_h0 C c k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83369143549551913809252967399098625141191480000)) (ec53842_1252_1_21996 ι ec_h0 C c k d s B))) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_2591 (ec53842_1252_1_12169 k) (ec53842_1252_1_19961 ι ec_h0 C c k d s) (ec53842_1252_1_21948 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22470 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_7191 ec53842_1252_1_7918) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_22468 ι ec_h0 C c k d s B (ec53842_1252_1_20010 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22471 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_239 s) (ec53842_1252_1_239 s)) (Nat.add ec53842_1252_1_7460 ec53842_1252_1_7460) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_239 s) (ec53842_1252_1_239 s) ec53842_1252_1_7460 ec53842_1252_1_7460 (ec53842_1252_1_21982 ι ec_h0 C c k d s B) (ec53842_1252_1_21982 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22480 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11895 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7873 ec53842_1252_1_7170) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_11895 k) ec53842_1252_1_965 ec53842_1252_1_7873 ec53842_1252_1_7170 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_2482 (ec53842_1252_1_11895 k) (ec53842_1252_1_19919 ι ec_h0 C c d s) (ec53842_1252_1_21955 ι ec_h0 C c k d s B)) (ec53842_1252_1_22001 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22481 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 1129862581933500792831999999)) ec53842_1252_1_9746) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_9746 Bool.true (nat_lit 1129862581933500792831999999) (ec53842_1252_1_22470 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22499 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_10480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9794 ec53842_1252_1_10480) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_9794 ec53842_1252_1_10480 Bool.true Bool.false (ec53842_1252_1_22481 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22544 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19811 s B) (ec53842_1252_1_19860 s B) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10329 ec53842_1252_1_8341) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21170 ι ec_h0 C c k d s B (ec53842_1252_1_19860 s B) (ec53842_1252_1_19811 s B) ec53842_1252_1_10329 ec53842_1252_1_8341 (ec53842_1252_1_21172 ι ec_h0 C c k d s B (ec53842_1252_1_12272 s) (ec53842_1252_1_19754 B) ec53842_1252_1_8468 ec53842_1252_1_8552 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_4316 (ec53842_1252_1_12272 s) (ec53842_1252_1_20358 ι ec_h0 C c k d s B) (ec53842_1252_1_21864 ι ec_h0 C c k d s B)) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_4395 (ec53842_1252_1_19754 B) (ec53842_1252_1_20422 ι ec_h0 C c k d s B) (ec53842_1252_1_21852 ι ec_h0 C c k d s B))) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_3896 (ec53842_1252_1_19811 s B) (ec53842_1252_1_19960 ι ec_h0 C c k d s) (ec53842_1252_1_21890 ι ec_h0 C c k d s B))

private theorem ec53842_1252_1_22545 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10329 ec53842_1252_1_8341) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22544 ι ec_h0 C c k d s B (ec53842_1252_1_20319 s B hB)

private theorem ec53842_1252_1_22562 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 3758094745599)) ec53842_1252_1_10936) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10936 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_22545 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_22570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11018 ec53842_1252_1_10752) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22212 ι ec_h0 C c k d s B (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10735 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_12121 s) (ec53842_1252_1_12128 s) ec53842_1252_1_9160 ec53842_1252_1_9206 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_6313 (ec53842_1252_1_12121 s) (ec53842_1252_1_20985 ι ec_h0 C c k d s B) (ec53842_1252_1_21568 ι ec_h0 C c k d s B)) (ec53842_1252_1_21567 ι ec_h0 C c k d s B) (ec53842_1252_1_12065 s)))

private theorem ec53842_1252_1_22582 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_12000 s) (ec53842_1252_1_12035 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9240 ec53842_1252_1_9683) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_12000 s) (ec53842_1252_1_12035 s) ec53842_1252_1_9240 ec53842_1252_1_9683 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_6573 (ec53842_1252_1_12000 s) (ec53842_1252_1_21088 ι ec_h0 C c k d s B) (ec53842_1252_1_21493 ι ec_h0 C c k d s B)) (ec53842_1252_1_22471 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22583 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9240 ec53842_1252_1_9683) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22582 ι ec_h0 C c k d s B (ec53842_1252_1_12018 s)

private theorem ec53842_1252_1_22595 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 131891199)) ec53842_1252_1_10873) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10873 Bool.false (nat_lit 131891199) (ec53842_1252_1_22583 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22658 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @Eq Real (ec53842_1252_1_19764 ι ec_h0 d) (ec53842_1252_1_13612 ι ec_h0 d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9016 ec53842_1252_1_9820) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_19764 ι ec_h0 d) (ec53842_1252_1_13612 ι ec_h0 d) ec53842_1252_1_9016 ec53842_1252_1_9820 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_5823 (ec53842_1252_1_19764 ι ec_h0 d) (ec53842_1252_1_20866 ι ec_h0 C c k d s B) (ec53842_1252_1_21692 ι ec_h0 C c k d s B)) (ec53842_1252_1_22381 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22659 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9016 ec53842_1252_1_9820) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22658 ι ec_h0 C c k d s B (ec53842_1252_1_13502 ι ec_h0 d)

private theorem ec53842_1252_1_22676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 131891199)) ec53842_1252_1_10851) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10851 Bool.false (nat_lit 131891199) (ec53842_1252_1_22659 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22714 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LE.le Real Real.instLE (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_19824 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8764 ec53842_1252_1_9931) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21168 ι ec_h0 C c k d s B (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_19824 ι ec_h0 d s) ec53842_1252_1_8764 ec53842_1252_1_9931 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_5120 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_20669 ι ec_h0 C c k d s B) (ec53842_1252_1_21786 ι ec_h0 C c k d s B)) (ec53842_1252_1_22351 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22874 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10459 ec53842_1252_1_10030) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_10459 ec53842_1252_1_10030 Bool.false Bool.false (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10438 Bool.false (nat_lit 1724033480733491199) (ec53842_1252_1_21170 ι ec_h0 C c k d s B (ec53842_1252_1_12247 s) (ec53842_1252_1_12466 s) ec53842_1252_1_7777 ec53842_1252_1_9274 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_2307 (ec53842_1252_1_12247 s) (ec53842_1252_1_19929 ι ec_h0 C c d s) (ec53842_1252_1_21962 ι ec_h0 C c k d s B)) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_6703 (ec53842_1252_1_12466 s) (ec53842_1252_1_21108 ι ec_h0 C c k d s B) (ec53842_1252_1_21445 ι ec_h0 C c k d s B)) (ec53842_1252_1_15419 s))) (ec53842_1252_1_22281 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22887 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8019 ec53842_1252_1_9706) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21164 ι ec_h0 C c k d s B (ec53842_1252_1_12408 k) (ec53842_1252_1_12147 k) ec53842_1252_1_8019 ec53842_1252_1_9706 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_12169 k) ec53842_1252_1_7908 (nat_lit 65536) (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_2591 (ec53842_1252_1_12169 k) (ec53842_1252_1_19961 ι ec_h0 C c k d s) (ec53842_1252_1_21948 ι ec_h0 C c k d s B))) (ec53842_1252_1_22480 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22888 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_8019 ec53842_1252_1_9706) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_22887 ι ec_h0 C c k d s B (ec53842_1252_1_19982 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_22898 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ (nat_lit 17240334807334911999999)) ec53842_1252_1_10658) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10658 Bool.true (nat_lit 17240334807334911999999) (ec53842_1252_1_22888 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22905 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_10944 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10680 ec53842_1252_1_10944) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_10680 ec53842_1252_1_10944 Bool.true Bool.false (ec53842_1252_1_22898 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_22915 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11141 ec53842_1252_1_10887) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11141 ec53842_1252_1_10887 Bool.false Bool.false (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_11134 Bool.false (nat_lit 131891199) (ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_13362 ι ec_h0 d s) ec53842_1252_1_9123 ec53842_1252_1_10721 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_6202 (ec53842_1252_1_19812 ι ec_h0 d s) (ec53842_1252_1_20966 ι ec_h0 C c k d s B) (ec53842_1252_1_21596 ι ec_h0 C c k d s B)) (ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_12000 s) (ec53842_1252_1_19788 ι ec_h0 d) ec53842_1252_1_9224 ec53842_1252_1_9089 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_6573 (ec53842_1252_1_12000 s) (ec53842_1252_1_21088 ι ec_h0 C c k d s B) (ec53842_1252_1_21493 ι ec_h0 C c k d s B)) (ec53842_1252_1_21657 ι ec_h0 C c k d s B)) (ec53842_1252_1_13311 ι ec_h0 d s))) (ec53842_1252_1_22595 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_22919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11391 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11438 ec53842_1252_1_11391) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11438 ec53842_1252_1_11391 Bool.false Bool.false (ec53842_1252_1_22915 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23015 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_9794 ec53842_1252_1_10480) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_22499 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_10450 Bool.false (nat_lit 3758358527999) (ec53842_1252_1_21168 ι ec_h0 C c k d s B (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_19888 ι ec_h0 C c d) ec53842_1252_1_9079 ec53842_1252_1_8206 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_6136 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_20913 ι ec_h0 C c k d s B) (ec53842_1252_1_21629 ι ec_h0 C c k d s B)) (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_3535 (ec53842_1252_1_19888 ι ec_h0 C c d) (ec53842_1252_1_19981 ι ec_h0 C c k d s) (ec53842_1252_1_21914 ι ec_h0 C c k d s B)) (ec53842_1252_1_19901 ι ec_h0 C c d)))

private theorem ec53842_1252_1_23021 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11138 ec53842_1252_1_11463) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11138 ec53842_1252_1_11463 Bool.true Bool.true (ec53842_1252_1_23015 ι ec_h0 C c S k genericMarker d s B)

private theorem ec53842_1252_1_23091 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11112 ec53842_1252_1_10868) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11112 ec53842_1252_1_10868 Bool.false Bool.false (ec53842_1252_1_21167 ι ec_h0 C c k d s B ec53842_1252_1_11109 Bool.false (nat_lit 131891199) (ec53842_1252_1_21175 ι ec_h0 C c k d s B (ec53842_1252_1_19861 ι ec_h0 d s) (ec53842_1252_1_14072 ι ec_h0 d s) ec53842_1252_1_8911 ec53842_1252_1_10657 (ec53842_1252_1_21158 ι ec_h0 C c k d s B ec53842_1252_1_5493 (ec53842_1252_1_19861 ι ec_h0 d s) (ec53842_1252_1_20784 ι ec_h0 C c k d s B) (ec53842_1252_1_21735 ι ec_h0 C c k d s B)) (ec53842_1252_1_21166 ι ec_h0 C c k d s B (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_19788 ι ec_h0 d) ec53842_1252_1_9053 ec53842_1252_1_9089 (ec53842_1252_1_21161 ι ec_h0 C c k d s B ec53842_1252_1_5978 (ec53842_1252_1_19854 ι ec_h0 d s) (ec53842_1252_1_20888 ι ec_h0 C c k d s B) (ec53842_1252_1_21658 ι ec_h0 C c k d s B)) (ec53842_1252_1_21657 ι ec_h0 C c k d s B)) (ec53842_1252_1_14001 ι ec_h0 d s))) (ec53842_1252_1_22676 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23094 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10103 ec53842_1252_1_11271) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22122 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_22398 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_23097 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11389 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11430 ec53842_1252_1_11389) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11430 ec53842_1252_1_11389 Bool.false Bool.false (ec53842_1252_1_23091 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23099 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_11363 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11436 ec53842_1252_1_11363) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B ec53842_1252_1_11436 ec53842_1252_1_11363 Bool.true Bool.true (ec53842_1252_1_23094 ι ec_h0 C c S k genericMarker d s B hB)

private theorem ec53842_1252_1_23203 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10242 ec53842_1252_1_11167) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22082 ι ec_h0 C c k d s B (ec53842_1252_1_22874 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23267 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_10680 ec53842_1252_1_10944) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_22905 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_22562 ι ec_h0 C c k d s B hB)

private theorem ec53842_1252_1_23270 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11507 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11365 ec53842_1252_1_11507) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11365 ec53842_1252_1_11507 Bool.true Bool.true (ec53842_1252_1_23267 ι ec_h0 C c S k genericMarker d s B hB)

private theorem ec53842_1252_1_23318 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11430 ec53842_1252_1_11389) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_23097 ι ec_h0 C c k d s B (ec53842_1252_1_22570 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23323 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11591 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11587 ec53842_1252_1_11591) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11587 ec53842_1252_1_11591 Bool.false Bool.false (ec53842_1252_1_23318 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23384 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11438 ec53842_1252_1_11391) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_22919 ι ec_h0 C c k d s B (ec53842_1252_1_23203 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23500 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11587 ec53842_1252_1_11591) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_23323 ι ec_h0 C c k d s B (ec53842_1252_1_23384 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23571 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11636 ec53842_1252_1_11668) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) ↦ ec53842_1252_1_23516_s841 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_23500 ι ec_h0 C c k d s B)

private theorem ec53842_1252_1_23572 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) ec53842_1252_1_11695 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11693 ec53842_1252_1_11695) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B ec53842_1252_1_11693 ec53842_1252_1_11695 Bool.true Bool.true (ec53842_1252_1_23571 ι ec_h0 C c S k genericMarker d s hs B)

private theorem ec53842_1252_1_23755 :
    ∀ (s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19775 s B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_21426 s B hB

private theorem ec53842_1252_1_23837 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_19964 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12169 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_20010 ι ec_h0 C c S k genericMarker

private theorem ec53842_1252_1_23839 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 435213295061266502917818636) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 435213295061266502917818636) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 435213295061266502917818636) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_2683 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_20013 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23840 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_19998 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23841 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15338 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_19971 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23842 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15338 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_19967 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23843 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) ec53842_1252_1_270 (ec53842_1252_1_13307 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_19985 ι ec_h0 C c k d s

private theorem ec53842_1252_1_23844 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20928 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23845 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21162 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21164 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23846 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21173 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23847 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) ec53842_1252_1_4643 (ec53842_1252_1_20704 ι ec_h0 C c k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21584 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23848 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20929 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23849 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20917 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23850 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21161 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23851 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) ec53842_1252_1_2813 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_5649 ec53842_1252_1_674) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21791 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23853 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21162 ι ec_h0 C c k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21167 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23854 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20925 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23855 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 950737949639244690543631748020317560) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 950737949639244690543631748020317560) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 950737949639244690543631748020317560) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_5649 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20920 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23856 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20933 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) ec53842_1252_1_2813 ec53842_1252_1_6242 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_20915 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2813) (Nat.mul n ec53842_1252_1_6242) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_20938 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23858 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83369143549551913809252967399098625141191480000) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83369143549551913809252967399098625141191480000) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83369143549551913809252967399098625141191480000) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83369143549551913809252967399098625141191480000) ec53842_1252_1_6931 (ec53842_1252_1_21153 ι ec_h0 C c k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6931 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (B : Real) ↦ ec53842_1252_1_21158 ι ec_h0 C c k d s B

private theorem ec53842_1252_1_23859 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real), Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LT.lt Real Real.instLT (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23753 s B) h

private theorem ec53842_1252_1_23860 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_23753 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_1252_1_23790 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec53842_1252_1_23753 s B) (ec53842_1252_1_23790 ι ec_h0 d s) (ec53842_1252_1_23859 ι ec_h0 d s B h) (ec53842_1252_1_23755 s B hB)

private theorem ec53842_1252_1_23863 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) (h : Not (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 435213295061266502917818636) ec53842_1252_1_2683 (ec53842_1252_1_15325 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10744 ec53842_1252_1_11093) (ec53842_1252_1_19159_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_18250_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_23842 ι ec_h0 C c k d s ec53842_1252_1_6538 ec53842_1252_1_9182 Bool.true Bool.false (ec53842_1252_1_23840 ι ec_h0 C c k d s ec53842_1252_1_6320 Bool.true (nat_lit 5898239) (ec53842_1252_1_15343 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12169 k) ec53842_1252_1_3224 ec53842_1252_1_4418 (ec53842_1252_1_15359 ι ec_h0 C c k d s (nat_lit 18446744073709551616) (ec53842_1252_1_16486 ι ec_h0 C c k d s)) (ec53842_1252_1_23837 ι ec_h0 C c k d s ec53842_1252_1_2396 (ec53842_1252_1_12169 k) (ec53842_1252_1_15299 ι ec_h0 C c k d s) (ec53842_1252_1_15339 ι ec_h0 C c k d s)) (ec53842_1252_1_23838 ι ec_h0 C c S k genericMarker))) (ec53842_1252_1_23842 ι ec_h0 C c k d s ec53842_1252_1_5751 ec53842_1252_1_7527 Bool.false Bool.false (ec53842_1252_1_23840 ι ec_h0 C c k d s ec53842_1252_1_5538 Bool.false (nat_lit 99) (ec53842_1252_1_23841 ι ec_h0 C c k d s (ec53842_1252_1_23756 ι ec_h0 d) (ec53842_1252_1_23796 ι ec_h0 C c d) ec53842_1252_1_2901 ec53842_1252_1_3635 (ec53842_1252_1_23839 ι ec_h0 C c k d s (nat_lit 1) (ec53842_1252_1_23756 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 435213295061266502917818636)) (ec53842_1252_1_23843 ι ec_h0 C c k d s)) (ec53842_1252_1_23837 ι ec_h0 C c k d s ec53842_1252_1_1197 (ec53842_1252_1_23796 ι ec_h0 C c d) (ec53842_1252_1_14532 ι ec_h0 C c d) (ec53842_1252_1_16376 ι ec_h0 C c k d s)) (ec53842_1252_1_19901 ι ec_h0 C c d))) (ec53842_1252_1_23840 ι ec_h0 C c k d s ec53842_1252_1_7364 Bool.false (nat_lit 99) (ec53842_1252_1_23841 ι ec_h0 C c k d s (ec53842_1252_1_12006 s ec53842_1252_1_2947) (ec53842_1252_1_23756 ι ec_h0 d) ec53842_1252_1_6085 ec53842_1252_1_2902 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_15338 ι ec_h0 C c k d s) (ec53842_1252_1_11878 s) ec53842_1252_1_2947 ec53842_1252_1_3854 ec53842_1252_1_3519 (ec53842_1252_1_23839 ι ec_h0 C c k d s ec53842_1252_1_1534 (ec53842_1252_1_11878 s) (ec53842_1252_1_14963 ι ec_h0 C c d) (ec53842_1252_1_16318 ι ec_h0 C c k d s)) (ec53842_1252_1_15340 ι ec_h0 C c k d s ec53842_1252_1_2813 ec53842_1252_1_3281 (nat_lit 1) (ec53842_1252_1_23839 ι ec_h0 C c k d s ec53842_1252_1_358 ec53842_1252_1_2813 (ec53842_1252_1_13547 ι ec_h0 d) (ec53842_1252_1_16456 ι ec_h0 C c k d s)))) (ec53842_1252_1_23837 ι ec_h0 C c k d s (nat_lit 1) (ec53842_1252_1_23756 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 435213295061266502917818636)) (ec53842_1252_1_23843 ι ec_h0 C c k d s)) (ec53842_1252_1_17750_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_22455 ι ec_h0 C c k d s B (ec53842_1252_1_23572 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_23846 ι ec_h0 C c k d s B ec53842_1252_1_11665 ec53842_1252_1_11664 Bool.true Bool.true (ec53842_1252_1_23400_s841 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_23270 ι ec_h0 C c S k genericMarker d s B hB (ec53842_1252_1_22044 ι ec_h0 C c k d s B (ec53842_1252_1_23846 ι ec_h0 C c k d s B ec53842_1252_1_10494 ec53842_1252_1_10895 Bool.true Bool.false (ec53842_1252_1_23853 ι ec_h0 C c k d s B ec53842_1252_1_10465 Bool.true (nat_lit 3758094745599) (ec53842_1252_1_23845 ι ec_h0 C c k d s B (ec53842_1252_1_23734 s B) (ec53842_1252_1_23795 ι ec_h0 d s) ec53842_1252_1_8688 ec53842_1252_1_8782 (ec53842_1252_1_23858 ι ec_h0 C c k d s B ec53842_1252_1_4980 (ec53842_1252_1_23734 s B) (ec53842_1252_1_20614 ι ec_h0 C c k d s B) (ec53842_1252_1_21807 ι ec_h0 C c k d s B)) (ec53842_1252_1_23850 ι ec_h0 C c k d s B ec53842_1252_1_5120 (ec53842_1252_1_23795 ι ec_h0 d s) (ec53842_1252_1_20669 ι ec_h0 C c k d s B) (ec53842_1252_1_21786 ι ec_h0 C c k d s B)) (ec53842_1252_1_23860 ι ec_h0 d s B hB h))) (ec53842_1252_1_22538_s841 ι ec_h0 C c S k genericMarker d s hs B))))) (ec53842_1252_1_23402_s841 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_23021 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_23846 ι ec_h0 C c k d s B ec53842_1252_1_10855 ec53842_1252_1_11220 Bool.false Bool.true (ec53842_1252_1_23853 ι ec_h0 C c k d s B ec53842_1252_1_10844 Bool.false (nat_lit 3758094745599) (ec53842_1252_1_22714 ι ec_h0 C c k d s B (ec53842_1252_1_23862_s841 ι ec_h0 C c S k genericMarker d s hs B hB h))) (ec53842_1252_1_23846 ι ec_h0 C c k d s B ec53842_1252_1_10146 ec53842_1252_1_10663 Bool.true Bool.true (ec53842_1252_1_23853 ι ec_h0 C c k d s B ec53842_1252_1_10120 Bool.true (nat_lit 74547224) (ec53842_1252_1_22189 ι ec_h0 C c k d s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_19803 ι ec_h0 d s) (ec53842_1252_1_11802 s) (ec53842_1252_1_18435_s841 ι ec_h0 C c S k genericMarker d s hs (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 950737949639244690543631748020317560) ec53842_1252_1_5649 (ec53842_1252_1_20904 ι ec_h0 C c k d s B) (Nat.add ec53842_1252_1_11643 ec53842_1252_1_11672) (ec53842_1252_1_12142 s) (ec53842_1252_1_23781 ι ec_h0 d s) (Nat.add ec53842_1252_1_7958 ec53842_1252_1_6360) (ec53842_1252_1_5737 ec53842_1252_1_4223) (ec53842_1252_1_23854 ι ec_h0 C c k d s B (ec53842_1252_1_11878 s) ec53842_1252_1_2972 ec53842_1252_1_7958 ec53842_1252_1_6360 (ec53842_1252_1_21565 ι ec_h0 C c k d s B) (ec53842_1252_1_23857 ι ec_h0 C c k d s B (nat_lit 4) (ec53842_1252_1_23851 ι ec_h0 C c k d s B))) (ec53842_1252_1_23855 ι ec_h0 C c k d s B ec53842_1252_1_4223 (ec53842_1252_1_23781 ι ec_h0 d s) (ec53842_1252_1_20624 ι ec_h0 C c k d s B) (ec53842_1252_1_21603 ι ec_h0 C c k d s B)) (nat_lit 99) (@Eq.refl Bool Bool.true) (ec53842_1252_1_23442_s841 ι ec_h0 C c S k genericMarker d s hs B hB (ec53842_1252_1_23844 ι ec_h0 C c k d s B ec53842_1252_1_11581 ec53842_1252_1_11607 Bool.true Bool.true (ec53842_1252_1_23099 ι ec_h0 C c S k genericMarker d s B hB (ec53842_1252_1_23844 ι ec_h0 C c k d s B ec53842_1252_1_9916 ec53842_1252_1_11137 Bool.true Bool.false (ec53842_1252_1_23848 ι ec_h0 C c k d s B ec53842_1252_1_9865 Bool.true (nat_lit 99) (ec53842_1252_1_23856 ι ec_h0 C c k d s B (ec53842_1252_1_23734 s B) (ec53842_1252_1_23795 ι ec_h0 d s) ec53842_1252_1_7680 ec53842_1252_1_7872 (ec53842_1252_1_23855 ι ec_h0 C c k d s B ec53842_1252_1_4032 (ec53842_1252_1_23734 s B) (ec53842_1252_1_20583 ι ec_h0 C c k d s B) (ec53842_1252_1_21622 ι ec_h0 C c k d s B)) (ec53842_1252_1_23849 ι ec_h0 C c k d s B ec53842_1252_1_4398 (ec53842_1252_1_23795 ι ec_h0 d s) (ec53842_1252_1_23852 ι ec_h0 C c k d s B) (ec53842_1252_1_23847 ι ec_h0 C c k d s B)) (ec53842_1252_1_23860 ι ec_h0 d s B hB h))) (ec53842_1252_1_22222_s841 ι ec_h0 C c S k genericMarker d s hs B))) (ec53842_1252_1_23001_s841 ι ec_h0 C c S k genericMarker d s hs B (ec53842_1252_1_22224 ι ec_h0 C c S k genericMarker d s B (ec53842_1252_1_23844 ι ec_h0 C c k d s B ec53842_1252_1_10411 ec53842_1252_1_10123 Bool.false Bool.true (ec53842_1252_1_23848 ι ec_h0 C c k d s B ec53842_1252_1_10384 Bool.false (nat_lit 99) (ec53842_1252_1_20922 ι ec_h0 C c k d s B (ec53842_1252_1_23795 ι ec_h0 d s) (ec53842_1252_1_19824 ι ec_h0 d s) ec53842_1252_1_7823 ec53842_1252_1_9128 (ec53842_1252_1_23855 ι ec_h0 C c k d s B ec53842_1252_1_4398 (ec53842_1252_1_23795 ι ec_h0 d s) (ec53842_1252_1_23852 ι ec_h0 C c k d s B) (ec53842_1252_1_23847 ι ec_h0 C c k d s B)) (ec53842_1252_1_23854 ι ec_h0 C c k d s B (ec53842_1252_1_23768 ι ec_h0 d s) ec53842_1252_1_3095 ec53842_1252_1_6798 ec53842_1252_1_6341 (ec53842_1252_1_23849 ι ec_h0 C c k d s B ec53842_1252_1_2515 (ec53842_1252_1_23768 ι ec_h0 d s) (ec53842_1252_1_19955 ι ec_h0 C c k d s) (ec53842_1252_1_21736 ι ec_h0 C c k d s B)) (ec53842_1252_1_23857 ι ec_h0 C c k d s B (nat_lit 8) (ec53842_1252_1_23851 ι ec_h0 C c k d s B))) (ec53842_1252_1_23862_s841 ι ec_h0 C c S k genericMarker d s hs B hB h))) (ec53842_1252_1_23848 ι ec_h0 C c k d s B ec53842_1252_1_10094 Bool.true (nat_lit 99) (ec53842_1252_1_23856 ι ec_h0 C c k d s B (ec53842_1252_1_12464 s) (ec53842_1252_1_11923 s) ec53842_1252_1_8300 ec53842_1252_1_7904 (ec53842_1252_1_20932 ι ec_h0 C c k d s B (ec53842_1252_1_12128 s) ec53842_1252_1_8188 (nat_lit 4) (ec53842_1252_1_23855 ι ec_h0 C c k d s B ec53842_1252_1_5309 (ec53842_1252_1_12128 s) (ec53842_1252_1_20858 ι ec_h0 C c k d s B) (ec53842_1252_1_21454 ι ec_h0 C c k d s B))) (ec53842_1252_1_23849 ι ec_h0 C c k d s B ec53842_1252_1_4643 (ec53842_1252_1_11923 s) (ec53842_1252_1_20704 ι ec_h0 C c k d s B) (ec53842_1252_1_21566 ι ec_h0 C c k d s B)) (ec53842_1252_1_18753_s841 ι ec_h0 C c S k genericMarker d s hs))))))))))))) (ec53842_1252_1_23853 ι ec_h0 C c k d s B ec53842_1252_1_10637 Bool.true (nat_lit 3758094745599) (ec53842_1252_1_23845 ι ec_h0 C c k d s B (ec53842_1252_1_12448 s) (ec53842_1252_1_11923 s) ec53842_1252_1_9248 ec53842_1252_1_8803 (ec53842_1252_1_21165 ι ec_h0 C c k d s B (ec53842_1252_1_12128 s) ec53842_1252_1_9183 (nat_lit 8) (ec53842_1252_1_23858 ι ec_h0 C c k d s B ec53842_1252_1_6445 (ec53842_1252_1_12128 s) (ec53842_1252_1_21040 ι ec_h0 C c k d s B) (ec53842_1252_1_21535 ι ec_h0 C c k d s B))) (ec53842_1252_1_23850 ι ec_h0 C c k d s B ec53842_1252_1_5253 (ec53842_1252_1_11923 s) (ec53842_1252_1_20697 ι ec_h0 C c k d s B) (ec53842_1252_1_21772 ι ec_h0 C c k d s B)) (ec53842_1252_1_18754_s841 ι ec_h0 C c S k genericMarker d s hs))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_23864 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Classical.byContradiction (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) (ec53842_1252_1_23863 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_23865 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes) (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → ec53842_1252_1_20353 ι ec_h0 d s p B (ec53842_1252_1_19699 s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ @Eq.mpr (ec53842_1252_1_20353 ι ec_h0 d s p B (ec53842_1252_1_19699 s B)) (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B)) (@id (@Eq Prop (ec53842_1252_1_20353 ι ec_h0 d s p B (ec53842_1252_1_19699 s B)) (ec53842_1252_1_19833 ι ec_h0 d s (ec53842_1252_1_19775 s B))) (@ec53842_1252_1_155 (ec53842_1252_1_20353 ι ec_h0 d s p B) (ec53842_1252_1_19833 ι ec_h0 d s) (ec53842_1252_1_19699 s B) (ec53842_1252_1_19775 s B) (@ec53842_1252_1_339 (ec53842_1252_1_20323 ι ec_h0 d s p B) (ec53842_1252_1_19874 ι ec_h0 d s) ec53842_1252_1_261 (@ec53842_1252_1_28 (ec53842_1252_1_20314 ι ec_h0 d s p B) (ec53842_1252_1_15088 ι ec_h0 d s) (@ec53842_1252_1_334 (ec53842_1252_1_20291 ι ec_h0 d s p B) (ec53842_1252_1_19852 ι ec_h0 d s) ec53842_1252_1_782 (@ec53842_1252_1_20354 ι ec_h0 d s p B (ec53842_1252_1_19785 ι ec_h0 d (ec53842_1252_1_19814 ι ec_h0 d s)) (ec53842_1252_1_19803 ι ec_h0 d s) (ec53842_1252_1_20658 ι ec_h0 d s p B) (ec53842_1252_1_19767 ι ec_h0 d (ec53842_1252_1_19861 ι ec_h0 d s)))) ec53842_1252_1_576)) (ec53842_1252_1_20378 s B))) (ec53842_1252_1_23864 ι ec_h0 C c S k genericMarker d s hs B hB)

private theorem ec53842_1252_1_24118_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (p : Nat.Primes), ec53842_1252_1_46 (ec53842_1252_1_533 p) s → ∀ (B : Real), ec53842_1252_1_261 ec53842_1252_1_576 B → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))) (OAI.NumberTheory.Transcendence.Mobile.Config.rankRatio (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.LoopD.cfg s p B)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.small s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @LE.le Real Real.instLE (@OAI.NumberTheory.Transcendence.LoopD.Engine.cost ι ec_h0 d (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast c) (Real.log (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.LoopD.ampU s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.large s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.LoopD.Engine.jets s B))) → @OAI.NumberTheory.Transcendence.LoopD.Engine.Bounds ι ec_h0 C c d s p B :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (p : Nat.Primes) (hp : ec53842_1252_1_46 (ec53842_1252_1_533 p) s) (B : Real) (hB : ec53842_1252_1_261 ec53842_1252_1_576 B) ↦ ec53842_1252_1_24117_s841 ι ec_h0 C c S k genericMarker d s hs p hp B hB (ec53842_1252_1_23865 ι ec_h0 C c S k genericMarker d s hs p B hB)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24118_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_24118_s841_oai
