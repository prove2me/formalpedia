-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19598_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:59.345413+00:00
-- url     : https://prove2.me/submissions/040636dc-8424-4e3c-abfb-9b57dcc273dd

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
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_84.hex_df.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18715_s841
import Theorems.hex_96.hex_90.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_18718_s841
import Theorems.hex_60.hex_9b.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19190_s841
import Theorems.hex_ae.hex_76.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19592_s841
import Theorems.hex_2e.hex_27.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19593_s841
import Theorems.hex_fe.hex_31.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19594_s841
import Theorems.hex_b1.hex_26.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19595_s841
import Theorems.hex_88.hex_61.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_19596_s841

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

theorem logTwo : Scale (L true 2) 1 false 1 1 := by norm_num [Scale, sgn, L_eq, den]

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

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

/-- The two here may be a defeq cast form. -/
theorem npowTwo (x : ℝ) (n : ℕ) (e : x = 2) :
    0 < x ^ n ∧ L true (x ^ n) = n := by
  rw [e, npowLog]
  norm_num [L_eq, den]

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

private theorem ec53842_1252_1_333 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false

private theorem ec53842_1252_1_336 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_199 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_199 ι ec_h0)

private theorem ec53842_1252_1_361 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) ec53842_1252_1_132) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4) ec53842_1252_1_132 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec53842_1252_1_132 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 4) ec53842_1252_1_132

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

private theorem ec53842_1252_1_595 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec53842_1252_1_482 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_1252_1_482

private theorem ec53842_1252_1_627 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec53842_1252_1_520 (nat_lit 1)

private theorem ec53842_1252_1_663 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 s ec53842_1252_1_524 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 804) ec53842_1252_1_524

private theorem ec53842_1252_1_665 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_524 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 804) ec53842_1252_1_524

private theorem ec53842_1252_1_668 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 804) ec53842_1252_1_524 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 804) ec53842_1252_1_524

private theorem ec53842_1252_1_711 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_750 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 8) ec53842_1252_1_440 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_760 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_524 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 804) ec53842_1252_1_524

private theorem ec53842_1252_1_789 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_794 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_1252_1_378 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_803 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s ec53842_1252_1_378 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_806 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) ec53842_1252_1_524) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 804) ec53842_1252_1_524

private theorem ec53842_1252_1_808 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_826 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_1252_1_378) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4194308) ec53842_1252_1_378

private theorem ec53842_1252_1_830 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_854 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) ec53842_1252_1_440), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 s ec53842_1252_1_440 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) ec53842_1252_1_440

private theorem ec53842_1252_1_952 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1006 :
    ∀ (n : Nat), @Eq Real ec53842_1252_1_886 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) → And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 n)) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_1252_1_886

private theorem ec53842_1252_1_1010 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1057 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s ec53842_1252_1_744 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1069 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2319450368) ec53842_1252_1_780

private theorem ec53842_1252_1_1076 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_780 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2319450368) ec53842_1252_1_780

private theorem ec53842_1252_1_1142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1186 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2319450368) ec53842_1252_1_780 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 2319450368) ec53842_1252_1_780

private theorem ec53842_1252_1_1189 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1218 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_1252_1_864 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_1252_1_864 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_1252_1_864

private theorem ec53842_1252_1_1275 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1282 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_1252_1_744) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_1252_1_744 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec53842_1252_1_744

private theorem ec53842_1252_1_1302 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 s ec53842_1252_1_780 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2319450368) ec53842_1252_1_780

private theorem ec53842_1252_1_1305 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) ec53842_1252_1_780) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_780 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2319450368) ec53842_1252_1_780

private theorem ec53842_1252_1_1315 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 → @LT.lt Real Real.instLT ec53842_1252_1_923 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923

private theorem ec53842_1252_1_1327 :
    @Eq Real ec53842_1252_1_886 ec53842_1252_1_886 :=
  @Eq.refl Real ec53842_1252_1_886

private theorem ec53842_1252_1_1805 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1813 :
    @LE.le Real Real.instLE ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.true)

private theorem ec53842_1252_1_1824 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_1830 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  ec53842_1252_1_1824.2

private theorem ec53842_1252_1_2103 :
    ∀ (c : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_1277 c) ec53842_1252_1_132 (ec53842_1252_1_1277 c) :=
  fun (c : Nat) ↦ ec53842_1252_1_514 (ec53842_1252_1_1277 c)

private theorem ec53842_1252_1_2118 :
    ∀ (C : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_1211 C) ec53842_1252_1_132 (ec53842_1252_1_1211 C) :=
  fun (C : Nat) ↦ ec53842_1252_1_514 (ec53842_1252_1_1211 C)

private theorem ec53842_1252_1_2248 :
    ∀ (C : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_2106 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_2106 C)

private theorem ec53842_1252_1_2318 :
    ∀ (c : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_2115 c) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (c : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_2115 c)

private theorem ec53842_1252_1_2929 :
    @Eq Real ec53842_1252_1_923 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_1252_1_923 ec53842_1252_1_576 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_482)

private theorem ec53842_1252_1_3611 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_711 (ec53842_1252_1_2913 ι ec_h0)

private theorem ec53842_1252_1_3625 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_854 (ec53842_1252_1_2913 ι ec_h0)

private theorem ec53842_1252_1_3687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_830 (ec53842_1252_1_2913 ι ec_h0)

private theorem ec53842_1252_1_3774 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_3631 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_3631 ι ec_h0)

private theorem ec53842_1252_1_3977 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_1252_1_576)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec53842_1252_1_2752 ec53842_1252_1_576 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_1252_1_4053 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_923 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2929

private theorem ec53842_1252_1_4672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 ec53842_1252_1_658 ec53842_1252_1_3818 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818

private theorem ec53842_1252_1_4686 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_658 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818

private theorem ec53842_1252_1_4691 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_658 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818

private theorem ec53842_1252_1_4695 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3912) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818

private theorem ec53842_1252_1_4697 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4530 ι ec_h0) → @LE.le Real Real.instLE x (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4706 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec53842_1252_1_4530 ι ec_h0) → @LE.le Real Real.instLE y (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4707 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_4530 ι ec_h0) (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4765 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4681 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_4681

private theorem ec53842_1252_1_4778 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_4681 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_4681

private theorem ec53842_1252_1_4779 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4530 ι ec_h0) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4782 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4530 ι ec_h0) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4787 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4681 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_4681 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_4681

private theorem ec53842_1252_1_4793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true (ec53842_1252_1_4530 ι ec_h0)

private theorem ec53842_1252_1_4808 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec53842_1252_1_4530 ι ec_h0) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec53842_1252_1_4530 ι ec_h0)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec53842_1252_1_4530 ι ec_h0)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec53842_1252_1_4530 ι ec_h0) (nat_lit 1048576)

private theorem ec53842_1252_1_5777 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046

private theorem ec53842_1252_1_5825 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046

private theorem ec53842_1252_1_5826 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046

private theorem ec53842_1252_1_5877 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 ec53842_1252_1_1114 ec53842_1252_1_5046 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046

private theorem ec53842_1252_1_5879 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5809

private theorem ec53842_1252_1_5880 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5809

private theorem ec53842_1252_1_5890 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5809 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5809

private theorem ec53842_1252_1_5892 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5809

private theorem ec53842_1252_1_5897 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5809 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5809

private theorem ec53842_1252_1_6011 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321

private theorem ec53842_1252_1_6013 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_636 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321

private theorem ec53842_1252_1_6016 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_636 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321

private theorem ec53842_1252_1_6020 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 ec53842_1252_1_636 ec53842_1252_1_5321 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321

private theorem ec53842_1252_1_6022 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec53842_1252_1_5900

private theorem ec53842_1252_1_6025 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec53842_1252_1_5900

private theorem ec53842_1252_1_6034 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_1252_1_5900 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_1252_1_5900 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_5900

private theorem ec53842_1252_1_6147 :
    @LE.le Real Real.instLE ec53842_1252_1_2752 ec53842_1252_1_576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_6167 :
    @LE.le Real Real.instLE ec53842_1252_1_576 ec53842_1252_1_2752 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_3977

private theorem ec53842_1252_1_6292 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_789 (ec53842_1252_1_5784 ι ec_h0)

private theorem ec53842_1252_1_6295 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_378 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_755 (ec53842_1252_1_5784 ι ec_h0)

private theorem ec53842_1252_1_6300 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_803 (ec53842_1252_1_5784 ι ec_h0)

private theorem ec53842_1252_1_7014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_780 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1076 (ec53842_1252_1_6536 ι ec_h0)

private theorem ec53842_1252_1_7050 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) d t :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1069 (ec53842_1252_1_6536 ι ec_h0)

private theorem ec53842_1252_1_7062 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1302 (ec53842_1252_1_6536 ι ec_h0)

private theorem ec53842_1252_1_7070 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2319450368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2319450368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2319450368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_780 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1305 (ec53842_1252_1_6536 ι ec_h0)

private theorem ec53842_1252_1_7111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7078 ι ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7078 ι ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_7078 ι ec_h0)

private theorem ec53842_1252_1_7112 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_7078 ι ec_h0)

private theorem ec53842_1252_1_7116 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7078 ι ec_h0) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_7078 ι ec_h0)

private theorem ec53842_1252_1_7132 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_7078 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_7078 ι ec_h0)

private theorem ec53842_1252_1_7225 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_120 ec53842_1252_1_1360 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_808 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_120 (ec53842_1252_1_558 ι ec_h0) ec53842_1252_1_1360 (ec53842_1252_1_3625 ι ec_h0)

private theorem ec53842_1252_1_8490 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 ec53842_1252_1_476 ec53842_1252_1_2734 :=
  ec53842_1252_1_4695 ec53842_1252_1_476 ec53842_1252_1_329 ec53842_1252_1_2734 ec53842_1252_1_4672

private theorem ec53842_1252_1_8736 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE (ec53842_1252_1_3779 ι ec_h0) (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4706 ι ec_h0 ec53842_1252_1_960 (ec53842_1252_1_3779 ι ec_h0) (ec53842_1252_1_4707 ι ec_h0)

private theorem ec53842_1252_1_9420 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 ec53842_1252_1_635 ec53842_1252_1_3881 :=
  ec53842_1252_1_5826 ec53842_1252_1_635 ec53842_1252_1_340 ec53842_1252_1_3881 ec53842_1252_1_5877

private theorem ec53842_1252_1_9544 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 ec53842_1252_1_505 ec53842_1252_1_4413 :=
  ec53842_1252_1_6011 ec53842_1252_1_505 ec53842_1252_1_329 ec53842_1252_1_4413 ec53842_1252_1_6020

private theorem ec53842_1252_1_9661 :
    ∀ (c : Nat), @LE.le Real Real.instLE (ec53842_1252_1_402 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (c : Nat) ↦ ec53842_1252_1_361 (ec53842_1252_1_1277 c) ec53842_1252_1_748 (ec53842_1252_1_402 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_1277 c) (nat_lit 1) (ec53842_1252_1_344 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2103 c)) (ec53842_1252_1_2318 c) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_2115 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_344 c) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_2318 c) (ec53842_1252_1_497 (ec53842_1252_1_1277 c) (nat_lit 1) (ec53842_1252_1_344 c) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2103 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules c).1)

private theorem ec53842_1252_1_9662 :
    ∀ (C : Nat), @LE.le Real Real.instLE (ec53842_1252_1_490 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (C : Nat) ↦ ec53842_1252_1_361 (ec53842_1252_1_1211 C) ec53842_1252_1_748 (ec53842_1252_1_490 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_1211 C) (nat_lit 1) (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2118 C)) (ec53842_1252_1_2248 C) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_2106 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_338 C) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_2248 C) (ec53842_1252_1_497 (ec53842_1252_1_1211 C) (nat_lit 1) (ec53842_1252_1_338 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_2118 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules C).1)

private theorem ec53842_1252_1_9687 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 ec53842_1252_1_264 ec53842_1252_1_1413 :=
  ec53842_1252_1_4695 ec53842_1252_1_264 ec53842_1252_1_340 ec53842_1252_1_1413 ec53842_1252_1_8490

private theorem ec53842_1252_1_9835 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_1252_1_378 (ec53842_1252_1_5784 ι ec_h0) ec53842_1252_1_85 ec53842_1252_1_1697 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_826 (ec53842_1252_1_5784 ι ec_h0) ec53842_1252_1_85 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6300 ι ec_h0)

private theorem ec53842_1252_1_10269 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) ec53842_1252_1_417 ec53842_1252_1_2727 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_7050 ι ec_h0 ec53842_1252_1_417 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_2727 (ec53842_1252_1_7062 ι ec_h0)

private theorem ec53842_1252_1_10461 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 ec53842_1252_1_392 ec53842_1252_1_2730 :=
  ec53842_1252_1_5826 ec53842_1252_1_392 ec53842_1252_1_335 ec53842_1252_1_2730 ec53842_1252_1_9420

private theorem ec53842_1252_1_10570 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 ec53842_1252_1_284 ec53842_1252_1_1502 :=
  ec53842_1252_1_6011 ec53842_1252_1_284 ec53842_1252_1_2752 ec53842_1252_1_1502 ec53842_1252_1_9544

private theorem ec53842_1252_1_10856 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2319450368) ec53842_1252_1_780 (ec53842_1252_1_6536 ι ec_h0) ec53842_1252_1_196 ec53842_1252_1_1657 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_7050 ι ec_h0 ec53842_1252_1_196 ec53842_1252_1_330 ec53842_1252_1_1657 (ec53842_1252_1_10269 ι ec_h0)

private theorem ec53842_1252_1_10871 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 ec53842_1252_1_223 ec53842_1252_1_1542 :=
  ec53842_1252_1_5826 ec53842_1252_1_223 ec53842_1252_1_330 ec53842_1252_1_1542 ec53842_1252_1_10461

private theorem ec53842_1252_1_11061 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1114 (nat_lit 1)) :=
  ec53842_1252_1_5825 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec53842_1252_1_10871

private theorem ec53842_1252_1_11631 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) (ec53842_1252_1_794 (ec53842_1252_1_5784 ι ec_h0) ec53842_1252_1_3986 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) (nat_lit 0) ec53842_1252_1_1162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_6284 ι ec_h0)) (ec53842_1252_1_6295 ι ec_h0 ec53842_1252_1_85 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6300 ι ec_h0)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_6284 ι ec_h0) ec53842_1252_1_1808 ec53842_1252_1_2577 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_6284 ι ec_h0) ec53842_1252_1_1071 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_6284 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_6284 ι ec_h0)) (ec53842_1252_1_6292 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9835 ι ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_6284 ι ec_h0) ec53842_1252_1_965 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1274 ec53842_1252_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_6284 ι ec_h0) ec53842_1252_1_576 ec53842_1252_1_749 (nat_lit 1048576) (ec53842_1252_1_6295 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec53842_1252_1_9835 ι ec_h0))) (ec53842_1252_1_6292 ι ec_h0 ec53842_1252_1_85 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1697 (ec53842_1252_1_6300 ι ec_h0)) (ec53842_1252_1_4808 ι ec_h0 ec53842_1252_1_576 (ec53842_1252_1_4697 ι ec_h0 ec53842_1252_1_960 (ec53842_1252_1_3779 ι ec_h0) (ec53842_1252_1_4707 ι ec_h0))).1)))

private theorem ec53842_1252_1_11699 :
    @LE.le Real Real.instLE ec53842_1252_1_858 ec53842_1252_1_596 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 3236) ec53842_1252_1_1114 ec53842_1252_1_5046 (Nat.add ec53842_1252_1_3799 ec53842_1252_1_7608) ec53842_1252_1_858 ec53842_1252_1_596 (Nat.mul (nat_lit 489) ec53842_1252_1_1664) (Nat.mul (nat_lit 64) ec53842_1252_1_2037) (ec53842_1252_1_5897 ec53842_1252_1_576 ec53842_1252_1_1664 (nat_lit 489) (ec53842_1252_1_5777 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec53842_1252_1_10871)) (ec53842_1252_1_5892 ec53842_1252_1_330 ec53842_1252_1_2037 (nat_lit 64) (ec53842_1252_1_5825 ec53842_1252_1_223 ec53842_1252_1_330 ec53842_1252_1_1542 ec53842_1252_1_10461)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_5880 ec53842_1252_1_3799 ec53842_1252_1_7608 Bool.false Bool.false (ec53842_1252_1_5890 ec53842_1252_1_3452 Bool.false (nat_lit 191) (ec53842_1252_1_5879 ec53842_1252_1_576 ec53842_1252_1_335 ec53842_1252_1_1599 ec53842_1252_1_2208 ec53842_1252_1_11061 (ec53842_1252_1_5777 ec53842_1252_1_392 ec53842_1252_1_335 ec53842_1252_1_2730 ec53842_1252_1_9420) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec53842_1252_1_576 ec53842_1252_1_2752 ec53842_1252_1_335 ec53842_1252_1_6167 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec53842_1252_1_335 ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec53842_1252_1_5880 ec53842_1252_1_4127 ec53842_1252_1_5599 Bool.false Bool.false (ec53842_1252_1_5879 ec53842_1252_1_887 ec53842_1252_1_602 ec53842_1252_1_1860 ec53842_1252_1_2635 (ec53842_1252_1_5892 ec53842_1252_1_576 ec53842_1252_1_1599 (nat_lit 297) ec53842_1252_1_11061) (ec53842_1252_1_5897 ec53842_1252_1_340 ec53842_1252_1_2371 (nat_lit 64) (ec53842_1252_1_5777 ec53842_1252_1_635 ec53842_1252_1_340 ec53842_1252_1_3881 ec53842_1252_1_5877)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 3912) ec53842_1252_1_658 ec53842_1252_1_3818 (Nat.add ec53842_1252_1_3761 ec53842_1252_1_3769) ec53842_1252_1_887 ec53842_1252_1_602 (Nat.mul (nat_lit 297) ec53842_1252_1_1107) (Nat.mul (nat_lit 64) ec53842_1252_1_1559) (ec53842_1252_1_4765 ec53842_1252_1_576 ec53842_1252_1_1107 (nat_lit 297) (ec53842_1252_1_4686 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912)) ec53842_1252_1_9687)) (ec53842_1252_1_4778 ec53842_1252_1_340 ec53842_1252_1_1559 (nat_lit 64) (ec53842_1252_1_4691 ec53842_1252_1_264 ec53842_1252_1_340 ec53842_1252_1_1413 ec53842_1252_1_8490)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_4681 ec53842_1252_1_3761 ec53842_1252_1_3769 Bool.false Bool.false (ec53842_1252_1_4787 ec53842_1252_1_3536 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec53842_1252_1_4681 ec53842_1252_1_887 ec53842_1252_1_583 ec53842_1252_1_1382 ec53842_1252_1_2296 (ec53842_1252_1_4778 ec53842_1252_1_576 ec53842_1252_1_1051 (nat_lit 297) (ec53842_1252_1_4691 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3912)) ec53842_1252_1_9687)) (ec53842_1252_1_4765 ec53842_1252_1_329 ec53842_1252_1_2050 (nat_lit 128) (ec53842_1252_1_4686 ec53842_1252_1_476 ec53842_1252_1_329 ec53842_1252_1_2734 ec53842_1252_1_4672)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 5776) ec53842_1252_1_636 ec53842_1252_1_5321 (Nat.add ec53842_1252_1_3136 ec53842_1252_1_3642) ec53842_1252_1_887 ec53842_1252_1_583 (Nat.mul (nat_lit 297) ec53842_1252_1_1247) (Nat.mul (nat_lit 128) ec53842_1252_1_1872) (ec53842_1252_1_6022 ec53842_1252_1_576 ec53842_1252_1_1247 (nat_lit 297) (ec53842_1252_1_6016 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec53842_1252_1_10570)) (ec53842_1252_1_6025 ec53842_1252_1_329 ec53842_1252_1_1872 (nat_lit 128) (ec53842_1252_1_6013 ec53842_1252_1_505 ec53842_1252_1_329 ec53842_1252_1_4413 ec53842_1252_1_6020)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec53842_1252_1_5900 ec53842_1252_1_3136 ec53842_1252_1_3642 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec53842_1252_1_5900 ec53842_1252_1_2870 Bool.false (nat_lit 593) (ec53842_1252_1_6034 ec53842_1252_1_576 ec53842_1252_1_2752 ec53842_1252_1_1157 ec53842_1252_1_1408 (ec53842_1252_1_6013 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec53842_1252_1_10570) (ec53842_1252_1_6016 ec53842_1252_1_284 ec53842_1252_1_2752 ec53842_1252_1_1502 ec53842_1252_1_9544) ec53842_1252_1_6167)) (ec53842_1252_1_6034 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_1252_1_2752) ec53842_1252_1_585 ec53842_1252_1_1962 ec53842_1252_1_2230 (ec53842_1252_1_6025 ec53842_1252_1_2752 ec53842_1252_1_1496 (nat_lit 594) (ec53842_1252_1_6013 ec53842_1252_1_284 ec53842_1252_1_2752 ec53842_1252_1_1502 ec53842_1252_1_9544)) (ec53842_1252_1_6022 ec53842_1252_1_329 ec53842_1252_1_1866 (nat_lit 256) (ec53842_1252_1_6016 ec53842_1252_1_505 ec53842_1252_1_329 ec53842_1252_1_4413 ec53842_1252_1_6020)) ec53842_1252_1_1824.1))))) (ec53842_1252_1_4787 ec53842_1252_1_3460 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_4681 ec53842_1252_1_579 ec53842_1252_1_340 ec53842_1252_1_2323 ec53842_1252_1_1432 (ec53842_1252_1_4778 ec53842_1252_1_329 ec53842_1252_1_1867 (nat_lit 2) (ec53842_1252_1_4691 ec53842_1252_1_476 ec53842_1252_1_329 ec53842_1252_1_2734 ec53842_1252_1_4672)) (ec53842_1252_1_4686 ec53842_1252_1_264 ec53842_1252_1_340 ec53842_1252_1_1413 ec53842_1252_1_8490) ec53842_1252_1_952))))) (ec53842_1252_1_5890 ec53842_1252_1_5441 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec53842_1252_1_5809 ec53842_1252_1_1584 ec53842_1252_1_330 ec53842_1252_1_4258 ec53842_1252_1_2033 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 ec53842_1252_1_5809 ec53842_1252_1_609 ec53842_1252_1_340 ec53842_1252_1_2438 ec53842_1252_1_2420 (ec53842_1252_1_5892 ec53842_1252_1_335 ec53842_1252_1_2298 (nat_lit 3) (ec53842_1252_1_5825 ec53842_1252_1_392 ec53842_1252_1_335 ec53842_1252_1_2730 ec53842_1252_1_9420)) (ec53842_1252_1_5825 ec53842_1252_1_635 ec53842_1252_1_340 ec53842_1252_1_3881 ec53842_1252_1_5877)) (ec53842_1252_1_5777 ec53842_1252_1_223 ec53842_1252_1_330 ec53842_1252_1_1542 ec53842_1252_1_10461) ec53842_1252_1_1805))))

private theorem ec53842_1252_1_11703 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_7078 ι ec_h0) (Nat.add ec53842_1252_1_3585 ec53842_1252_1_3777) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_7078 ι ec_h0) ec53842_1252_1_3585 ec53842_1252_1_3777 Bool.false Bool.false (ec53842_1252_1_7111 ι ec_h0 ec53842_1252_1_3321 Bool.false (nat_lit 1048575) (ec53842_1252_1_7116 ι ec_h0 ec53842_1252_1_858 ec53842_1252_1_596 ec53842_1252_1_1626 ec53842_1252_1_1992 (ec53842_1252_1_7132 ι ec_h0 ec53842_1252_1_576 ec53842_1252_1_1286 (nat_lit 489) (ec53842_1252_1_7070 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2319450368)) (ec53842_1252_1_10856 ι ec_h0))) (ec53842_1252_1_7112 ι ec_h0 ec53842_1252_1_330 ec53842_1252_1_1622 (nat_lit 64) (ec53842_1252_1_7014 ι ec_h0 ec53842_1252_1_196 ec53842_1252_1_330 ec53842_1252_1_1657 (ec53842_1252_1_10269 ι ec_h0))) ec53842_1252_1_11699)) (ec53842_1252_1_7111 ι ec_h0 ec53842_1252_1_3482 Bool.false (nat_lit 63) (ec53842_1252_1_7116 ι ec_h0 ec53842_1252_1_611 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1951 ec53842_1252_1_1989 (ec53842_1252_1_7132 ι ec_h0 ec53842_1252_1_330 ec53842_1252_1_1783 (nat_lit 1048576) (ec53842_1252_1_7070 ι ec_h0 ec53842_1252_1_196 ec53842_1252_1_330 ec53842_1252_1_1657 (ec53842_1252_1_10269 ι ec_h0))) (ec53842_1252_1_7014 ι ec_h0 ec53842_1252_1_417 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_2727 (ec53842_1252_1_7062 ι ec_h0)) (ec53842_1252_1_4808 ι ec_h0 ec53842_1252_1_330 (ec53842_1252_1_4706 ι ec_h0 (ec53842_1252_1_3068 ι ec_h0) ec53842_1252_1_607 (ec53842_1252_1_8736 ι ec_h0))).1))

private theorem ec53842_1252_1_11705 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE ec53842_1252_1_864 (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_1186 (ec53842_1252_1_6536 ι ec_h0) ec53842_1252_1_6056 ec53842_1252_1_864 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_1715 ec53842_1252_1_1922 (ec53842_1252_1_7112 ι ec_h0 ec53842_1252_1_576 ec53842_1252_1_1304 (nat_lit 8011776) (ec53842_1252_1_7014 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2319450368)) (ec53842_1252_1_10856 ι ec_h0))) (ec53842_1252_1_7070 ι ec_h0 ec53842_1252_1_417 (ec53842_1252_1_4530 ι ec_h0) ec53842_1252_1_2727 (ec53842_1252_1_7062 ι ec_h0)) (nat_lit 63) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_11703 ι ec_h0)

private theorem ec53842_1252_1_11721 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11631 ι ec_h0

private theorem ec53842_1252_1_11726 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_4530 ι ec_h0) → @LT.lt Real Real.instLT (ec53842_1252_1_4530 ι ec_h0) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4779 ι ec_h0

private theorem ec53842_1252_1_11733 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4793 ι ec_h0

private theorem ec53842_1252_1_11742 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_3611 ι ec_h0

private theorem ec53842_1252_1_11745 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5101 S) (ec53842_1252_1_5501 S)) (ec53842_1252_1_430 (ec53842_1252_1_6169 ι ec_h0 C c) (ec53842_1252_1_6589 ι ec_h0 C c))) (ec53842_1252_1_541 (ec53842_1252_1_430 (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) (ec53842_1252_1_239 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.true (ec53842_1252_1_4353 c) (nat_lit 3) Nat ec53842_1252_1_278 (fun (x : Nat) ↦ x) ec53842_1252_1_522)) ec53842_1252_1_7647)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_7666 (ec53842_1252_1_430 (ec53842_1252_1_5131 c) (ec53842_1252_1_5572 c))) ec53842_1252_1_9866)) (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ genericMarker.1.2.1.1

private theorem ec53842_1252_1_11748 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_3625 ι ec_h0

private theorem ec53842_1252_1_11749 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_1252_1_379)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_1252_1_379) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_1252_1_379

private theorem ec53842_1252_1_11753 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_3687 ι ec_h0

private theorem ec53842_1252_1_11764 :
    ∀ (C d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) d C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast d) (@Nat.cast Real Real.instNatCast C)) :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add d C

private theorem ec53842_1252_1_11766 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) n x → @LT.lt Real Real.instLT (ec53842_1252_1_4530 ι ec_h0) x :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_4782 ι ec_h0

private theorem ec53842_1252_1_11767 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_3631 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_3774 ι ec_h0

private theorem ec53842_1252_1_11795 :
    ∀ (d : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) y) :=
  fun (d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_239 d)

private theorem ec53842_1252_1_11796 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_120 ec53842_1252_1_1360 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_7225 ι ec_h0

private theorem ec53842_1252_1_11798 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 ec53842_1252_1_9866 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_6157 ι ec_h0 C) (ec53842_1252_1_6527 ι ec_h0 C)) (ec53842_1252_1_430 (ec53842_1252_1_5277 ι ec_h0) (ec53842_1252_1_5719 ι ec_h0)))) (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666))) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11745 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11837 :
    ∀ (d : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_239 d)

private theorem ec53842_1252_1_11883 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 s) → @LE.le Real Real.instLE (ec53842_1252_1_239 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_1252_1_239 s)

private theorem ec53842_1252_1_11897 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11744 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11744 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11744 s)

private theorem ec53842_1252_1_11915 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_1252_1_513 (ec53842_1252_1_11765 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_1252_1_513) (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ ec53842_1252_1_568 (ec53842_1252_1_11765 s)

private theorem ec53842_1252_1_11925 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5268 ι ec_h0) (ec53842_1252_1_5627 ι ec_h0)) (ec53842_1252_1_430 ec53842_1252_1_3007 ec53842_1252_1_3663)) (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666)) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11798 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11929 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_1252_1_278 (ec53842_1252_1_541 (ec53842_1252_1_430 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0)) ec53842_1252_1_7666) k :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ (ec53842_1252_1_11925 ι ec_h0 C c S k genericMarker).2

private theorem ec53842_1252_1_11979 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s))) :=
  fun (s : Nat) ↦ ec53842_1252_1_1006 (ec53842_1252_1_11765 s) ec53842_1252_1_1327

private theorem ec53842_1252_1_11990 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s))) :=
  fun (s : Nat) ↦ ec53842_1252_1_1006 (ec53842_1252_1_11744 s) ec53842_1252_1_1327

private theorem ec53842_1252_1_12046 :
    ∀ (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11782 C d) c)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11782 C d)) (@Nat.cast Real Real.instNatCast c)) :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11782 C d) c

private theorem ec53842_1252_1_12057 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11744 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11990 s).2

private theorem ec53842_1252_1_12058 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11765 s))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11765 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11979 s).2

private theorem ec53842_1252_1_12063 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11817 s)) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11817 s)).1

private theorem ec53842_1252_1_12070 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_1252_1_886 (ec53842_1252_1_11744 s)) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11990 s).1

private theorem ec53842_1252_1_12083 :
    ∀ (s : Nat) (y a b c : Real), @Eq Real (ec53842_1252_1_12039 s) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) y) c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12039 s)

private theorem ec53842_1252_1_12186 :
    ∀ (k : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11842 k)

private theorem ec53842_1252_1_12190 :
    ∀ (s : Nat), @Eq Real (ec53842_1252_1_12039 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12039 s)

private theorem ec53842_1252_1_12234 :
    ∀ (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11976 C c d)) :=
  fun (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_11976 C c d)).1

private theorem ec53842_1252_1_12286 :
    ∀ (s : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (ec53842_1252_1_12025 s) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12291 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (ec53842_1252_1_12025 s) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.true (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12294 :
    ∀ (C d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_239 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11860 C d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11860 C d)) :=
  fun (C d : Nat) ↦ ec53842_1252_1_11795 d (ec53842_1252_1_11860 C d)

private theorem ec53842_1252_1_12300 :
    ∀ (k : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11842 k) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (k : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.true (ec53842_1252_1_11842 k)).2.1

private theorem ec53842_1252_1_12356 :
    ∀ (k : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12130 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_1252_1_576)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 64) ec53842_1252_1_576) :=
  fun (k : Nat) ↦ ec53842_1252_1_587 (ec53842_1252_1_12130 k) ec53842_1252_1_576

private theorem ec53842_1252_1_12362 :
    ∀ (k : Nat), (@LE.le Real Real.instLE (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False) → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_12130 k) ec53842_1252_1_945

private theorem ec53842_1252_1_12460 :
    ∀ (s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_12241 s)) (ec53842_1252_1_12241 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_12241 s)

private theorem ec53842_1252_1_12552 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11976 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11790 ι ec_h0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_11976 C c d) (ec53842_1252_1_11790 ι ec_h0)

private theorem ec53842_1252_1_12566 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_11837 d (ec53842_1252_1_11731 ι ec_h0)).2.2.2.2.2

private theorem ec53842_1252_1_12572 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_239 s) ec53842_1252_1_379)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 s))) :=
  fun (s : Nat) ↦ (ec53842_1252_1_11883 s ec53842_1252_1_379 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_1252_1_12610 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0)))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_12566 ι ec_h0 d).2

private theorem ec53842_1252_1_12692 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_12546 ι ec_h0 C c d)).1

private theorem ec53842_1252_1_12758 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_12796 :
    ∀ (C c d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11860 C d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_11860 C d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12183 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_11860 C d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12183 C c d)) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_11860 C d) (ec53842_1252_1_12183 C c d)

private theorem ec53842_1252_1_12805 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) → @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s)

private theorem ec53842_1252_1_12838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53842_1252_1_452 (ec53842_1252_1_12669 ι ec_h0 d))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53842_1252_1_452) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53842_1252_1_452 (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_12920 :
    ∀ (C d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12885 C d)

private theorem ec53842_1252_1_12947 :
    ∀ (C d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12885 C d)

private theorem ec53842_1252_1_12975 :
    ∀ (C d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) d_1 t :=
  fun (C d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12885 C d)

private theorem ec53842_1252_1_12978 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (ec53842_1252_1_12825 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12825 ι ec_h0 d)

private theorem ec53842_1252_1_12987 :
    ∀ (C d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12885 C d)

private theorem ec53842_1252_1_13012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13014 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_132 (ec53842_1252_1_12901 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_514 (ec53842_1252_1_12901 ι ec_h0 C c d)

private theorem ec53842_1252_1_13043 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_830 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13048 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13053 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_854 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13063 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13073 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11827 s) (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_13074 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (ec53842_1252_1_12905 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_1252_1_12905 ι ec_h0 d)

private theorem ec53842_1252_1_13083 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_711 (ec53842_1252_1_12971 ι ec_h0 d)

private theorem ec53842_1252_1_13088 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_12962 ι ec_h0 d)

private theorem ec53842_1252_1_13094 :
    ∀ (C d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12918 C d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12918 C d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12918 C d) (Nat.add k l) Bool.false :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_12918 C d)

private theorem ec53842_1252_1_13107 :
    ∀ (C d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12918 C d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12918 C d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12918 C d) (Nat.add k l) (Bool.or s t) :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_12918 C d)

private theorem ec53842_1252_1_13112 :
    ∀ (C d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_12918 C d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_12918 C d)

private theorem ec53842_1252_1_13115 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11827 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_12025 s) (ec53842_1252_1_11827 s) (ec53842_1252_1_11915 s)

private theorem ec53842_1252_1_13129 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13056 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13056 ι ec_h0 d)

private theorem ec53842_1252_1_13160 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13093 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13093 ι ec_h0 d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13093 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13093 ι ec_h0 d)

private theorem ec53842_1252_1_13184 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13019 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13019 ι ec_h0 C c d)

private theorem ec53842_1252_1_13211 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec53842_1252_1_13149 ι ec_h0 d)) (ec53842_1252_1_13149 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_1252_1_13149 ι ec_h0 d)

private theorem ec53842_1252_1_13223 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_1252_1_12788 ι ec_h0 d) (ec53842_1252_1_11892 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12788 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_11892 s))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_1252_1_12788 ι ec_h0 d) (ec53842_1252_1_11892 s)

private theorem ec53842_1252_1_13265 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12183 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12183 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12183 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d)

private theorem ec53842_1252_1_13280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13212 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_1252_1_13212 ι ec_h0 d s)).1

private theorem ec53842_1252_1_13286 :
    ∀ (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_13273 C c d)

private theorem ec53842_1252_1_13305 :
    ∀ (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_13273 C c d)

private theorem ec53842_1252_1_13331 :
    ∀ (k : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → @LE.le Real Real.instLE (ec53842_1252_1_12400 k) ec53842_1252_1_3983) → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945 → False :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_1252_1_12130 k) ec53842_1252_1_945) (ec53842_1252_1_12400 k) ec53842_1252_1_3983

private theorem ec53842_1252_1_13333 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_1252_1_874 (ec53842_1252_1_12705 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_1252_1_874 (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec53842_1252_1_452)

private theorem ec53842_1252_1_13334 :
    ∀ (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_13273 C c d)

private theorem ec53842_1252_1_13345 :
    ∀ (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) d_1 t :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_13273 C c d)

private theorem ec53842_1252_1_13359 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)

private theorem ec53842_1252_1_13368 :
    ∀ (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13295 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13295 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add k l) Bool.false :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13295 C c d)

private theorem ec53842_1252_1_13382 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ec53842_1252_1_4873 ι ec_h0 (ec53842_1252_1_239 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ @id (ec53842_1252_1_4873 ι ec_h0 (ec53842_1252_1_239 k)) (@ec53842_1252_1_429 (ec53842_1252_1_5223 ι ec_h0) (ec53842_1252_1_5632 ι ec_h0) k (ec53842_1252_1_11929 ι ec_h0 C c S k genericMarker).1)

private theorem ec53842_1252_1_13386 :
    ∀ (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13295 C c d)

private theorem ec53842_1252_1_13389 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LT.lt Real Real.instLT (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_12905 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LE.le Real Real.instLE (ec53842_1252_1_11912 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11912 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11912 s)))))))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.true (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)

private theorem ec53842_1252_1_13394 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13295 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13295 C c d)

private theorem ec53842_1252_1_13407 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13295 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13295 C c d)

private theorem ec53842_1252_1_13413 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_12905 ι ec_h0 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11912 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ (ec53842_1252_1_13389 ι ec_h0 d s).1

private theorem ec53842_1252_1_13474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12546 ι ec_h0 C c d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_1252_1_12546 ι ec_h0 C c d) (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13502 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12758 ι ec_h0 d (ec53842_1252_1_12669 ι ec_h0 d)

private theorem ec53842_1252_1_13540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13420 ι ec_h0 C c d)) ec53842_1252_1_354) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_1252_1_13420 ι ec_h0 C c d) ec53842_1252_1_354

private theorem ec53842_1252_1_13586 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) ec53842_1252_1_1546 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) ec53842_1252_1_5382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add ec53842_1252_1_1546 ec53842_1252_1_5382) (Bool.or Bool.true Bool.false) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13386 C c d ec53842_1252_1_1546 ec53842_1252_1_5382 Bool.true Bool.false

private theorem ec53842_1252_1_13623 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1275 (ec53842_1252_1_13599 ι ec_h0 C c d)

private theorem ec53842_1252_1_13638 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1189 (ec53842_1252_1_13599 ι ec_h0 C c d)

private theorem ec53842_1252_1_13641 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1057 (ec53842_1252_1_13599 ι ec_h0 C c d)

private theorem ec53842_1252_1_13645 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1142 (ec53842_1252_1_13599 ι ec_h0 C c d)

private theorem ec53842_1252_1_13649 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11912 s))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ (ec53842_1252_1_13389 ι ec_h0 d s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_1252_1_13668 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13647 ι ec_h0 C c d)

private theorem ec53842_1252_1_13670 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13647 ι ec_h0 C c d)

private theorem ec53842_1252_1_13676 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13647 ι ec_h0 C c d)

private theorem ec53842_1252_1_13683 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11733 ι ec_h0 (nat_lit 2) (ec53842_1252_1_239 k) (ec53842_1252_1_13382 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13706 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13647 ι ec_h0 C c d)

private theorem ec53842_1252_1_13722 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13668 ι ec_h0 C c d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_13747 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) y l → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13647 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec53842_1252_1_13757 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) ec53842_1252_1_2229 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) ec53842_1252_1_4249 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2229 ec53842_1252_1_4249) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13676 ι ec_h0 C c d ec53842_1252_1_2229 ec53842_1252_1_4249

private theorem ec53842_1252_1_13772 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) ec53842_1252_1_1970 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) ec53842_1252_1_5513 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add ec53842_1252_1_1970 ec53842_1252_1_5513) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13676 ι ec_h0 C c d ec53842_1252_1_1970 ec53842_1252_1_5513

private theorem ec53842_1252_1_13794 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13535 ι ec_h0 C c d) → @LE.le Real Real.instLE (ec53842_1252_1_13535 ι ec_h0 C c d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_1252_1_13798 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1175 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)

private theorem ec53842_1252_1_13812 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) d t :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)

private theorem ec53842_1252_1_13822 :
    ∀ (k d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32047368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32047368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32047368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1175 d) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)

private theorem ec53842_1252_1_13831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_595 (ec53842_1252_1_12669 ι ec_h0 d) (@Fintype.card_pos (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (ec53842_1252_1_12227 ι ec_h0 d) (@instNonemptyOfInhabited (OAI.NumberTheory.Transcendence.PolyAction.Mon ι d) (@OAI.NumberTheory.Transcendence.PolyAction.Mon.instInhabited ι d)))

private theorem ec53842_1252_1_13832 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)

private theorem ec53842_1252_1_13836 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ (ec53842_1252_1_13831 ι ec_h0 d).1

private theorem ec53842_1252_1_13838 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_354)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_1252_1_354 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13535 ι ec_h0 C c d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ (ec53842_1252_1_13794 ι ec_h0 C c d).2.1

private theorem ec53842_1252_1_13841 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_524 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_760 (ec53842_1252_1_13830 ι ec_h0 d)

private theorem ec53842_1252_1_13855 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13807 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13807 k) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add k_1 l) Bool.true :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13807 k)

private theorem ec53842_1252_1_13858 :
    ∀ (k k_1 l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add k_1 l) (Bool.or s t) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13807 k)

private theorem ec53842_1252_1_13859 :
    ∀ (k k_1 : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) k_1 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.mul (Nat.succ n) k_1) s :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13807 k)

private theorem ec53842_1252_1_13866 :
    ∀ (k : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13807 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13807 k) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add k_1 l) Bool.false :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13807 k)

private theorem ec53842_1252_1_13875 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_663 (ec53842_1252_1_13830 ι ec_h0 d)

private theorem ec53842_1252_1_13876 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_524 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_665 (ec53842_1252_1_13830 ι ec_h0 d)

private theorem ec53842_1252_1_13903 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12025 s) :=
  fun (s : Nat) ↦ ec53842_1252_1_12805 s (ec53842_1252_1_11979 s).1 (ec53842_1252_1_13073 s)

private theorem ec53842_1252_1_13919 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_12613 ι ec_h0 C c d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_1252_1_13535 ι ec_h0 C c d))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12613 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d)

private theorem ec53842_1252_1_13921 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_13524 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13524 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12758 ι ec_h0 d (ec53842_1252_1_13524 ι ec_h0 d)

private theorem ec53842_1252_1_13958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (ec53842_1252_1_4530 ι ec_h0) (ec53842_1252_1_11842 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11766 ι ec_h0 (nat_lit 2) (ec53842_1252_1_11842 k) (ec53842_1252_1_13683 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13978 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true (ec53842_1252_1_4530 ι ec_h0) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_11733 ι ec_h0 (nat_lit 1) (ec53842_1252_1_11842 k) (ec53842_1252_1_13683 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_13994 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) ec53842_1252_1_3498 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) ec53842_1252_1_2567 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add ec53842_1252_1_3498 ec53842_1252_1_2567) (Bool.or Bool.true Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13858 k ec53842_1252_1_3498 ec53842_1252_1_2567 Bool.true Bool.true

private theorem ec53842_1252_1_14033 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) y) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) y) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_1252_1_13976 ι ec_h0 d)

private theorem ec53842_1252_1_14103 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12241 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s) ec53842_1252_1_576 (ec53842_1252_1_12241 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_12241 s))

private theorem ec53842_1252_1_14136 :
    ∀ (C d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) ec53842_1252_1_519 (ec53842_1252_1_12513 C d) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12975 C d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12513 C d) (ec53842_1252_1_12920 C d)

private theorem ec53842_1252_1_14151 :
    ∀ (C d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d)) (ec53842_1252_1_239 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12987 C d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12513 C d) (ec53842_1252_1_12920 C d)

private theorem ec53842_1252_1_14190 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14033 ι ec_h0 d (ec53842_1252_1_12205 ι ec_h0 d)

private theorem ec53842_1252_1_14198 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_519 ec53842_1252_1_3107 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13063 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)

private theorem ec53842_1252_1_14205 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_14189 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec53842_1252_1_14189 ι ec_h0 d)

private theorem ec53842_1252_1_14212 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_120 ec53842_1252_1_1360 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_808 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)

private theorem ec53842_1252_1_14214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_1315 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_4053 (ec53842_1252_1_13836 ι ec_h0 d)

private theorem ec53842_1252_1_14340 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 200) (ec53842_1252_1_12705 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) Bool.false (nat_lit 200) (nat_lit 0) (ec53842_1252_1_13333 ι ec_h0 d)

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

private theorem ec53842_1252_1_14499 :
    ∀ (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) ec53842_1252_1_519 (ec53842_1252_1_12618 C c d) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13345 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12618 C c d) (ec53842_1252_1_13334 C c d)

private theorem ec53842_1252_1_14512 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12183 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13305 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12618 C c d) (ec53842_1252_1_13334 C c d)

private theorem ec53842_1252_1_14513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13318 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13223 ι ec_h0 d s)

private theorem ec53842_1252_1_14514 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13149 ι ec_h0 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) ec53842_1252_1_576)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_13149 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_1252_1_13149 ι ec_h0 d))

private theorem ec53842_1252_1_14517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) ec53842_1252_1_576) (ec53842_1252_1_13149 ι ec_h0 d)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12039 s) ec53842_1252_1_576 (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13211 ι ec_h0 d)

private theorem ec53842_1252_1_14591 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11842 k))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12300 k (ec53842_1252_1_12186 k (ec53842_1252_1_11726 ι ec_h0 (ec53842_1252_1_11842 k) (ec53842_1252_1_11721 ι ec_h0) (ec53842_1252_1_13958 ι ec_h0 C c S k genericMarker)))

private theorem ec53842_1252_1_14625 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12962 ι ec_h0 d) ec53842_1252_1_62 ec53842_1252_1_1686 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13063 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)

private theorem ec53842_1252_1_14686 :
    ∀ (C d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d) ec53842_1252_1_62 (ec53842_1252_1_12283 C d) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12975 C d ec53842_1252_1_62 (ec53842_1252_1_338 C) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14136 C d)

private theorem ec53842_1252_1_14697 :
    ∀ (C d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d)) (ec53842_1252_1_338 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12987 C d ec53842_1252_1_62 (ec53842_1252_1_338 C) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14136 C d)

private theorem ec53842_1252_1_14702 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_14189 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_14189 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_14189 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_14189 ι ec_h0 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ (ec53842_1252_1_13359 ι ec_h0 d s (ec53842_1252_1_14189 ι ec_h0 d)).2.2.2.2.2

private theorem ec53842_1252_1_14814 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13613 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_13580 ι ec_h0 C c d) (ec53842_1252_1_13613 ι ec_h0 C c d) (ec53842_1252_1_13540 ι ec_h0 C c d)

private theorem ec53842_1252_1_14857 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_13456 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13638 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_13456 ι ec_h0 C c d) (ec53842_1252_1_13641 ι ec_h0 C c d)

private theorem ec53842_1252_1_14866 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) (ec53842_1252_1_11760 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13645 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_13456 ι ec_h0 C c d) (ec53842_1252_1_13641 ι ec_h0 C c d)

private theorem ec53842_1252_1_14958 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) ec53842_1252_1_836 (ec53842_1252_1_13520 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13812 k ec53842_1252_1_836 ec53842_1252_1_2752 (ec53842_1252_1_13520 k) (ec53842_1252_1_13832 k)

private theorem ec53842_1252_1_14977 :
    ∀ (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d) ec53842_1252_1_62 (ec53842_1252_1_12283 C d) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13345 C c d ec53842_1252_1_62 (ec53842_1252_1_344 c) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14499 C c d)

private theorem ec53842_1252_1_14986 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) (ec53842_1252_1_344 c) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13286 C c d ec53842_1252_1_62 (ec53842_1252_1_344 c) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14499 C c d)

private theorem ec53842_1252_1_14989 :
    ∀ (C d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_12885 C d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11860 C d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 (nat_lit 1)) :=
  fun (C d : Nat) ↦ ec53842_1252_1_12947 C d (nat_lit 1) (ec53842_1252_1_11860 C d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14686 C d)

private theorem ec53842_1252_1_15080 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec53842_1252_1_524 (ec53842_1252_1_13830 ι ec_h0 d) ec53842_1252_1_314 (ec53842_1252_1_13190 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_806 (ec53842_1252_1_13830 ι ec_h0 d) ec53842_1252_1_314 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13190 ι ec_h0 d) (ec53842_1252_1_13875 ι ec_h0 d)

private theorem ec53842_1252_1_15241 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) ec53842_1252_1_6205 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12183 C c d) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_13273 C c d) ec53842_1252_1_6205 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12183 C c d) (nat_lit 0) ec53842_1252_1_1832 (ec53842_1252_1_13394 C c d) (ec53842_1252_1_14512 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15249 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13273 C c d)) (ec53842_1252_1_11860 C d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 (nat_lit 1)) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13286 C c d (nat_lit 1) (ec53842_1252_1_11860 C d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14977 C c d)

private theorem ec53842_1252_1_15275 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12039 s)) (ec53842_1252_1_13447 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12978 ι ec_h0 d) (ec53842_1252_1_12190 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_1252_1_12825 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_12241 s) (ec53842_1252_1_12241 s) (ec53842_1252_1_12460 s))

private theorem ec53842_1252_1_15281 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) (ec53842_1252_1_12183 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13645 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_14857 ι ec_h0 C c d)

private theorem ec53842_1252_1_15282 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13638 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_14857 ι ec_h0 C c d)

private theorem ec53842_1252_1_15310 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) ec53842_1252_1_411 (ec53842_1252_1_13240 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13812 k ec53842_1252_1_411 ec53842_1252_1_859 (ec53842_1252_1_13240 k) (ec53842_1252_1_14958 k)

private theorem ec53842_1252_1_15348 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)

private theorem ec53842_1252_1_15350 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)

private theorem ec53842_1252_1_15351 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1913 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)

private theorem ec53842_1252_1_15352 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)

private theorem ec53842_1252_1_15360 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15364 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15365 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15368 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15370 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15371 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_15347 ι ec_h0 d)

private theorem ec53842_1252_1_15394 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) ec53842_1252_1_519 (ec53842_1252_1_14046 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14420 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d)

private theorem ec53842_1252_1_15396 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 ec53842_1252_1_519) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14416 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d)

private theorem ec53842_1252_1_15411 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12705 ι ec_h0 d) y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15365 ι ec_h0 d (ec53842_1252_1_12705 ι ec_h0 d)

private theorem ec53842_1252_1_15416 :
    ∀ (C c d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11860 C d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add (nat_lit 0) ec53842_1252_1_1146) Bool.true :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13295 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_11860 C d) (nat_lit 0) ec53842_1252_1_1146 (ec53842_1252_1_13407 C c d) (ec53842_1252_1_15249 C c d)

private theorem ec53842_1252_1_15420 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12613 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13623 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15282 ι ec_h0 C c d)

private theorem ec53842_1252_1_15430 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11792 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2012 (nat_lit 0)) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13668 ι ec_h0 C c d (ec53842_1252_1_11792 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2012 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_13647 ι ec_h0 C c d) (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_2012 (ec53842_1252_1_14866 ι ec_h0 C c d)) (ec53842_1252_1_13670 ι ec_h0 C c d)

private theorem ec53842_1252_1_15468 :
    ∀ (k : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) ec53842_1252_1_139 (ec53842_1252_1_12923 k) :=
  fun (k : Nat) ↦ ec53842_1252_1_13812 k ec53842_1252_1_139 ec53842_1252_1_576 (ec53842_1252_1_12923 k) (ec53842_1252_1_15310 k)

private theorem ec53842_1252_1_15470 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1175 ec53842_1252_1_139) :=
  fun (k : Nat) ↦ ec53842_1252_1_13822 k ec53842_1252_1_139 ec53842_1252_1_576 (ec53842_1252_1_12923 k) (ec53842_1252_1_15310 k)

private theorem ec53842_1252_1_15551 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_361 (ec53842_1252_1_12901 ι ec_h0 C c d) ec53842_1252_1_748 (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_538 (nat_lit 0) (ec53842_1252_1_438 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_13184 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13019 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_481 (ec53842_1252_1_13184 ι ec_h0 C c d) (ec53842_1252_1_497 (ec53842_1252_1_12901 ι ec_h0 C c d) (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec53842_1252_1_13014 ι ec_h0 C c d)) (ec53842_1252_1_12692 ι ec_h0 C c d))

private theorem ec53842_1252_1_15670 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) ec53842_1252_1_6453 Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1010 (ec53842_1252_1_13599 ι ec_h0 C c d) ec53842_1252_1_6453 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12613 ι ec_h0 C c d) (nat_lit 0) ec53842_1252_1_1097 (ec53842_1252_1_13670 ι ec_h0 C c d) (ec53842_1252_1_15420 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_15717 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d) ec53842_1252_1_62 (ec53842_1252_1_12988 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14420 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)

private theorem ec53842_1252_1_15718 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13535 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_744 ec53842_1252_1_62) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14393 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)

private theorem ec53842_1252_1_15727 :
    ∀ (C d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_12918 C d) (Nat.add ec53842_1252_1_3267 ec53842_1252_1_1146) Bool.false :=
  fun (C d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_12918 C d) (ec53842_1252_1_12012 C d) (ec53842_1252_1_11860 C d) ec53842_1252_1_3267 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_12918 C d) (ec53842_1252_1_239 d) (ec53842_1252_1_338 C) ec53842_1252_1_1832 ec53842_1252_1_1565 (ec53842_1252_1_12947 C d ec53842_1252_1_519 (ec53842_1252_1_239 d) (ec53842_1252_1_12513 C d) (ec53842_1252_1_12920 C d)) (ec53842_1252_1_12947 C d ec53842_1252_1_62 (ec53842_1252_1_338 C) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14136 C d))) (ec53842_1252_1_12987 C d (nat_lit 1) (ec53842_1252_1_11860 C d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14686 C d)) (ec53842_1252_1_11764 C d)

private theorem ec53842_1252_1_15850 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.mul (Nat.succ (nat_lit 8011711)) ec53842_1252_1_2175) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13859 k ec53842_1252_1_2175 Bool.true (nat_lit 8011711) (ec53842_1252_1_13855 k OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_2051 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13807 k)) (ec53842_1252_1_15470 k) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)

private theorem ec53842_1252_1_15912 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_14363 ι ec_h0 C c d)) (ec53842_1252_1_12613 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_744 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14416 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15717 ι ec_h0 C c d)

private theorem ec53842_1252_1_15930 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add ec53842_1252_1_2803 ec53842_1252_1_2012) Bool.false :=
  fun (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13295 C c d) (ec53842_1252_1_12325 C c d) (ec53842_1252_1_12183 C c d) ec53842_1252_1_2803 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13295 C c d) (ec53842_1252_1_11860 C d) (ec53842_1252_1_344 c) ec53842_1252_1_1097 ec53842_1252_1_1565 (ec53842_1252_1_13305 C c d (nat_lit 1) (ec53842_1252_1_11860 C d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14977 C c d)) (ec53842_1252_1_13305 C c d ec53842_1252_1_62 (ec53842_1252_1_344 c) (ec53842_1252_1_12283 C d) (ec53842_1252_1_14499 C c d))) (ec53842_1252_1_13286 C c d ec53842_1252_1_519 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12618 C c d) (ec53842_1252_1_13334 C c d)) (ec53842_1252_1_12046 C c d)

private theorem ec53842_1252_1_15940 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_1252_1_744 (ec53842_1252_1_13599 ι ec_h0 C c d)) ec53842_1252_1_5485 Bool.false → @LE.le Real Real.instLE (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_13599 ι ec_h0 C c d) ec53842_1252_1_5485 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_1732 ec53842_1252_1_1097 (ec53842_1252_1_15281 ι ec_h0 C c d) (ec53842_1252_1_15420 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false

private theorem ec53842_1252_1_16060 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_1792 (ec53842_1252_1_15303 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15350 ι ec_h0 d ec53842_1252_1_1792 (ec53842_1252_1_12205 ι ec_h0 d) (ec53842_1252_1_15303 ι ec_h0 d) (ec53842_1252_1_15352 ι ec_h0 d)

private theorem ec53842_1252_1_16077 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add ec53842_1252_1_3221 ec53842_1252_1_1146) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13647 ι ec_h0 C c d) (ec53842_1252_1_12633 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_3221 ec53842_1252_1_1146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13647 ι ec_h0 C c d) (ec53842_1252_1_12183 C c d) (ec53842_1252_1_11760 ι ec_h0) ec53842_1252_1_1565 ec53842_1252_1_1832 (ec53842_1252_1_13623 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_12183 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_14857 ι ec_h0 C c d)) (ec53842_1252_1_13623 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_11760 ι ec_h0) (ec53842_1252_1_13456 ι ec_h0 C c d) (ec53842_1252_1_13641 ι ec_h0 C c d))) (ec53842_1252_1_13645 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15282 ι ec_h0 C c d)) (ec53842_1252_1_12552 ι ec_h0 C c d)

private theorem ec53842_1252_1_16090 :
    ∀ (k : Nat), @LT.lt Real Real.instLT ec53842_1252_1_864 (ec53842_1252_1_12400 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add ec53842_1252_1_2196 ec53842_1252_1_1763) Bool.true :=
  fun (k : Nat) ↦ ec53842_1252_1_13855 k ec53842_1252_1_864 (ec53842_1252_1_12400 k) ec53842_1252_1_2196 ec53842_1252_1_1763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13807 k) ec53842_1252_1_576 ec53842_1252_1_1878 (nat_lit 8011776) (ec53842_1252_1_13798 k ec53842_1252_1_139 ec53842_1252_1_576 (ec53842_1252_1_12923 k) (ec53842_1252_1_15310 k))) (ec53842_1252_1_13822 k (nat_lit 1) (ec53842_1252_1_12400 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32047368)) (ec53842_1252_1_15468 k))

private theorem ec53842_1252_1_16097 :
    ∀ (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13295 C c d) (Nat.add ec53842_1252_1_1970 ec53842_1252_1_4187) (Bool.or Bool.false Bool.false) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_13386 C c d ec53842_1252_1_1970 ec53842_1252_1_4187 Bool.false Bool.false (ec53842_1252_1_13368 C c d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_344 c) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_13407 C c d) (ec53842_1252_1_14986 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules c).1) (ec53842_1252_1_15930 C c d)

private theorem ec53842_1252_1_16098 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16099 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16100 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16102 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116307449626109512305959039778160291577876) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116307449626109512305959039778160291577876) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116307449626109512305959039778160291577876) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16103 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16104 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16105 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16106 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16107 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16108 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16109 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16110 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16111 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) (x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16112 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_2752 ec53842_1252_1_6857 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_2752) (Nat.mul n ec53842_1252_1_6857) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16107 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_6857

private theorem ec53842_1252_1_16113 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) ec53842_1252_1_2157 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13647 ι ec_h0 C c d) (Nat.add ec53842_1252_1_4249 ec53842_1252_1_2157) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13676 ι ec_h0 C c d ec53842_1252_1_4249 ec53842_1252_1_2157 Bool.false Bool.false (ec53842_1252_1_16077 ι ec_h0 C c d)

private theorem ec53842_1252_1_16131 :
    ∀ (C d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_239 d) (ec53842_1252_1_11860 C d) :=
  fun (C d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_12885 C d) ec53842_1252_1_5385 (ec53842_1252_1_239 d) (ec53842_1252_1_11860 C d) ec53842_1252_1_2012 ec53842_1252_1_1097 (ec53842_1252_1_14151 C d) (ec53842_1252_1_14989 C d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_13107 C d ec53842_1252_1_4255 ec53842_1252_1_1932 Bool.false Bool.false (ec53842_1252_1_15727 C d) (ec53842_1252_1_13094 C d (ec53842_1252_1_490 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1732 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_12918 C d) (ec53842_1252_1_338 C) ec53842_1252_1_1732 (ec53842_1252_1_14697 C d)) (ec53842_1252_1_13112 C d) (ec53842_1252_1_9662 C)))

private theorem ec53842_1252_1_16146 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k)) (Nat.add ec53842_1252_1_5585 ec53842_1252_1_5187) Bool.true → @LT.lt Real Real.instLT ec53842_1252_1_3983 (ec53842_1252_1_12400 k) :=
  fun (k : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 32047368) ec53842_1252_1_1175 (ec53842_1252_1_13666 k) (Nat.add ec53842_1252_1_5585 ec53842_1252_1_5187) ec53842_1252_1_3983 (ec53842_1252_1_12400 k) (Nat.add ec53842_1252_1_2257 ec53842_1252_1_2655) (ec53842_1252_1_1322 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_13807 k) ec53842_1252_1_859 ec53842_1252_1_3056 ec53842_1252_1_2257 ec53842_1252_1_2655 (ec53842_1252_1_13822 k ec53842_1252_1_411 ec53842_1252_1_859 (ec53842_1252_1_13240 k) (ec53842_1252_1_14958 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_13807 k) ec53842_1252_1_2752 ec53842_1252_1_2492 (nat_lit 64) (ec53842_1252_1_13822 k ec53842_1252_1_836 ec53842_1252_1_2752 (ec53842_1252_1_13520 k) (ec53842_1252_1_13832 k)))) (ec53842_1252_1_13798 k (nat_lit 1) (ec53842_1252_1_12400 k) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32047368)) (ec53842_1252_1_15468 k)) (nat_lit 0) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_16170 :
    ∀ (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) ec53842_1252_1_5187 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_13807 k) (Nat.add ec53842_1252_1_5585 ec53842_1252_1_5187) (Bool.or Bool.false Bool.true) :=
  fun (k : Nat) ↦ ec53842_1252_1_13858 k ec53842_1252_1_5585 ec53842_1252_1_5187 Bool.false Bool.true (ec53842_1252_1_13858 k ec53842_1252_1_2436 ec53842_1252_1_4165 Bool.false Bool.false (ec53842_1252_1_13866 k ec53842_1252_1_859 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2291 (nat_lit 0) (ec53842_1252_1_13798 k ec53842_1252_1_411 ec53842_1252_1_859 (ec53842_1252_1_13240 k) (ec53842_1252_1_14958 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13807 k)) ec53842_1252_1_1813) (ec53842_1252_1_13859 k ec53842_1252_1_3932 Bool.false (nat_lit 63) (ec53842_1252_1_13866 k ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_2379 ec53842_1252_1_2051 (ec53842_1252_1_13798 k ec53842_1252_1_836 ec53842_1252_1_2752 (ec53842_1252_1_13520 k) (ec53842_1252_1_13832 k)) (ec53842_1252_1_15470 k) ec53842_1252_1_6147)))

private theorem ec53842_1252_1_16207 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_1154 (ec53842_1252_1_15105 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15350 ι ec_h0 d ec53842_1252_1_1154 (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_15105 ι ec_h0 d) (ec53842_1252_1_16060 ι ec_h0 d)

private theorem ec53842_1252_1_16217 :
    ∀ (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11860 C d) (ec53842_1252_1_12183 C c d) :=
  fun (C c d : Nat) ↦ ec53842_1252_1_1282 (ec53842_1252_1_13273 C c d) ec53842_1252_1_5412 (ec53842_1252_1_11860 C d) (ec53842_1252_1_12183 C c d) ec53842_1252_1_1146 ec53842_1252_1_1832 (ec53842_1252_1_15249 C c d) (ec53842_1252_1_14512 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_13386 C c d ec53842_1252_1_4187 ec53842_1252_1_1932 Bool.false Bool.false (ec53842_1252_1_15930 C c d) (ec53842_1252_1_13368 C c d (ec53842_1252_1_402 c) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1732 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_1252_1_13295 C c d) (ec53842_1252_1_344 c) ec53842_1252_1_1732 (ec53842_1252_1_14986 C c d)) (ec53842_1252_1_13394 C c d) (ec53842_1252_1_9661 c)))

private theorem ec53842_1252_1_16291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_14391 ι ec_h0 C c d) (Nat.add ec53842_1252_1_2926 ec53842_1252_1_1732) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_14391 ι ec_h0 C c d) (ec53842_1252_1_13558 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2926 ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_14391 ι ec_h0 C c d) (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1097 ec53842_1252_1_1832 (ec53842_1252_1_14393 ι ec_h0 C c d (nat_lit 1) (ec53842_1252_1_12613 ι ec_h0 C c d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_15717 ι ec_h0 C c d)) (ec53842_1252_1_14393 ι ec_h0 C c d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14046 ι ec_h0 C c d) (ec53842_1252_1_14413 ι ec_h0 C c d))) (ec53842_1252_1_14416 ι ec_h0 C c d ec53842_1252_1_62 (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_12988 ι ec_h0 C c d) (ec53842_1252_1_15394 ι ec_h0 C c d)) (ec53842_1252_1_13474 ι ec_h0 C c d)

private theorem ec53842_1252_1_16293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12905 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_668 (ec53842_1252_1_13830 ι ec_h0 d) (Nat.add ec53842_1252_1_2113 ec53842_1252_1_2623) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12905 ι ec_h0 d) (nat_lit 0) ec53842_1252_1_774 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec53842_1252_1_13871 ι ec_h0 d)) (ec53842_1252_1_13841 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_12905 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_1252_1_15080 ι ec_h0 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13871 ι ec_h0 d) ec53842_1252_1_2113 ec53842_1252_1_2623 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_13871 ι ec_h0 d) ec53842_1252_1_1385 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13871 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_12705 ι ec_h0 d) (nat_lit 0) ec53842_1252_1_1011 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13871 ι ec_h0 d)) (ec53842_1252_1_13876 ι ec_h0 d ec53842_1252_1_314 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13190 ι ec_h0 d) (ec53842_1252_1_13875 ι ec_h0 d)) (ec53842_1252_1_14214 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_13871 ι ec_h0 d) (ec53842_1252_1_12919 ι ec_h0 d) (ec53842_1252_1_12905 ι ec_h0 d) ec53842_1252_1_1445 ec53842_1252_1_696 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_13871 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1101 (nat_lit 200) (ec53842_1252_1_13841 ι ec_h0 d ec53842_1252_1_314 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13190 ι ec_h0 d) (ec53842_1252_1_13875 ι ec_h0 d))) (ec53842_1252_1_13876 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_12905 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec53842_1252_1_15080 ι ec_h0 d)) (ec53842_1252_1_14340 ι ec_h0 d)))

private theorem ec53842_1252_1_16297 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_750 (ec53842_1252_1_12971 ι ec_h0 d) ec53842_1252_1_3494 (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1122 (nat_lit 0) (ec53842_1252_1_13043 ι ec_h0 d ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)) (ec53842_1252_1_13129 ι ec_h0 d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13056 ι ec_h0 d) ec53842_1252_1_2461 ec53842_1252_1_1172 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_13056 ι ec_h0 d) ec53842_1252_1_576 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_756 ec53842_1252_1_1037 (ec53842_1252_1_13043 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_14212 ι ec_h0 d)) (ec53842_1252_1_13083 ι ec_h0 d ec53842_1252_1_120 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1360 (ec53842_1252_1_13053 ι ec_h0 d)) (ec53842_1252_1_1282 (ec53842_1252_1_12962 ι ec_h0 d) (ec53842_1252_1_2107 ec53842_1252_1_4254) ec53842_1252_1_576 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_1146 ec53842_1252_1_1832 (ec53842_1252_1_13088 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14625 ι ec_h0 d)) (ec53842_1252_1_13048 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_13093 ι ec_h0 d) ec53842_1252_1_1970 ec53842_1252_1_4254 Bool.false Bool.false (ec53842_1252_1_13160 ι ec_h0 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 (nat_lit 0) ec53842_1252_1_1732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_13093 ι ec_h0 d)) (ec53842_1252_1_13088 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)) ec53842_1252_1_4053) (ec53842_1252_1_13160 ι ec_h0 d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_923 ec53842_1252_1_576) (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_2789 ec53842_1252_1_2012 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec53842_1252_1_13093 ι ec_h0 d) ec53842_1252_1_923 ec53842_1252_1_576 ec53842_1252_1_1565 ec53842_1252_1_1097 (ec53842_1252_1_13048 ι ec_h0 d ec53842_1252_1_62 ec53842_1252_1_923 ec53842_1252_1_1686 (ec53842_1252_1_14198 ι ec_h0 d)) (ec53842_1252_1_13048 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_1252_1_14625 ι ec_h0 d))) (ec53842_1252_1_13088 ι ec_h0 d ec53842_1252_1_519 (ec53842_1252_1_12705 ι ec_h0 d) ec53842_1252_1_3107 (ec53842_1252_1_13012 ι ec_h0 d)) (ec53842_1252_1_13831 ι ec_h0 d).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_13056 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_741 (ec53842_1252_1_13129 ι ec_h0 d) (ec53842_1252_1_13083 ι ec_h0 d (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_14212 ι ec_h0 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec53842_1252_1_16308 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 ec53842_1252_1_695) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15348 ι ec_h0 d ec53842_1252_1_695 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14901 ι ec_h0 d) (ec53842_1252_1_16207 ι ec_h0 d)

private theorem ec53842_1252_1_16311 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_695 (ec53842_1252_1_14901 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15350 ι ec_h0 d ec53842_1252_1_695 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_14901 ι ec_h0 d) (ec53842_1252_1_16207 ι ec_h0 d)

private theorem ec53842_1252_1_16315 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_11912 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12905 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11912 s))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_13649 ι ec_h0 d s (ec53842_1252_1_13413 ι ec_h0 d s (ec53842_1252_1_16293 ι ec_h0 d) (ec53842_1252_1_12070 s))

private theorem ec53842_1252_1_16330 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13318 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12039 s) (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13369 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_12201 s (ec53842_1252_1_12825 ι ec_h0 d)) (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12083 s (ec53842_1252_1_12825 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13078 ι ec_h0 d) (ec53842_1252_1_13447 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_12978 ι ec_h0 d) (ec53842_1252_1_14103 ι ec_h0 d s)) (ec53842_1252_1_15275 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_13369 ι ec_h0 d s)) (ec53842_1252_1_12838 ι ec_h0 d)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_11912 s) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_1252_1_13066 ι ec_h0 d (ec53842_1252_1_12039 s)) (ec53842_1252_1_13369 ι ec_h0 d s) (ec53842_1252_1_13523 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12039 s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_12190 s) (ec53842_1252_1_14514 ι ec_h0 d s)) (ec53842_1252_1_12083 s (ec53842_1252_1_12905 ι ec_h0 d) (ec53842_1252_1_12241 s) (ec53842_1252_1_13149 ι ec_h0 d) (ec53842_1252_1_13523 ι ec_h0 d s) (ec53842_1252_1_12190 s) (ec53842_1252_1_13074 ι ec_h0 d) (ec53842_1252_1_14517 ι ec_h0 d s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_1252_1_13304 ι ec_h0 d s)) (ec53842_1252_1_11897 s))

private theorem ec53842_1252_1_16344 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13318 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13304 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_1252_1_13318 ι ec_h0 d s) (ec53842_1252_1_13304 ι ec_h0 d s) (ec53842_1252_1_16330 ι ec_h0 d s)

private theorem ec53842_1252_1_16368 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_436 (ec53842_1252_1_14816 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15350 ι ec_h0 d ec53842_1252_1_436 ec53842_1252_1_923 (ec53842_1252_1_14816 ι ec_h0 d) (ec53842_1252_1_16311 ι ec_h0 d)

private theorem ec53842_1252_1_16420 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_79 (ec53842_1252_1_14278 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15350 ι ec_h0 d ec53842_1252_1_79 (ec53842_1252_1_13544 ι ec_h0 d) (ec53842_1252_1_14278 ι ec_h0 d) (ec53842_1252_1_16368 ι ec_h0 d)

private theorem ec53842_1252_1_16439 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_6516 (ec53842_1252_1_16088 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_6516 (ec53842_1252_1_12088 s) (ec53842_1252_1_16088 ι ec_h0 C c k d s) (ec53842_1252_1_16099 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16452 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (ec53842_1252_1_14189 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15348 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_14189 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec53842_1252_1_16420 ι ec_h0 d)

private theorem ec53842_1252_1_16504 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_14410 ι ec_h0 C c d (ec53842_1252_1_4331 ec53842_1252_1_1773) (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_2012 ec53842_1252_1_1565 (ec53842_1252_1_15396 ι ec_h0 C c d) (ec53842_1252_1_15718 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14466 ι ec_h0 C c d ec53842_1252_1_1773 Bool.false Bool.false (ec53842_1252_1_16291 ι ec_h0 C c d) (ec53842_1252_1_14454 ι ec_h0 C c d (ec53842_1252_1_12708 ι ec_h0 C c d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1146 (nat_lit 0) (ec53842_1252_1_14450 ι ec_h0 C c d (ec53842_1252_1_12613 ι ec_h0 C c d) ec53842_1252_1_1146 (ec53842_1252_1_15912 ι ec_h0 C c d)) (ec53842_1252_1_14427 ι ec_h0 C c d) (ec53842_1252_1_15551 ι ec_h0 C c d)))

private theorem ec53842_1252_1_16505 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) ↦ ec53842_1252_1_12362 k (ec53842_1252_1_13331 k (ec53842_1252_1_12356 k (ec53842_1252_1_11726 ι ec_h0 (ec53842_1252_1_12130 k) (ec53842_1252_1_11721 ι ec_h0) (ec53842_1252_1_11766 ι ec_h0 (nat_lit 1) (ec53842_1252_1_12130 k) (ec53842_1252_1_13978 ι ec_h0 C c S k genericMarker)))) (ec53842_1252_1_16146 k (ec53842_1252_1_16170 k (ec53842_1252_1_13994 k (ec53842_1252_1_16090 k (ec53842_1252_1_1218 (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_12400 k) (ec53842_1252_1_11705 ι ec_h0) (ec53842_1252_1_11766 ι ec_h0 (nat_lit 0) (ec53842_1252_1_12400 k) (ec53842_1252_1_11733 ι ec_h0 (nat_lit 0) (ec53842_1252_1_12130 k) (ec53842_1252_1_13978 ι ec_h0 C c S k genericMarker))))) (ec53842_1252_1_15850 k)))))

private theorem ec53842_1252_1_16512 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_12705 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec53842_1252_1_13535 ι ec_h0 C c d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_564 (ec53842_1252_1_12705 ι ec_h0 d) (ec53842_1252_1_13535 ι ec_h0 C c d) (ec53842_1252_1_14214 ι ec_h0 d) (ec53842_1252_1_16504 ι ec_h0 C c d)

private theorem ec53842_1252_1_16530 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_6337 (ec53842_1252_1_16084 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_6337 (ec53842_1252_1_11825 s) (ec53842_1252_1_16084 ι ec_h0 C c k d s) (ec53842_1252_1_16439 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16586 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_11908 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_6173) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_6173 (ec53842_1252_1_11908 s) (ec53842_1252_1_16076 ι ec_h0 C c k d s) (ec53842_1252_1_16530 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16587 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_6173 (ec53842_1252_1_16076 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_6173 (ec53842_1252_1_11908 s) (ec53842_1252_1_16076 ι ec_h0 C c k d s) (ec53842_1252_1_16530 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16643 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_6060 (ec53842_1252_1_16071 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_6060 (ec53842_1252_1_12210 s) (ec53842_1252_1_16071 ι ec_h0 C c k d s) (ec53842_1252_1_16587 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5920 (ec53842_1252_1_16068 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5920 (ec53842_1252_1_11852 s) (ec53842_1252_1_16068 ι ec_h0 C c k d s) (ec53842_1252_1_16643 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16734 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5856 (ec53842_1252_1_16065 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5856 (ec53842_1252_1_11740 ι ec_h0) (ec53842_1252_1_16065 ι ec_h0 C c k d s) (ec53842_1252_1_16687 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16767 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5668 (ec53842_1252_1_16059 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5668 (ec53842_1252_1_11906 d) (ec53842_1252_1_16059 ι ec_h0 C c k d s) (ec53842_1252_1_16734 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5521 (ec53842_1252_1_16029 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5521 (ec53842_1252_1_12394 ι ec_h0 d) (ec53842_1252_1_16029 ι ec_h0 C c k d s) (ec53842_1252_1_16767 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16804 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5342 (ec53842_1252_1_15992 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5342 (ec53842_1252_1_13418 ι ec_h0 d s) (ec53842_1252_1_15992 ι ec_h0 C c k d s) (ec53842_1252_1_16789 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16814 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5201 (ec53842_1252_1_15986 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5201 (ec53842_1252_1_12222 C d) (ec53842_1252_1_15986 ι ec_h0 C c k d s) (ec53842_1252_1_16804 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16830 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_5144 (ec53842_1252_1_15973 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_5144 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15973 ι ec_h0 C c k d s) (ec53842_1252_1_16814 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16831 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12396 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_5144) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5144 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15973 ι ec_h0 C c k d s) (ec53842_1252_1_16814 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16832 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_12396 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_5144) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5144 (ec53842_1252_1_12396 C c d) (ec53842_1252_1_15973 ι ec_h0 C c k d s) (ec53842_1252_1_16814 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16876 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_8524 → @LE.le Real Real.instLE (ec53842_1252_1_12396 C c d) (ec53842_1252_1_12883 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8598 ec53842_1252_1_8524) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_12396 C c d) (ec53842_1252_1_12883 ι ec_h0 C c d) ec53842_1252_1_8598 ec53842_1252_1_8524 (ec53842_1252_1_16831 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16900 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_12883 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_4979) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_4979 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15955 ι ec_h0 C c k d s) (ec53842_1252_1_16830 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16901 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12883 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4979) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4979 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15955 ι ec_h0 C c k d s) (ec53842_1252_1_16830 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16902 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4979 (ec53842_1252_1_15955 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4979 (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_15955 ι ec_h0 C c k d s) (ec53842_1252_1_16830 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16952 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_8241 → @LE.le Real Real.instLE (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_13602 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8550 ec53842_1252_1_8241) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_8550 ec53842_1252_1_8241 (ec53842_1252_1_16901 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16991 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11835 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4775) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4775 (ec53842_1252_1_11835 s) (ec53842_1252_1_15947 ι ec_h0 C c k d s) (ec53842_1252_1_16902 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_16993 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4775 (ec53842_1252_1_15947 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4775 (ec53842_1252_1_11835 s) (ec53842_1252_1_15947 ι ec_h0 C c k d s) (ec53842_1252_1_16902 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17037 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12093 s) ec53842_1252_1_8442 → @Eq Real (ec53842_1252_1_12093 s) (ec53842_1252_1_11835 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8489 ec53842_1252_1_8442) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_11835 s) (ec53842_1252_1_12093 s) ec53842_1252_1_8489 ec53842_1252_1_8442 (ec53842_1252_1_16991 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17056 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_12093 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_4605) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_4605 (ec53842_1252_1_12093 s) (ec53842_1252_1_15942 ι ec_h0 C c k d s) (ec53842_1252_1_16993 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17057 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12093 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4605) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4605 (ec53842_1252_1_12093 s) (ec53842_1252_1_15942 ι ec_h0 C c k d s) (ec53842_1252_1_16993 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17058 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4605 (ec53842_1252_1_15942 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4605 (ec53842_1252_1_12093 s) (ec53842_1252_1_15942 ι ec_h0 C c k d s) (ec53842_1252_1_16993 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17082 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12249 s) ec53842_1252_1_8352 → @Eq Real (ec53842_1252_1_12249 s) (ec53842_1252_1_12093 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8421 ec53842_1252_1_8352) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_12093 s) (ec53842_1252_1_12249 s) ec53842_1252_1_8421 ec53842_1252_1_8352 (ec53842_1252_1_17057 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17088 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11906 d) (ec53842_1252_1_11740 ι ec_h0)) (Nat.add ec53842_1252_1_8822 ec53842_1252_1_8879) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s (ec53842_1252_1_11906 d) (ec53842_1252_1_11740 ι ec_h0) ec53842_1252_1_8822 ec53842_1252_1_8879 (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5668 (ec53842_1252_1_11906 d) (ec53842_1252_1_16059 ι ec_h0 C c k d s) (ec53842_1252_1_16734 ι ec_h0 C c k d s)) (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5856 (ec53842_1252_1_11740 ι ec_h0) (ec53842_1252_1_16065 ι ec_h0 C c k d s) (ec53842_1252_1_16687 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17101 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12249 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4378) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4378 (ec53842_1252_1_12249 s) (ec53842_1252_1_15931 ι ec_h0 C c k d s) (ec53842_1252_1_17058 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17102 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4378 (ec53842_1252_1_15931 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4378 (ec53842_1252_1_12249 s) (ec53842_1252_1_15931 ι ec_h0 C c k d s) (ec53842_1252_1_17058 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17103 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_12249 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_4378) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_4378 (ec53842_1252_1_12249 s) (ec53842_1252_1_15931 ι ec_h0 C c k d s) (ec53842_1252_1_17058 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17141 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_14678 ι ec_h0 d s) ec53842_1252_1_7863 → @LT.lt Real Real.instLT (ec53842_1252_1_12249 s) (ec53842_1252_1_14678 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8379 ec53842_1252_1_7863) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16109 ι ec_h0 C c k d s (ec53842_1252_1_12249 s) (ec53842_1252_1_14678 ι ec_h0 d s) ec53842_1252_1_8379 ec53842_1252_1_7863 (ec53842_1252_1_17101 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17161 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13602 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_4218) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_4218 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15894 ι ec_h0 C c k d s) (ec53842_1252_1_17102 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17162 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13602 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4218) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4218 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15894 ι ec_h0 C c k d s) (ec53842_1252_1_17102 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17163 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4218 (ec53842_1252_1_15894 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4218 (ec53842_1252_1_13602 ι ec_h0 C c d) (ec53842_1252_1_15894 ι ec_h0 C c k d s) (ec53842_1252_1_17102 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17199 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec53842_1252_1_13602 ι ec_h0 C c d))) (Nat.mul (nat_lit 10) ec53842_1252_1_8246) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16104 ι ec_h0 C c k d s (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_8246 (nat_lit 10) (ec53842_1252_1_17162 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17214 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13674 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_4034) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_4034 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15791 ι ec_h0 C c k d s) (ec53842_1252_1_17163 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17215 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13674 ι ec_h0 C c d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_4034) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_4034 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15791 ι ec_h0 C c k d s) (ec53842_1252_1_17163 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17216 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_4034 (ec53842_1252_1_15791 ι ec_h0 C c k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_4034 (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_15791 ι ec_h0 C c k d s) (ec53842_1252_1_17163 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17241 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_8185 → @Eq Real (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8371 ec53842_1252_1_8185) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_13672 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) ec53842_1252_1_8371 ec53842_1252_1_8185 (ec53842_1252_1_17199 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17242 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10620 ec53842_1252_1_10649) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10620 ec53842_1252_1_10649 Bool.false Bool.false (ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10595 Bool.false (nat_lit 5242879) (ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_12210 s) (ec53842_1252_1_11908 s) ec53842_1252_1_8978 ec53842_1252_1_8996 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_6060 (ec53842_1252_1_12210 s) (ec53842_1252_1_16071 ι ec_h0 C c k d s) (ec53842_1252_1_16587 ι ec_h0 C c k d s)) (ec53842_1252_1_16586 ι ec_h0 C c k d s) (ec53842_1252_1_12057 s))) (ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10626 Bool.false (nat_lit 36700159) (ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_11825 s) (ec53842_1252_1_11908 s) ec53842_1252_1_9051 ec53842_1252_1_8996 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_6337 (ec53842_1252_1_11825 s) (ec53842_1252_1_16084 ι ec_h0 C c k d s) (ec53842_1252_1_16439 ι ec_h0 C c k d s)) (ec53842_1252_1_16586 ι ec_h0 C c k d s) (ec53842_1252_1_11749 s)))

private theorem ec53842_1252_1_17267 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13689 ι ec_h0 C c d) ec53842_1252_1_8132 → @Eq Real (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8229 ec53842_1252_1_8132) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13689 ι ec_h0 C c d) ec53842_1252_1_8229 ec53842_1252_1_8132 (ec53842_1252_1_17215 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13689 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_3820) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_3820 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_15720 ι ec_h0 k d s) (ec53842_1252_1_17216 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17281 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_3820 (ec53842_1252_1_15720 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_3820 (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_15720 ι ec_h0 k d s) (ec53842_1252_1_17216 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11282 ec53842_1252_1_11213) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11282 ec53842_1252_1_11213 Bool.false Bool.false (ec53842_1252_1_17242 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17326 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_14217 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_3705) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_3705 (ec53842_1252_1_14217 ι ec_h0 d) (ec53842_1252_1_15534 ι ec_h0 k d s) (ec53842_1252_1_17281 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17327 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_14217 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_3705) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_3705 (ec53842_1252_1_14217 ι ec_h0 d) (ec53842_1252_1_15534 ι ec_h0 k d s) (ec53842_1252_1_17281 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17328 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_3705 (ec53842_1252_1_15534 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_3705 (ec53842_1252_1_14217 ι ec_h0 d) (ec53842_1252_1_15534 ι ec_h0 k d s) (ec53842_1252_1_17281 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17341 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_11906 d) (ec53842_1252_1_12222 C d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8829 ec53842_1252_1_8625) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_11906 d) (ec53842_1252_1_12222 C d) ec53842_1252_1_8829 ec53842_1252_1_8625 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5668 (ec53842_1252_1_11906 d) (ec53842_1252_1_16059 ι ec_h0 C c k d s) (ec53842_1252_1_16734 ι ec_h0 C c k d s)) (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5201 (ec53842_1252_1_12222 C d) (ec53842_1252_1_15986 ι ec_h0 C c k d s) (ec53842_1252_1_16804 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_17352 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021) ec53842_1252_1_10038 → @LE.le Real Real.instLE (ec53842_1252_1_14217 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8057 ec53842_1252_1_10038) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_14217 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021) ec53842_1252_1_8057 ec53842_1252_1_10038 (ec53842_1252_1_17326 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17361 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) ec53842_1252_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_3523) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_3523 ec53842_1252_1_329 (ec53842_1252_1_15502 ι ec_h0 k d s) (ec53842_1252_1_17328 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17362 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_329) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_3523) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_3523 ec53842_1252_1_329 (ec53842_1252_1_15502 ι ec_h0 k d s) (ec53842_1252_1_17328 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17363 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_3523 (ec53842_1252_1_15502 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_3523 ec53842_1252_1_329 (ec53842_1252_1_15502 ι ec_h0 k d s) (ec53842_1252_1_17328 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17381 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_1252_1_329) (Nat.mul (nat_lit 2) ec53842_1252_1_8021) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16107 ι ec_h0 C c k d s ec53842_1252_1_329 ec53842_1252_1_8021 (nat_lit 2) (ec53842_1252_1_17361 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17382 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_1252_1_329)) (Nat.mul (nat_lit 256) ec53842_1252_1_8007) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16104 ι ec_h0 C c k d s ec53842_1252_1_329 ec53842_1252_1_8007 (nat_lit 256) (ec53842_1252_1_17362 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17388 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13377 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_3299) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_3299 (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_15424 ι ec_h0 k d s) (ec53842_1252_1_17363 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17389 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_3299 (ec53842_1252_1_15424 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_3299 (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_15424 ι ec_h0 k d s) (ec53842_1252_1_17363 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17390 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13377 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_3299) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_3299 (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_15424 ι ec_h0 k d s) (ec53842_1252_1_17363 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17399 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_2997 ec53842_1252_1_6946 → @LE.le Real Real.instLE ec53842_1252_1_585 ec53842_1252_1_2997 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8081 ec53842_1252_1_6946) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s ec53842_1252_1_585 ec53842_1252_1_2997 ec53842_1252_1_8081 ec53842_1252_1_6946 (ec53842_1252_1_17382 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17412 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13418 ι ec_h0 d s) ec53842_1252_1_8697 → @Eq Real (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_13418 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7905 ec53842_1252_1_8697) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_13418 ι ec_h0 d s) ec53842_1252_1_7905 ec53842_1252_1_8697 (ec53842_1252_1_17390 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17414 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_14217 ι ec_h0 d) ec53842_1252_1_8084 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_14217 ι ec_h0 d)) (Nat.add ec53842_1252_1_7907 ec53842_1252_1_8084) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_14217 ι ec_h0 d) ec53842_1252_1_7907 ec53842_1252_1_8084 (ec53842_1252_1_17388 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17416 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_3071 (ec53842_1252_1_15150 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_3071 (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_15150 ι ec_h0 k d s) (ec53842_1252_1_17389 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17417 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_14678 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_3071) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_3071 (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_15150 ι ec_h0 k d s) (ec53842_1252_1_17389 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17418 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_14678 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_3071) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_3071 (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_15150 ι ec_h0 k d s) (ec53842_1252_1_17389 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17436 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_340) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_2751) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_2751 ec53842_1252_1_340 (ec53842_1252_1_15107 ι ec_h0 k d s) (ec53842_1252_1_17416 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17437 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_2751 (ec53842_1252_1_15107 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_2751 ec53842_1252_1_340 (ec53842_1252_1_15107 ι ec_h0 k d s) (ec53842_1252_1_17416 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17438 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) ec53842_1252_1_340 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_2751) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_2751 ec53842_1252_1_340 (ec53842_1252_1_15107 ι ec_h0 k d s) (ec53842_1252_1_17416 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17439 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_14709 ι ec_h0 d s) ec53842_1252_1_10019 → @Eq Real (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_14709 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7849 ec53842_1252_1_10019) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_14709 ι ec_h0 d s) ec53842_1252_1_7849 ec53842_1252_1_10019 (ec53842_1252_1_17418 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17458 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_579 ec53842_1252_1_8065 → @Eq Real ec53842_1252_1_340 ec53842_1252_1_579 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7726 ec53842_1252_1_8065) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s ec53842_1252_1_340 ec53842_1252_1_579 ec53842_1252_1_7726 ec53842_1252_1_8065 (ec53842_1252_1_17436 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_2588) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_2588 ec53842_1252_1_335 (ec53842_1252_1_15052 ι ec_h0 k d s) (ec53842_1252_1_17437 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17461 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_2588 (ec53842_1252_1_15052 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_2588 ec53842_1252_1_335 (ec53842_1252_1_15052 ι ec_h0 k d s) (ec53842_1252_1_17437 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17462 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) ec53842_1252_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_2588) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_2588 ec53842_1252_1_335 (ec53842_1252_1_15052 ι ec_h0 k d s) (ec53842_1252_1_17437 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17474 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec53842_1252_1_335) (Nat.mul (nat_lit 3) ec53842_1252_1_7674) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16107 ι ec_h0 C c k d s ec53842_1252_1_335 ec53842_1252_1_7674 (nat_lit 3) (ec53842_1252_1_17462 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17475 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_2752 ec53842_1252_1_6857 → @Eq Real ec53842_1252_1_335 ec53842_1252_1_2752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7645 ec53842_1252_1_6857) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s ec53842_1252_1_335 ec53842_1252_1_2752 ec53842_1252_1_7645 ec53842_1252_1_6857 (ec53842_1252_1_17460 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17479 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_330) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_2527) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_2527 ec53842_1252_1_330 (ec53842_1252_1_14968 ι ec_h0 k d s) (ec53842_1252_1_17461 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17480 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_2527 (ec53842_1252_1_14968 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_2527 ec53842_1252_1_330 (ec53842_1252_1_14968 ι ec_h0 k d s) (ec53842_1252_1_17461 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17482 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12222 C d) (ec53842_1252_1_12396 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8631 ec53842_1252_1_8595) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_12222 C d) (ec53842_1252_1_12396 C c d) ec53842_1252_1_8631 ec53842_1252_1_8595 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5201 (ec53842_1252_1_12222 C d) (ec53842_1252_1_15986 ι ec_h0 C c k d s) (ec53842_1252_1_16804 ι ec_h0 C c k d s)) (ec53842_1252_1_16832 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17493 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_340 ec53842_1252_1_7728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_609 ec53842_1252_1_340) (Nat.add ec53842_1252_1_7742 ec53842_1252_1_7728) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s ec53842_1252_1_609 ec53842_1252_1_340 ec53842_1252_1_7742 ec53842_1252_1_7728 (ec53842_1252_1_17474 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17497 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_1584 ec53842_1252_1_9871 → @Eq Real ec53842_1252_1_330 ec53842_1252_1_1584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7545 ec53842_1252_1_9871) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s ec53842_1252_1_330 ec53842_1252_1_1584 ec53842_1252_1_7545 ec53842_1252_1_9871 (ec53842_1252_1_17479 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17501 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_12130 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_2188) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_2188 (ec53842_1252_1_12130 k) (ec53842_1252_1_14834 ι ec_h0 k d s) (ec53842_1252_1_17480 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17502 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12130 k)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_2188) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_2188 (ec53842_1252_1_12130 k) (ec53842_1252_1_14834 ι ec_h0 k d s) (ec53842_1252_1_17480 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17503 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_2188 (ec53842_1252_1_14834 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_2188 (ec53842_1252_1_12130 k) (ec53842_1252_1_14834 ι ec_h0 k d s) (ec53842_1252_1_17480 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_1252_1_12130 k))) (Nat.mul (nat_lit 65536) ec53842_1252_1_7454) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16104 ι ec_h0 C c k d s (ec53842_1252_1_12130 k) ec53842_1252_1_7454 (nat_lit 65536) (ec53842_1252_1_17502 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17520 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_12982 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_1856) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_1856 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_14565 ι ec_h0 k d s) (ec53842_1252_1_17503 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17521 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_1856 (ec53842_1252_1_14565 ι ec_h0 k d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_1856 (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_14565 ι ec_h0 k d s) (ec53842_1252_1_17503 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17532 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12394 ι ec_h0 d) (ec53842_1252_1_11975 d (ec53842_1252_1_11740 ι ec_h0)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8756 ec53842_1252_1_10527) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_12394 ι ec_h0 d) (ec53842_1252_1_11975 d (ec53842_1252_1_11740 ι ec_h0)) ec53842_1252_1_8756 ec53842_1252_1_10527 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5521 (ec53842_1252_1_12394 ι ec_h0 d) (ec53842_1252_1_16029 ι ec_h0 C c k d s) (ec53842_1252_1_16767 ι ec_h0 C c k d s)) (ec53842_1252_1_17088 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17534 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12146 k) ec53842_1252_1_9404 → @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7555 ec53842_1252_1_9404) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16109 ι ec_h0 C c k d s (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) ec53842_1252_1_7555 ec53842_1252_1_9404 (ec53842_1252_1_17517 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17539 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_8241 → @LE.le Real Real.instLE (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13602 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7376 ec53842_1252_1_8241) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13602 ι ec_h0 C c d) ec53842_1252_1_7376 ec53842_1252_1_8241 (ec53842_1252_1_17520 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_11842 k) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_1435) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_1435 (ec53842_1252_1_11842 k) (ec53842_1252_1_14401 ι ec_h0 d s) (ec53842_1252_1_17521 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17542 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_1435 (ec53842_1252_1_14401 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_1435 (ec53842_1252_1_11842 k) (ec53842_1252_1_14401 ι ec_h0 d s) (ec53842_1252_1_17521 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17544 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12396 C c d) (ec53842_1252_1_12883 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8598 ec53842_1252_1_8524) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16876 ι ec_h0 C c k d s (ec53842_1252_1_16900 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17554 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_965 ec53842_1252_1_6787 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7306 ec53842_1252_1_6787) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s (ec53842_1252_1_11842 k) ec53842_1252_1_965 ec53842_1252_1_7306 ec53842_1252_1_6787 (ec53842_1252_1_17540 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17558 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_11735 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_1237) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_1237 (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_14234 ι ec_h0 d s) (ec53842_1252_1_17542 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17559 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_1237 (ec53842_1252_1_14234 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_1237 (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_14234 ι ec_h0 d s) (ec53842_1252_1_17542 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17560 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_11735 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_1237) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_1237 (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_14234 ι ec_h0 d s) (ec53842_1252_1_17542 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17571 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_11842 k) ec53842_1252_1_7306 → @LT.lt Real Real.instLT (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_11842 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7136 ec53842_1252_1_7306) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16109 ι ec_h0 C c k d s (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_11842 k) ec53842_1252_1_7136 ec53842_1252_1_7306 (ec53842_1252_1_17560 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17574 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13448 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_714) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_714 (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13380 ι ec_h0 d) (ec53842_1252_1_17559 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17575 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_1252_1_13448 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_714) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_714 (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13380 ι ec_h0 d) (ec53842_1252_1_17559 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17576 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_714 (ec53842_1252_1_13380 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_714 (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13380 ι ec_h0 d) (ec53842_1252_1_17559 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17581 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_418 ec53842_1252_1_4468 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_418 (ec53842_1252_1_13143 ι ec_h0 d) ec53842_1252_1_4468 (ec53842_1252_1_17576 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17582 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (ec53842_1252_1_13143 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_418) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_418 (ec53842_1252_1_13143 ι ec_h0 d) ec53842_1252_1_4468 (ec53842_1252_1_17576 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17584 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_13562 ι ec_h0 d s) ec53842_1252_1_10143 → @Eq Real (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13562 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7036 ec53842_1252_1_10143) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13562 ι ec_h0 d s) ec53842_1252_1_7036 ec53842_1252_1_10143 (ec53842_1252_1_17575 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17592 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) ec53842_1252_1_277 ec53842_1252_1_1597 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16100 ι ec_h0 C c k d s ec53842_1252_1_277 ec53842_1252_1_2752 ec53842_1252_1_1597 (ec53842_1252_1_17581 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17593 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) ec53842_1252_1_2752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 ec53842_1252_1_277) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_277 ec53842_1252_1_2752 ec53842_1252_1_1597 (ec53842_1252_1_17581 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17594 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_2752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 ec53842_1252_1_277) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_277 ec53842_1252_1_2752 ec53842_1252_1_1597 (ec53842_1252_1_17581 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17595 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12210 s) ec53842_1252_1_8972 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13143 ι ec_h0 d) (ec53842_1252_1_12210 s)) (Nat.add ec53842_1252_1_6949 ec53842_1252_1_8972) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s (ec53842_1252_1_13143 ι ec_h0 d) (ec53842_1252_1_12210 s) ec53842_1252_1_6949 ec53842_1252_1_8972 (ec53842_1252_1_17582 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17609 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6614 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16098 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116307449626109512305959039778160291577876)) (ec53842_1252_1_17592 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17610 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_1252_1_2752) (Nat.mul (nat_lit 1) ec53842_1252_1_6857) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16112 ι ec_h0 C c k d s (nat_lit 1) (ec53842_1252_1_17593 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17611 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec53842_1252_1_2752) (Nat.mul (nat_lit 595) ec53842_1252_1_6857) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16112 ι ec_h0 C c k d s (nat_lit 595) (ec53842_1252_1_17593 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17612 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_1252_1_576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6614 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16102 ι ec_h0 C c k d s (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116307449626109512305959039778160291577876)) (ec53842_1252_1_17592 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17613 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_576 ec53842_1252_1_6701 → @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6815 ec53842_1252_1_6701) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s ec53842_1252_1_2752 ec53842_1252_1_576 ec53842_1252_1_6815 ec53842_1252_1_6701 (ec53842_1252_1_17594 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17626 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_6701) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16107 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_6701 (nat_lit 1048576) (ec53842_1252_1_17609 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17627 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_1252_1_576)) (Nat.mul (nat_lit 18446744073709551616) ec53842_1252_1_6709) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16104 ι ec_h0 C c k d s ec53842_1252_1_576 ec53842_1252_1_6709 (nat_lit 18446744073709551616) (ec53842_1252_1_17612 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17672 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_6701) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16109 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_6701 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_16101 ι ec_h0 C c k d s)) (ec53842_1252_1_17609 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17673 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add (nat_lit 0) ec53842_1252_1_6701) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17672 ι ec_h0 C c k d s OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec53842_1252_1_17674 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (ec53842_1252_1_12130 k) ec53842_1252_1_7471 → @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6812 ec53842_1252_1_7471) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16109 ι ec_h0 C c k d s ec53842_1252_1_945 (ec53842_1252_1_12130 k) ec53842_1252_1_6812 ec53842_1252_1_7471 (ec53842_1252_1_17627 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17675 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12093 s) (ec53842_1252_1_11835 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8489 ec53842_1252_1_8442) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17037 ι ec_h0 C c k d s (ec53842_1252_1_17056 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17690 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8489 ec53842_1252_1_8442) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17675 ι ec_h0 C c k d s (ec53842_1252_1_12058 s)

private theorem ec53842_1252_1_17903 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 29076862406527378049693294018331747819519)) ec53842_1252_1_6822) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_6822 Bool.true (nat_lit 29076862406527378049693294018331747819519) (ec53842_1252_1_17673 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17906 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10290) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10290 Bool.false (nat_lit 5242879) (ec53842_1252_1_17690 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17940 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12883 ι ec_h0 C c d) (ec53842_1252_1_13602 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8550 ec53842_1252_1_8241) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16952 ι ec_h0 C c k d s (ec53842_1252_1_17161 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_17952 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_10273 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10325 ec53842_1252_1_10273) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10325 ec53842_1252_1_10273 Bool.false Bool.false (ec53842_1252_1_17906 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_12249 s) (ec53842_1252_1_12093 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8421 ec53842_1252_1_8352) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17082 ι ec_h0 C c k d s (ec53842_1252_1_17103 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18008 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8421 ec53842_1252_1_8352) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18007 ι ec_h0 C c k d s (ec53842_1252_1_13115 s)

private theorem ec53842_1252_1_18026 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_13418 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7905 ec53842_1252_1_8697) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17412 ι ec_h0 C c k d s (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5342 (ec53842_1252_1_13418 ι ec_h0 d s) (ec53842_1252_1_15992 ι ec_h0 C c k d s) (ec53842_1252_1_16789 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_18031 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7905 ec53842_1252_1_8697) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18026 ι ec_h0 C c k d s (ec53842_1252_1_14513 ι ec_h0 d s)

private theorem ec53842_1252_1_18049 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10260) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10260 Bool.false (nat_lit 5242879) (ec53842_1252_1_18008 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18068 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10244) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10244 Bool.false (nat_lit 5242879) (ec53842_1252_1_18031 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18089 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_10239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10285 ec53842_1252_1_10239) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10285 ec53842_1252_1_10239 Bool.false Bool.false (ec53842_1252_1_18049 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18105 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13143 ι ec_h0 d) (ec53842_1252_1_12210 s)) (Nat.add ec53842_1252_1_6949 ec53842_1252_1_8972) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17595 ι ec_h0 C c k d s (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_6060 (ec53842_1252_1_12210 s) (ec53842_1252_1_16071 ι ec_h0 C c k d s) (ec53842_1252_1_16587 ι ec_h0 C c k d s))

private theorem ec53842_1252_1_18159 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_11740 ι ec_h0)) (ec53842_1252_1_11735 ι ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8934 ec53842_1252_1_7203) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16111 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec53842_1252_1_11740 ι ec_h0)) (ec53842_1252_1_11735 ι ec_h0) ec53842_1252_1_8934 ec53842_1252_1_7203 (ec53842_1252_1_16104 ι ec_h0 C c k d s (ec53842_1252_1_11740 ι ec_h0) ec53842_1252_1_8888 (nat_lit 1048576) (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5856 (ec53842_1252_1_11740 ι ec_h0) (ec53842_1252_1_16065 ι ec_h0 C c k d s) (ec53842_1252_1_16687 ι ec_h0 C c k d s))) (ec53842_1252_1_17558 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18160 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8934 ec53842_1252_1_7203) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18159 ι ec_h0 C c k d s (ec53842_1252_1_4808 ι ec_h0 (ec53842_1252_1_11740 ι ec_h0) (ec53842_1252_1_4697 ι ec_h0 (ec53842_1252_1_3068 ι ec_h0) ec53842_1252_1_607 (ec53842_1252_1_8736 ι ec_h0))).1

private theorem ec53842_1252_1_18187 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 4)) ec53842_1252_1_10158) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10158 Bool.false (nat_lit 4) (ec53842_1252_1_18160 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18212 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13674 ι ec_h0 C c d) (ec53842_1252_1_13672 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8371 ec53842_1252_1_8185) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17241 ι ec_h0 C c k d s (ec53842_1252_1_17214 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18216 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8371 ec53842_1252_1_8185) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18212 ι ec_h0 C c k d s (ec53842_1252_1_13838 ι ec_h0 C c d)

private theorem ec53842_1252_1_18237 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_1252_1_10214) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10214 Bool.false (nat_lit 1048575) (ec53842_1252_1_18216 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18254 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13689 ι ec_h0 C c d) (ec53842_1252_1_13674 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8229 ec53842_1252_1_8132) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17267 ι ec_h0 C c k d s (ec53842_1252_1_17280 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18258 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8229 ec53842_1252_1_8132) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18254 ι ec_h0 C c k d s (ec53842_1252_1_14814 ι ec_h0 C c d)

private theorem ec53842_1252_1_18273 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13418 ι ec_h0 d s) (ec53842_1252_1_13448 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8710 ec53842_1252_1_7099) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16103 ι ec_h0 C c k d s (ec53842_1252_1_13418 ι ec_h0 d s) (ec53842_1252_1_13448 ι ec_h0 d s) ec53842_1252_1_8710 ec53842_1252_1_7099 (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5342 (ec53842_1252_1_13418 ι ec_h0 d s) (ec53842_1252_1_15992 ι ec_h0 C c k d s) (ec53842_1252_1_16789 ι ec_h0 C c k d s)) (ec53842_1252_1_17574 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18276 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1048575)) ec53842_1252_1_10140) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10140 Bool.false (nat_lit 1048575) (ec53842_1252_1_18258 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18285 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021) (Nat.add ec53842_1252_1_8771 ec53842_1252_1_6903) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16110 ι ec_h0 C c k d s (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021 ec53842_1252_1_8771 ec53842_1252_1_6903 (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_5521 (ec53842_1252_1_12394 ι ec_h0 d) (ec53842_1252_1_16029 ι ec_h0 C c k d s) (ec53842_1252_1_16767 ι ec_h0 C c k d s)) (ec53842_1252_1_17610 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18291 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12249 s) (ec53842_1252_1_14678 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8379 ec53842_1252_1_7863) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17141 ι ec_h0 C c k d s (ec53842_1252_1_17417 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18309 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8710 ec53842_1252_1_7099) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18273 ι ec_h0 C c k d s (ec53842_1252_1_16344 ι ec_h0 d s)

private theorem ec53842_1252_1_18321 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10041) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10041 Bool.false (nat_lit 5242879) (ec53842_1252_1_18309 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18346 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13377 ι ec_h0 d s) (ec53842_1252_1_14217 ι ec_h0 d)) (Nat.add ec53842_1252_1_7907 ec53842_1252_1_8084) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17414 ι ec_h0 C c k d s (ec53842_1252_1_17327 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18383 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_12982 ι ec_h0 d) (ec53842_1252_1_13602 ι ec_h0 C c d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7376 ec53842_1252_1_8241) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17539 ι ec_h0 C c k d s (ec53842_1252_1_17161 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18395 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_340 ec53842_1252_1_579 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7726 ec53842_1252_1_8065) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17458 ι ec_h0 C c k d s (ec53842_1252_1_17381 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18396 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7726 ec53842_1252_1_8065) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18395 ι ec_h0 C c k d s ec53842_1252_1_952

private theorem ec53842_1252_1_18402 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_9971) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9971 Bool.false (nat_lit 5242879) (ec53842_1252_1_18396 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18407 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11088 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10004 ec53842_1252_1_11088) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10004 ec53842_1252_1_11088 Bool.false Bool.false (ec53842_1252_1_18402 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18409 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7376 ec53842_1252_1_8241) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18383 ι ec_h0 C c k d s (ec53842_1252_1_16512 ι ec_h0 C c d)

private theorem ec53842_1252_1_18412 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_9955) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9955 Bool.false (nat_lit 5242879) (ec53842_1252_1_18409 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18418 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_1252_1_609 ec53842_1252_1_340) (Nat.add ec53842_1252_1_7742 ec53842_1252_1_7728) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17493 ι ec_h0 C c k d s (ec53842_1252_1_17438 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18438 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10654 ec53842_1252_1_10083) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10654 ec53842_1252_1_10083 Bool.false Bool.false (ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10630 Bool.false (nat_lit 2405181685759) (ec53842_1252_1_16108 ι ec_h0 C c k d s (ec53842_1252_1_12163 s) (ec53842_1252_1_12088 s) ec53842_1252_1_8974 ec53842_1252_1_9084 (ec53842_1252_1_16104 ι ec_h0 C c k d s (ec53842_1252_1_11852 s) ec53842_1252_1_8909 (nat_lit 10000) (ec53842_1252_1_16102 ι ec_h0 C c k d s ec53842_1252_1_5920 (ec53842_1252_1_11852 s) (ec53842_1252_1_16068 ι ec_h0 C c k d s) (ec53842_1252_1_16643 ι ec_h0 C c k d s))) (ec53842_1252_1_16098 ι ec_h0 C c k d s ec53842_1252_1_6516 (ec53842_1252_1_12088 s) (ec53842_1252_1_16088 ι ec_h0 C c k d s) (ec53842_1252_1_16099 ι ec_h0 C c k d s)) (ec53842_1252_1_12572 s))) (ec53842_1252_1_18321 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18441 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE ec53842_1252_1_585 ec53842_1252_1_2997 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8081 ec53842_1252_1_6946) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17399 ι ec_h0 C c k d s (ec53842_1252_1_17611 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18442 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8081 ec53842_1252_1_6946) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18441 ι ec_h0 C c k d s ec53842_1252_1_1830

private theorem ec53842_1252_1_18450 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 40959)) ec53842_1252_1_9745) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9745 Bool.false (nat_lit 40959) (ec53842_1252_1_18442 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18453 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_10205 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9803 ec53842_1252_1_10205) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_9803 ec53842_1252_1_10205 Bool.false Bool.false (ec53842_1252_1_18450 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18457 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_335 ec53842_1252_1_2752 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7645 ec53842_1252_1_6857) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17475 ι ec_h0 C c k d s (ec53842_1252_1_17593 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18458 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7645 ec53842_1252_1_6857) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18457 ι ec_h0 C c k d s (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec53842_1252_1_18462 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 15728639)) ec53842_1252_1_9517) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9517 Bool.false (nat_lit 15728639) (ec53842_1252_1_18458 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18467 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_11735 ι ec_h0) (ec53842_1252_1_11842 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7136 ec53842_1252_1_7306) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17571 ι ec_h0 C c k d s (ec53842_1252_1_17540 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18468 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7136 ec53842_1252_1_7306) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18467 ι ec_h0 C c k d s (ec53842_1252_1_13958 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_18470 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 4)) ec53842_1252_1_9487) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9487 Bool.true (nat_lit 4) (ec53842_1252_1_18468 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18475 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_6983 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9546 ec53842_1252_1_6983) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_9546 ec53842_1252_1_6983 Bool.true Bool.true (ec53842_1252_1_18470 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18478 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT ec53842_1252_1_945 (ec53842_1252_1_12130 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6812 ec53842_1252_1_7471) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17674 ι ec_h0 C c k d s (ec53842_1252_1_17501 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18483 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_16101 ι ec_h0 C c k d s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_11842 k) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7306 ec53842_1252_1_6787) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17554 ι ec_h0 C c k d s (ec53842_1252_1_17626 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18492 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6812 ec53842_1252_1_7471) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18478 ι ec_h0 C c k d s (ec53842_1252_1_16505 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_18497 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 1576259869510953795583)) ec53842_1252_1_9457) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9457 Bool.true (nat_lit 1576259869510953795583) (ec53842_1252_1_18492 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18499 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_2752 ec53842_1252_1_576 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6815 ec53842_1252_1_6701) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17613 ι ec_h0 C c k d s (ec53842_1252_1_17609 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18500 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_6815 ec53842_1252_1_6701) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18499 ι ec_h0 C c k d s ec53842_1252_1_3977

private theorem ec53842_1252_1_18504 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_9985 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9508 ec53842_1252_1_9985) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_9508 ec53842_1252_1_9985 Bool.true Bool.false (ec53842_1252_1_18497 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18505 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 45342719)) ec53842_1252_1_9228) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_9228 Bool.false (nat_lit 45342719) (ec53842_1252_1_18500 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18506 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_10177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9309 ec53842_1252_1_10177) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_9309 ec53842_1252_1_10177 Bool.false Bool.false (ec53842_1252_1_18505 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18507 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LE.le Real Real.instLE (ec53842_1252_1_14217 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12394 ι ec_h0 d) ec53842_1252_1_3021) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_8057 ec53842_1252_1_10038) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17352 ι ec_h0 C c k d s (ec53842_1252_1_18285 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18511 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_13448 ι ec_h0 d s) (ec53842_1252_1_13562 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7036 ec53842_1252_1_10143) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17584 ι ec_h0 C c k d s (ec53842_1252_1_18105 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18531 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7036 ec53842_1252_1_10143) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18511 ι ec_h0 C c k d s (ec53842_1252_1_16315 ι ec_h0 d s)

private theorem ec53842_1252_1_18536 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10737) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10737 Bool.false (nat_lit 5242879) (ec53842_1252_1_18531 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10325 ec53842_1252_1_10273) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17952 ι ec_h0 C c k d s (ec53842_1252_1_18068 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18543 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real (ec53842_1252_1_14678 ι ec_h0 d s) (ec53842_1252_1_14709 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7849 ec53842_1252_1_10019) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17439 ι ec_h0 C c k d s (ec53842_1252_1_18346 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11282 ec53842_1252_1_11213) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17290 ι ec_h0 C c k d s (ec53842_1252_1_18438 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18586 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11526 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11519 ec53842_1252_1_11526) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11519 ec53842_1252_1_11526 Bool.false Bool.false (ec53842_1252_1_18570 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18593 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10285 ec53842_1252_1_10239) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18089 ι ec_h0 C c k d s (ec53842_1252_1_18237 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18602 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11176 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11164 ec53842_1252_1_11176) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11164 ec53842_1252_1_11176 Bool.false Bool.false (ec53842_1252_1_18593 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18611 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @Eq Real ec53842_1252_1_330 ec53842_1252_1_1584 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7545 ec53842_1252_1_9871) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17497 ι ec_h0 C c k d s (ec53842_1252_1_18418 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18612 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7545 ec53842_1252_1_9871) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18611 ι ec_h0 C c k d s ec53842_1252_1_1805

private theorem ec53842_1252_1_18618 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 5242879)) ec53842_1252_1_10655) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10655 Bool.false (nat_lit 5242879) (ec53842_1252_1_18612 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18620 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_9578 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10681 ec53842_1252_1_9578) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10681 ec53842_1252_1_9578 Bool.false Bool.false (ec53842_1252_1_18618 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18649 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), @LT.lt Real Real.instLT (ec53842_1252_1_12360 k) (ec53842_1252_1_12146 k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7555 ec53842_1252_1_9404) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_17534 ι ec_h0 C c k d s (ec53842_1252_1_18483 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18650 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_7555 ec53842_1252_1_9404) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18649 ι ec_h0 C c k d s (ec53842_1252_1_14591 ι ec_h0 C c S k genericMarker)

private theorem ec53842_1252_1_18653 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ (nat_lit 24051816856551418)) ec53842_1252_1_10469) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s ec53842_1252_1_10469 Bool.true (nat_lit 24051816856551418) (ec53842_1252_1_18650 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18655 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_10753 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10495 ec53842_1252_1_10753) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10495 ec53842_1252_1_10753 Bool.true Bool.false (ec53842_1252_1_18653 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18674 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9546 ec53842_1252_1_6983) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18475 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_17903 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18677 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10455 ec53842_1252_1_11000) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10455 ec53842_1252_1_11000 Bool.true Bool.false (ec53842_1252_1_18674 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18681 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9803 ec53842_1252_1_10205) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18453 ι ec_h0 C c k d s (ec53842_1252_1_18187 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18700 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9309 ec53842_1252_1_10177) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18506 ι ec_h0 C c k d s (ec53842_1252_1_18276 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18719 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_9508 ec53842_1252_1_9985) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18504 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18412 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18720 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10995 ec53842_1252_1_11305) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_10995 ec53842_1252_1_11305 Bool.true Bool.true (ec53842_1252_1_18719 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18746 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10681 ec53842_1252_1_9578) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18620 ι ec_h0 C c k d s (ec53842_1252_1_18462 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18748 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11337 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11168 ec53842_1252_1_11337) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11168 ec53842_1252_1_11337 Bool.false Bool.false (ec53842_1252_1_18746 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18767 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10004 ec53842_1252_1_11088) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18407 ι ec_h0 C c k d s (ec53842_1252_1_18681 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18769 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11164 ec53842_1252_1_11176) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18602 ι ec_h0 C c k d s (ec53842_1252_1_18540 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18774 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10495 ec53842_1252_1_10753) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18655 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18536 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18775 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11277 ec53842_1252_1_11227) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11277 ec53842_1252_1_11227 Bool.true Bool.false (ec53842_1252_1_18774 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18778 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_10455 ec53842_1252_1_11000) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18677 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18700 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18779 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11352 ec53842_1252_1_11490) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11352 ec53842_1252_1_11490 Bool.true Bool.false (ec53842_1252_1_18778 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18788 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11168 ec53842_1252_1_11337) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18748 ι ec_h0 C c k d s (ec53842_1252_1_18767 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18789 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11352 ec53842_1252_1_11490) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18779 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18769 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18790 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11603 ec53842_1252_1_11644) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11603 ec53842_1252_1_11644 Bool.true Bool.false (ec53842_1252_1_18789 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_18791 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11519 ec53842_1252_1_11526) (Bool.or Bool.false Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_18586 ι ec_h0 C c k d s (ec53842_1252_1_18788 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18792 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11603 ec53842_1252_1_11644) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_18790 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18791 ι ec_h0 C c k d s)

private theorem ec53842_1252_1_18793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) ec53842_1252_1_11692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11687 ec53842_1252_1_11692) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s ec53842_1252_1_11687 ec53842_1252_1_11692 Bool.true Bool.true (ec53842_1252_1_18792 ι ec_h0 C c S k genericMarker d s)

private theorem ec53842_1252_1_19306 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11277 ec53842_1252_1_11227) (Bool.or Bool.true Bool.false) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ ec53842_1252_1_18775 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19190_s841 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_19513 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11742 ι ec_h0

private theorem ec53842_1252_1_19517 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11748 ι ec_h0

private theorem ec53842_1252_1_19518 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_440 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11753 ι ec_h0

private theorem ec53842_1252_1_19519 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_1252_1_440 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_120 ec53842_1252_1_1360 :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11796 ι ec_h0

private theorem ec53842_1252_1_19526 :
    ∀ (ι : Type) (ec_h0 : Fintype ι), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_3631 ι ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) ↦ ec53842_1252_1_11767 ι ec_h0

private theorem ec53842_1252_1_19531 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (b : Real), (@LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) b → False) → @LT.lt Real Real.instLT b (ec53842_1252_1_14189 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14205 ι ec_h0 d

private theorem ec53842_1252_1_19532 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_1792 (ec53842_1252_1_15303 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16060 ι ec_h0 d

private theorem ec53842_1252_1_19535 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_1913 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15351 ι ec_h0 d

private theorem ec53842_1252_1_19537 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15364 ι ec_h0 d

private theorem ec53842_1252_1_19540 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_12669 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13502 ι ec_h0 d

private theorem ec53842_1252_1_19542 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (ec53842_1252_1_12705 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 ec53842_1252_1_695) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16308 ι ec_h0 d

private theorem ec53842_1252_1_19552 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) (ec53842_1252_1_14189 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16452 ι ec_h0 d

private theorem ec53842_1252_1_19553 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_695 (ec53842_1252_1_14901 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16311 ι ec_h0 d

private theorem ec53842_1252_1_19554 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.mul (Nat.succ n) k) s :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15368 ι ec_h0 d

private theorem ec53842_1252_1_19558 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15370 ι ec_h0 d

private theorem ec53842_1252_1_19559 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_239 d) → @LE.le Real Real.instLE (ec53842_1252_1_239 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_11731 ι ec_h0) → @LE.le Real Real.instLE (ec53842_1252_1_11731 ι ec_h0) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_239 d) (ec53842_1252_1_11731 ι ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_239 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_11731 ι ec_h0)))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_12610 ι ec_h0 d

private theorem ec53842_1252_1_19562 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_1252_1_12669 ι ec_h0 d) (ec53842_1252_1_13524 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_13524 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13921 ι ec_h0 d

private theorem ec53842_1252_1_19564 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec53842_1252_1_482) (@Nat.cast Real Real.instNatCast (ec53842_1252_1_12669 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_13836 ι ec_h0 d

private theorem ec53842_1252_1_19565 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_436 (ec53842_1252_1_14816 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_16368 ι ec_h0 d

private theorem ec53842_1252_1_19568 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (ec53842_1252_1_12705 ι ec_h0 d) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_12705 ι ec_h0 d) y) (Nat.add k l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15411 ι ec_h0 d

private theorem ec53842_1252_1_19569 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15352 ι ec_h0 d

private theorem ec53842_1252_1_19570 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_13976 ι ec_h0 d) (ec53842_1252_1_12205 ι ec_h0 d)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_14190 ι ec_h0 d

private theorem ec53842_1252_1_19573 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_15347 ι ec_h0 d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) Bool.false :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15371 ι ec_h0 d

private theorem ec53842_1252_1_19578 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_1913 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15348 ι ec_h0 d

private theorem ec53842_1252_1_19579 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_15347 ι ec_h0 d) (Nat.add k l) (Bool.or s t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d : Nat) ↦ ec53842_1252_1_15360 ι ec_h0 d

private theorem ec53842_1252_1_19581 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_14189 ι ec_h0 d) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_13264 ι ec_h0 d s) → @LE.le Real Real.instLE (ec53842_1252_1_13264 ι ec_h0 d s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_1252_1_14189 ι ec_h0 d) → @LE.le Real Real.instLE (ec53842_1252_1_14189 ι ec_h0 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_14189 ι ec_h0 d)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_14189 ι ec_h0 d))))))))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) ↦ ec53842_1252_1_14702 ι ec_h0 d s

private theorem ec53842_1252_1_19582 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_13647 ι ec_h0 C c d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c d : Nat) ↦ ec53842_1252_1_13706 ι ec_h0 C c d

private theorem ec53842_1252_1_19583 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16105 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19584 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c k d s k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_16101 ι ec_h0 C c k d s) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c k d s : Nat) ↦ ec53842_1252_1_16106 ι ec_h0 C c k d s

private theorem ec53842_1252_1_19587 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @LT.lt Real Real.instLT (ec53842_1252_1_12025 s) (ec53842_1252_1_19580 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec53842_1252_1_19580 ι ec_h0 d s) (ec53842_1252_1_12025 s) h

private theorem ec53842_1252_1_19588 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_12025 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_19580 ι ec_h0 d s)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ ec53842_1252_1_12291 s (ec53842_1252_1_19580 ι ec_h0 d s) (ec53842_1252_1_19587 ι ec_h0 d s h) (ec53842_1252_1_13903 s)

private theorem ec53842_1252_1_19589 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_19580 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ ec53842_1252_1_12286 s (ec53842_1252_1_19580 ι ec_h0 d s) (ec53842_1252_1_12063 s) (ec53842_1252_1_19587 ι ec_h0 d s h)

private theorem ec53842_1252_1_19590 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_1252_1_13264 ι ec_h0 d s) (ec53842_1252_1_14189 ι ec_h0 d))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_13264 ι ec_h0 d s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_1252_1_14189 ι ec_h0 d))) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ (ec53842_1252_1_19581 ι ec_h0 d s).2.2.2.2.2.1 (ec53842_1252_1_19589 ι ec_h0 d s h)

private theorem ec53842_1252_1_19591 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (d s : Nat), Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_1252_1_14189 ι ec_h0 d) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (d s : Nat) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ ec53842_1252_1_19531 ι ec_h0 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec53842_1252_1_19544 ι ec_h0 d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_1252_1_19580 ι ec_h0 d s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec53842_1252_1_19581 ι ec_h0 d s).1 (ec53842_1252_1_13280 ι ec_h0 d s)) (ec53842_1252_1_19589 ι ec_h0 d s h))

private theorem ec53842_1252_1_19597 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) → False :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (h : Not (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 116307449626109512305959039778160291577876) ec53842_1252_1_6614 (ec53842_1252_1_16096 ι ec_h0 C c k d s) (Nat.add ec53842_1252_1_11687 ec53842_1252_1_11692) (ec53842_1252_1_18793 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_11645 ec53842_1252_1_11653 Bool.true Bool.true (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_11538 ec53842_1252_1_11522 Bool.true Bool.true (ec53842_1252_1_18715_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_10128 ec53842_1252_1_10770 Bool.true Bool.false (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10092 Bool.true (nat_lit 5242879) (ec53842_1252_1_18291 ι ec_h0 C c k d s (ec53842_1252_1_19588 ι ec_h0 d s h))) (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10761 Bool.false (nat_lit 5242879) (ec53842_1252_1_18543 ι ec_h0 C c k d s (ec53842_1252_1_19590 ι ec_h0 d s h))))) (ec53842_1252_1_19306 ι ec_h0 C c S k genericMarker d s hs)) (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_11497 ec53842_1252_1_11576 Bool.true Bool.false (ec53842_1252_1_18720 ι ec_h0 C c S k genericMarker d s (ec53842_1252_1_18718_s841 ι ec_h0 C c S k genericMarker d s hs (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10789 Bool.false (nat_lit 5242879) (ec53842_1252_1_18507 ι ec_h0 C c k d s (ec53842_1252_1_627 (ec53842_1252_1_19528 ι ec_h0 d) (ec53842_1252_1_19576 ι ec_h0 d) (ec53842_1252_1_19591 ι ec_h0 d s h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 72) ec53842_1252_1_1913 (ec53842_1252_1_15329 ι ec_h0 d) (Nat.add ec53842_1252_1_9174 ec53842_1252_1_9752) (ec53842_1252_1_19528 ι ec_h0 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_1252_1_19576 ι ec_h0 d)) ec53842_1252_1_2288 (Nat.mul (nat_lit 2) ec53842_1252_1_3304) (ec53842_1252_1_19552 ι ec_h0 d) (ec53842_1252_1_19558 ι ec_h0 d (ec53842_1252_1_19576 ι ec_h0 d) ec53842_1252_1_3304 (nat_lit 2) (ec53842_1252_1_19535 ι ec_h0 d ec53842_1252_1_1792 (ec53842_1252_1_19576 ι ec_h0 d) (ec53842_1252_1_19575 ι ec_h0 d) (ec53842_1252_1_19569 ι ec_h0 d))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_1252_1_19579 ι ec_h0 d ec53842_1252_1_9174 ec53842_1252_1_9752 Bool.true Bool.true (ec53842_1252_1_19579 ι ec_h0 d ec53842_1252_1_5041 ec53842_1252_1_7932 Bool.true Bool.false (ec53842_1252_1_19554 ι ec_h0 d ec53842_1252_1_4719 Bool.true (nat_lit 1) (ec53842_1252_1_19537 ι ec_h0 d ec53842_1252_1_923 (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2708 ec53842_1252_1_2780 (ec53842_1252_1_19535 ι ec_h0 d ec53842_1252_1_436 ec53842_1252_1_923 (ec53842_1252_1_19555 ι ec_h0 d) (ec53842_1252_1_19553 ι ec_h0 d)) (ec53842_1252_1_19542 ι ec_h0 d) (ec53842_1252_1_19564 ι ec_h0 d))) (ec53842_1252_1_19579 ι ec_h0 d ec53842_1252_1_3110 ec53842_1252_1_6645 Bool.false Bool.false (ec53842_1252_1_19554 ι ec_h0 d ec53842_1252_1_2814 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec53842_1252_1_19534 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_923 (nat_lit 0) ec53842_1252_1_2576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec53842_1252_1_19534 ι ec_h0 d)) (ec53842_1252_1_19578 ι ec_h0 d ec53842_1252_1_436 ec53842_1252_1_923 (ec53842_1252_1_19555 ι ec_h0 d) (ec53842_1252_1_19553 ι ec_h0 d)) ec53842_1252_1_2929)) (ec53842_1252_1_19554 ι ec_h0 d ec53842_1252_1_6497 Bool.false (nat_lit 1) (ec53842_1252_1_19573 ι ec_h0 d (ec53842_1252_1_19528 ι ec_h0 d) (ec53842_1252_1_19539 ι ec_h0 d) ec53842_1252_1_2240 ec53842_1252_1_5435 (ec53842_1252_1_19535 ι ec_h0 d (nat_lit 1) (ec53842_1252_1_19528 ι ec_h0 d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72)) (ec53842_1252_1_16420 ι ec_h0 d)) (ec53842_1252_1_15365 ι ec_h0 d (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19576 ι ec_h0 d) ec53842_1252_1_3024 ec53842_1252_1_3213 (ec53842_1252_1_19578 ι ec_h0 d ec53842_1252_1_1154 (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19543 ι ec_h0 d) (ec53842_1252_1_19532 ι ec_h0 d)) (ec53842_1252_1_19578 ι ec_h0 d ec53842_1252_1_1792 (ec53842_1252_1_19576 ι ec_h0 d) (ec53842_1252_1_19575 ι ec_h0 d) (ec53842_1252_1_19569 ι ec_h0 d))) (ec53842_1252_1_19570 ι ec_h0 d))))) (ec53842_1252_1_19579 ι ec_h0 d ec53842_1252_1_6532 ec53842_1252_1_8311 Bool.false Bool.true (ec53842_1252_1_19554 ι ec_h0 d ec53842_1252_1_6315 Bool.false (nat_lit 1) (ec53842_1252_1_19573 ι ec_h0 d (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19567 ι ec_h0 d) ec53842_1252_1_2934 ec53842_1252_1_4584 (ec53842_1252_1_19535 ι ec_h0 d ec53842_1252_1_1154 (ec53842_1252_1_19527 ι ec_h0 d) (ec53842_1252_1_19543 ι ec_h0 d) (ec53842_1252_1_19532 ι ec_h0 d)) (ec53842_1252_1_19568 ι ec_h0 d (ec53842_1252_1_19577 ι ec_h0 d) ec53842_1252_1_2780 ec53842_1252_1_2543 (ec53842_1252_1_19542 ι ec_h0 d) (ec53842_1252_1_19578 ι ec_h0 d ec53842_1252_1_79 (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19566 ι ec_h0 d) (ec53842_1252_1_19565 ι ec_h0 d))) (ec53842_1252_1_19562 ι ec_h0 d))) (ec53842_1252_1_19579 ι ec_h0 d ec53842_1252_1_6420 ec53842_1252_1_4561 Bool.false Bool.true (ec53842_1252_1_19554 ι ec_h0 d ec53842_1252_1_6244 Bool.false (nat_lit 1) (ec53842_1252_1_19573 ι ec_h0 d (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19538 ι ec_h0 d) ec53842_1252_1_2548 ec53842_1252_1_4896 (ec53842_1252_1_19535 ι ec_h0 d ec53842_1252_1_79 (ec53842_1252_1_19577 ι ec_h0 d) (ec53842_1252_1_19566 ι ec_h0 d) (ec53842_1252_1_19565 ι ec_h0 d)) (ec53842_1252_1_19568 ι ec_h0 d (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2780 ec53842_1252_1_2780 (ec53842_1252_1_19542 ι ec_h0 d) (ec53842_1252_1_19542 ι ec_h0 d)) (ec53842_1252_1_19540 ι ec_h0 d))) (ec53842_1252_1_19537 ι ec_h0 d (ec53842_1252_1_19541 ι ec_h0 d) (ec53842_1252_1_19528 ι ec_h0 d) ec53842_1252_1_3029 ec53842_1252_1_2288 (ec53842_1252_1_19558 ι ec_h0 d (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2845 (nat_lit 8) (ec53842_1252_1_19535 ι ec_h0 d ec53842_1252_1_695 (ec53842_1252_1_19556 ι ec_h0 d) (ec53842_1252_1_14901 ι ec_h0 d) (ec53842_1252_1_16207 ι ec_h0 d))) (ec53842_1252_1_19552 ι ec_h0 d) (ec53842_1252_1_19592_s841 ι ec_h0 C c S k genericMarker d s hs h))))))))))) (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_11354 ec53842_1252_1_11429 Bool.false Bool.false (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_11044 ec53842_1252_1_10299 Bool.false Bool.false (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_11040 Bool.false (nat_lit 5242879) (ec53842_1252_1_17532 ι ec_h0 C c k d s ((ec53842_1252_1_19559 ι ec_h0 d).2.2.2.2.1 (ec53842_1252_1_19593_s841 ι ec_h0 C c S k genericMarker d s hs h)))) (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10277 Bool.false (nat_lit 5242879) (ec53842_1252_1_17940 ι ec_h0 C c k d s (ec53842_1252_1_13919 ι ec_h0 C c d (ec53842_1252_1_15670 ι ec_h0 C c d (ec53842_1252_1_13772 ι ec_h0 C c d Bool.false Bool.true (ec53842_1252_1_13722 ι ec_h0 C c d (ec53842_1252_1_12183 C c d) (nat_lit 0) ec53842_1252_1_1732 (ec53842_1252_1_19582 ι ec_h0 C c d) (ec53842_1252_1_15281 ι ec_h0 C c d) (ec53842_1252_1_12234 C c d)) (ec53842_1252_1_13757 ι ec_h0 C c d Bool.true Bool.false (ec53842_1252_1_13747 ι ec_h0 C c d (ec53842_1252_1_19522 ι ec_h0) (nat_lit 0) ec53842_1252_1_2012 (ec53842_1252_1_19582 ι ec_h0 C c d) (ec53842_1252_1_14866 ι ec_h0 C c d) (ec53842_1252_1_19594_s841 ι ec_h0 C c S k genericMarker d s hs h)) (ec53842_1252_1_16077 ι ec_h0 C c d)))) (ec53842_1252_1_14410 ι ec_h0 C c d ec53842_1252_1_5561 (ec53842_1252_1_12613 ι ec_h0 C c d) (ec53842_1252_1_13535 ι ec_h0 C c d) ec53842_1252_1_1146 ec53842_1252_1_1565 (ec53842_1252_1_15912 ι ec_h0 C c d) (ec53842_1252_1_15718 ι ec_h0 C c d) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_1252_1_14466 ι ec_h0 C c d ec53842_1252_1_2157 Bool.false Bool.false (ec53842_1252_1_16291 ι ec_h0 C c d) (ec53842_1252_1_14454 ι ec_h0 C c d (ec53842_1252_1_12849 ι ec_h0 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_2012 (nat_lit 0) (ec53842_1252_1_14450 ι ec_h0 C c d (ec53842_1252_1_19556 ι ec_h0 d) ec53842_1252_1_2012 (ec53842_1252_1_15396 ι ec_h0 C c d)) (ec53842_1252_1_14427 ι ec_h0 C c d) (ec53842_1252_1_16297 ι ec_h0 d)))))))) (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_10390 ec53842_1252_1_11228 Bool.false Bool.false (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10361 Bool.false (nat_lit 5242879) (ec53842_1252_1_17544 ι ec_h0 C c k d s (ec53842_1252_1_13265 ι ec_h0 C c d (ec53842_1252_1_15241 C c d (ec53842_1252_1_13586 C c d (ec53842_1252_1_15416 C c d (ec53842_1252_1_19596_s841 ι ec_h0 C c S k genericMarker d s hs h)) (ec53842_1252_1_16097 C c d))) (ec53842_1252_1_15940 ι ec_h0 C c d (ec53842_1252_1_16113 ι ec_h0 C c d (ec53842_1252_1_15430 ι ec_h0 C c d (ec53842_1252_1_750 (ec53842_1252_1_2913 ι ec_h0) ec53842_1252_1_3494 (ec53842_1252_1_11792 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_1122 (nat_lit 0) (ec53842_1252_1_19518 ι ec_h0 ec53842_1252_1_120 (ec53842_1252_1_19522 ι ec_h0) ec53842_1252_1_1360 (ec53842_1252_1_19517 ι ec_h0)) (ec53842_1252_1_19526 ι ec_h0) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_19510 ι ec_h0) ec53842_1252_1_2461 ec53842_1252_1_1172 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec53842_1252_1_19510 ι ec_h0) ec53842_1252_1_576 (ec53842_1252_1_19522 ι ec_h0) ec53842_1252_1_756 ec53842_1252_1_1037 (ec53842_1252_1_19518 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_19519 ι ec_h0)) (ec53842_1252_1_19513 ι ec_h0 ec53842_1252_1_120 (ec53842_1252_1_19522 ι ec_h0) ec53842_1252_1_1360 (ec53842_1252_1_19517 ι ec_h0)) ((ec53842_1252_1_336 ι ec_h0).2 (ec53842_1252_1_19594_s841 ι ec_h0 C c S k genericMarker d s hs h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_19510 ι ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_1252_1_576 (nat_lit 0) ec53842_1252_1_741 (ec53842_1252_1_19526 ι ec_h0) (ec53842_1252_1_19513 ι ec_h0 (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec53842_1252_1_19519 ι ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))))))) (ec53842_1252_1_19583 ι ec_h0 C c k d s ec53842_1252_1_10425 ec53842_1252_1_10491 Bool.false Bool.false (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10398 Bool.false (nat_lit 5242879) (ec53842_1252_1_17482 ι ec_h0 C c k d s (ec53842_1252_1_12796 C c d (ec53842_1252_1_19596_s841 ι ec_h0 C c S k genericMarker d s hs h) (ec53842_1252_1_16217 C c d)))) (ec53842_1252_1_19584 ι ec_h0 C c k d s ec53842_1252_1_10466 Bool.false (nat_lit 5242879) (ec53842_1252_1_17341 ι ec_h0 C c k d s (ec53842_1252_1_12294 C d (ec53842_1252_1_19595_s841 ι ec_h0 C c S k genericMarker d s hs h) (ec53842_1252_1_16131 C d)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_1252_1_19598_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) ↦ @Classical.byContradiction (ec53842_1252_1_14670 ι ec_h0 d s (ec53842_1252_1_12025 s)) (ec53842_1252_1_19597 ι ec_h0 C c S k genericMarker d s hs)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19598_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_19598_s841_oai
