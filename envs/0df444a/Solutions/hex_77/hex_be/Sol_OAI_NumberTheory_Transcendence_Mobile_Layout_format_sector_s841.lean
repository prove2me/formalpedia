-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:49:57.163272+00:00
-- url     : https://prove2.me/submissions/669837ab-ebc1-4221-90aa-57ab2d9fb14c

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
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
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
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_e6.hex_a3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_format_aux_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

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
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem int (n : Nat) : Scale ((n : ℤ):ℝ) 1 false n 1 := by simp [Scale, sgn]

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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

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
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

section Integer
variable (m n : ℤ)

theorem int_toNat : (m.toNat : ℝ) = max (m : ℝ) 0 := by exact_mod_cast (show (m.toNat : ℤ) = max m 0 by omega)

theorem int_add : ((m + n : ℤ):ℝ) = m +ₗ n := Int.cast_add ..
theorem int_neg : ((-m : ℤ):ℝ) = -ₗ m := Int.cast_neg ..
theorem int_sub : ((m - n : ℤ):ℝ) = m +ₗ (-ₗ n) := by
  simp [RealTerm.add, RealTerm.neg, sub_eq_add_neg]
theorem int_ceil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x +ₗ 1 :=
  ⟨Int.le_ceil x, Int.ceil_lt_add_one x⟩
end Integer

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Mobile.family_label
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

private theorem ec99905_3645_1_20 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec99905_3645_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_3645_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_3645_1_9 e)).1

private theorem ec99905_3645_1_38 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_3645_1_46 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_3645_1_61 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec99905_3645_1_46 (nat_lit 1)

private theorem ec99905_3645_1_66 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_69 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s ec99905_3645_1_42 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_78 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_79 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_42) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_3645_1_42

private theorem ec99905_3645_1_119 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s ec99905_3645_1_80 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_123 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec99905_3645_1_107 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec99905_3645_1_107 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_3645_1_107

private theorem ec99905_3645_1_125 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_3645_1_104 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_3645_1_104 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_3645_1_104

private theorem ec99905_3645_1_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s ec99905_3645_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_131 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s ec99905_3645_1_88 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_142 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_143 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_148 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_154 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_156 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_157 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_3645_1_80) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_3645_1_80 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_3645_1_80

private theorem ec99905_3645_1_160 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_161 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) ec99905_3645_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7215545319428) ec99905_3645_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 7215545319428) ec99905_3645_1_71

private theorem ec99905_3645_1_163 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec99905_3645_1_88) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 16) ec99905_3645_1_88

private theorem ec99905_3645_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (ec99905_3645_1_62 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_3645_1_62 e) ec99905_3645_1_45 ((by decide +kernel))

private theorem ec99905_3645_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_62 e) → @LE.le Real Real.instLE (ec99905_3645_1_62 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_62 e) ec99905_3645_1_45) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_247 e).2

private theorem ec99905_3645_1_275 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_3645_1_111) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec99905_3645_1_55)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_3645_1_111 ec99905_3645_1_55 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.int (nat_lit 1))

private theorem ec99905_3645_1_276 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_3645_1_263)) ec99905_3645_1_263) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_3645_1_263

private theorem ec99905_3645_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_3645_1_102 (ec99905_3645_1_62 e)) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_3645_1_102 (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5))

private theorem ec99905_3645_1_278 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_3645_1_263)) ec99905_3645_1_263 :=
  ec99905_3645_1_276.2

private theorem ec99905_3645_1_279 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_3645_1_263) :=
  ec99905_3645_1_276.1

private theorem ec99905_3645_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_290 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_290 e))) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_3645_1_290 e)

private theorem ec99905_3645_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_293 e).1

private theorem ec99905_3645_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_290 e))) (ec99905_3645_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_293 e).2

private theorem ec99905_3645_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_3645_1_297 e) (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e)))) (@LT.lt Real Real.instLT (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_297 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_ceil (ec99905_3645_1_297 e)

private theorem ec99905_3645_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_297 e) (@Int.cast Real Real.instIntCast (@Int.ceil Real Real.instRing Real.linearOrder Real.instFloorRing (ec99905_3645_1_297 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_305 e).1

private theorem ec99905_3645_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@Neg.neg Int Int.instNegInt (ec99905_3645_1_352 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (@Int.cast Real Real.instIntCast (ec99905_3645_1_352 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_neg (ec99905_3645_1_352 e)

private theorem ec99905_3645_1_384 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_3645_1_263) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_3645_1_55)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_3645_1_263 ec99905_3645_1_55 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_3645_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (ec99905_3645_1_352 e) ec99905_3645_1_40)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Int.cast Real Real.instIntCast (ec99905_3645_1_352 e)) (@Int.cast Real Real.instIntCast ec99905_3645_1_40)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_add (ec99905_3645_1_352 e) ec99905_3645_1_40

private theorem ec99905_3645_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_453 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_43 ec99905_3645_1_419 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_454 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_43 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419

private theorem ec99905_3645_1_455 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_37 (ec99905_3645_1_428 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_458 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_3645_1_451

private theorem ec99905_3645_1_463 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862980) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862980) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862980) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)

private theorem ec99905_3645_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_451 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_3645_1_451

private theorem ec99905_3645_1_466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_471 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_460 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_460 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_460 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_460 e)

private theorem ec99905_3645_1_474 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_90 (ec99905_3645_1_417 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26476548) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26476548) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26476548) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)

private theorem ec99905_3645_1_476 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_470 e)

private theorem ec99905_3645_1_491 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_3645_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_3645_1_62 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_3645_1_290 e) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 0) (ec99905_3645_1_277 e)

private theorem ec99905_3645_1_492 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_62 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_274 (ec99905_3645_1_62 e) ec99905_3645_1_279 (ec99905_3645_1_20 e ec_h0)

private theorem ec99905_3645_1_493 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_3645_1_274) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_62 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_3645_1_274 (ec99905_3645_1_62 e) (ec99905_3645_1_20 e ec_h0) ec99905_3645_1_279

private theorem ec99905_3645_1_495 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_3645_1_490 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_490 e))) (ec99905_3645_1_490 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_3645_1_490 e)

private theorem ec99905_3645_1_498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_3645_1_490 e))) (ec99905_3645_1_490 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_495 e).2

private theorem ec99905_3645_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_72 (ec99905_3645_1_487 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_517 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 110100504) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 110100504) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 110100504) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e)

private theorem ec99905_3645_1_518 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_515 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_515 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_515 e)

private theorem ec99905_3645_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) ec99905_3645_1_55 ec99905_3645_1_126 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_126) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_470 e) ec99905_3645_1_55 ec99905_3645_1_126

private theorem ec99905_3645_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Int.cast Real Real.instIntCast (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (ec99905_3645_1_432 e) (ec99905_3645_1_374 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Int.cast Real Real.instIntCast (ec99905_3645_1_432 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (@Int.cast Real Real.instIntCast (ec99905_3645_1_374 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_sub (ec99905_3645_1_432 e) (ec99905_3645_1_374 e)

private theorem ec99905_3645_1_541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_68 (ec99905_3645_1_519 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215540862984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215540862984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215540862984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_68 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)

private theorem ec99905_3645_1_548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_543 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_543 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_543 e)

private theorem ec99905_3645_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_543 e)

private theorem ec99905_3645_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_145 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_160 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_143 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_71 (ec99905_3645_1_538 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_129 (ec99905_3645_1_538 e)

private theorem ec99905_3645_1_570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_564 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_564 e)

private theorem ec99905_3645_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_564 e)

private theorem ec99905_3645_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_52 (ec99905_3645_1_552 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_52 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e)

private theorem ec99905_3645_1_579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_578 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_578 e)

private theorem ec99905_3645_1_586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_88 (ec99905_3645_1_557 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_131 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_163 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_156 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_148 (ec99905_3645_1_557 e)

private theorem ec99905_3645_1_595 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (ec99905_3645_1_569 e) (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58)) (And (@LE.le Real Real.instLE ec99905_3645_1_58 (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58)) (And (@LE.le Real Real.instLE (ec99905_3645_1_569 e) ec99905_3645_1_58 → @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) ec99905_3645_1_58) (@LE.le Real Real.instLE ec99905_3645_1_58 (ec99905_3645_1_569 e) → @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) (ec99905_3645_1_569 e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.max_rules (ec99905_3645_1_569 e) ec99905_3645_1_58

private theorem ec99905_3645_1_597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_575 e) (ec99905_3645_1_32 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_3645_1_32 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_575 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_3645_1_575 e) (ec99905_3645_1_32 e)).2.2.1

private theorem ec99905_3645_1_601 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_78 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_602 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_66 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) ec99905_3645_1_42 (ec99905_3645_1_592 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_69 (ec99905_3645_1_592 e)

private theorem ec99905_3645_1_607 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_608 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_160 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_145 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_612 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_147 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) ec99905_3645_1_55 ec99905_3645_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_564 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_564 e) ec99905_3645_1_55 ec99905_3645_1_150

private theorem ec99905_3645_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_71 (ec99905_3645_1_593 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_129 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_147 ec99905_3645_1_583 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583

private theorem ec99905_3645_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7215545319428) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7215545319428) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7215545319428) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_143 (ec99905_3645_1_593 e)

private theorem ec99905_3645_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_112 e) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_580 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_112 e) → @LE.le Real Real.instLE (ec99905_3645_1_112 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_3645_1_580 e) → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_580 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_3645_1_112 e) (ec99905_3645_1_580 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_112 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_580 e))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_3645_1_112 e) (ec99905_3645_1_580 e)).2.2.2.2.2

private theorem ec99905_3645_1_619 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_605 e)

private theorem ec99905_3645_1_621 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_622 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_623 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_624 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_625 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_3645_1_610 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec99905_3645_1_610 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 ec99905_3645_1_610

private theorem ec99905_3645_1_626 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_605 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_605 e)

private theorem ec99905_3645_1_638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_297 e) (ec99905_3645_1_375 e) (ec99905_3645_1_298 e) (ec99905_3645_1_325 e)

private theorem ec99905_3645_1_645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_154 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_122 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_156 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_142 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_148 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_88 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_163 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_88 (ec99905_3645_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_131 (ec99905_3645_1_631 e)

private theorem ec99905_3645_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_80 (ec99905_3645_1_632 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_119 (ec99905_3645_1_632 e)

private theorem ec99905_3645_1_655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_654 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_654 e)

private theorem ec99905_3645_1_658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_654 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_654 e)

private theorem ec99905_3645_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_3645_1_628 e) ec99905_3645_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_3645_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_628 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_3645_1_628 e) ec99905_3645_1_35 ((by decide +kernel))).2.2.1

private theorem ec99905_3645_1_662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) ec99905_3645_1_55 ec99905_3645_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_605 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_55) (Nat.mul n ec99905_3645_1_150) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_605 e) ec99905_3645_1_55 ec99905_3645_1_150

private theorem ec99905_3645_1_676 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_22 ec99905_3645_1_175 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453

private theorem ec99905_3645_1_677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_25 ec99905_3645_1_196 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)

private theorem ec99905_3645_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_47 (ec99905_3645_1_327 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_471 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)

private theorem ec99905_3645_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_3645_1_494 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec99905_3645_1_317 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_3645_1_494 e) (ec99905_3645_1_317 e) Bool.false (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_3645_1_317 e) ec99905_3645_1_292 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_3645_1_270 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 2))))

private theorem ec99905_3645_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_53 (ec99905_3645_1_420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_512 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e)

private theorem ec99905_3645_1_694 :
    @LE.le Real Real.instLE ec99905_3645_1_104 ec99905_3645_1_296 :=
  ec99905_3645_1_125 ec99905_3645_1_263 ec99905_3645_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_3645_1_263 ec99905_3645_1_104 ec99905_3645_1_384) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_3645_1_296 ec99905_3645_1_263 ec99905_3645_1_278)

private theorem ec99905_3645_1_697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_142 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_80 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_122 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_80 (ec99905_3645_1_693 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_119 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_37 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_463 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980)) (ec99905_3645_1_677 e)

private theorem ec99905_3645_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_154 (ec99905_3645_1_693 e)

private theorem ec99905_3645_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_700 e)

private theorem ec99905_3645_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_700 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_3645_1_700 e)

private theorem ec99905_3645_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) ec99905_3645_1_26 ec99905_3645_1_184 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_471 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e)

private theorem ec99905_3645_1_707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_36 (ec99905_3645_1_467 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_542 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)

private theorem ec99905_3645_1_713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_50 (ec99905_3645_1_426 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_566 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e)

private theorem ec99905_3645_1_717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_7 (ec99905_3645_1_425 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)

private theorem ec99905_3645_1_719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_66 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) ec99905_3645_1_42 (ec99905_3645_1_715 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_69 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_42 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_78 (ec99905_3645_1_715 e)

private theorem ec99905_3645_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e)) (ec99905_3645_1_297 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 ec99905_3645_1_33) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_590 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e)

private theorem ec99905_3645_1_723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_33 (ec99905_3645_1_468 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_591 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e)

private theorem ec99905_3645_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_466 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548)) (ec99905_3645_1_706 e)

private theorem ec99905_3645_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) ec99905_3645_1_14 ec99905_3645_1_207 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_512 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)

private theorem ec99905_3645_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) ec99905_3645_1_16 (ec99905_3645_1_509 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_79 (ec99905_3645_1_592 e) ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)

private theorem ec99905_3645_1_730 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_73 ec99905_3645_1_496 :=
  ec99905_3645_1_608 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616

private theorem ec99905_3645_1_731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_50 (ec99905_3645_1_473 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_609 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e)

private theorem ec99905_3645_1_732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_628 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_627 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_628 e) (ec99905_3645_1_627 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_3645_1_562 e) (ec99905_3645_1_32 e))

private theorem ec99905_3645_1_735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_33 (ec99905_3645_1_479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_649 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)

private theorem ec99905_3645_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_42 (ec99905_3645_1_482 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_645 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)

private theorem ec99905_3645_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) ec99905_3645_1_13 ec99905_3645_1_199 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_542 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)

private theorem ec99905_3645_1_739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_669 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_667 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_669 e) (ec99905_3645_1_667 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_3645_1_606 e) ec99905_3645_1_35)

private theorem ec99905_3645_1_741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e) ec99905_3645_1_6 ec99905_3645_1_191 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_566 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)

private theorem ec99905_3645_1_747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_238 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_238 (ec99905_3645_1_743 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)

private theorem ec99905_3645_1_752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) ec99905_3645_1_10 ec99905_3645_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_591 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)

private theorem ec99905_3645_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_748 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_748 e)

private theorem ec99905_3645_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_68 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_544 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984)) (ec99905_3645_1_737 e)

private theorem ec99905_3645_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e) ec99905_3645_1_6 ec99905_3645_1_191 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_609 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)

private theorem ec99905_3645_1_759 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_31 ec99905_3645_1_326 :=
  ec99905_3645_1_608 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730

private theorem ec99905_3645_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_538 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_565 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_741 e)

private theorem ec99905_3645_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_632 e) ec99905_3645_1_16 (ec99905_3645_1_405 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_645 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e)

private theorem ec99905_3645_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) ec99905_3645_1_10 (ec99905_3645_1_406 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_649 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e)

private theorem ec99905_3645_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_283 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_321 (ec99905_3645_1_766 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2525680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2525680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2525680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)

private theorem ec99905_3645_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_283 (ec99905_3645_1_767 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9407839477591871325285600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9407839477591871325285600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9407839477591871325285600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)

private theorem ec99905_3645_1_778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_774 e)

private theorem ec99905_3645_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_772 e)

private theorem ec99905_3645_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7215545319428) ec99905_3645_1_71 (ec99905_3645_1_593 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_71 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_611 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_758 e)

private theorem ec99905_3645_1_796 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 ec99905_3645_1_1 ec99905_3645_1_192 :=
  ec99905_3645_1_608 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759

private theorem ec99905_3645_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_42 (ec99905_3645_1_675 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_702 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)

private theorem ec99905_3645_1_798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) ec99905_3645_1_282 ec99905_3645_1_391 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_3645_1_282) (Nat.mul n ec99905_3645_1_391) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_790 e ec99905_3645_1_282 ec99905_3645_1_391

private theorem ec99905_3645_1_801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e)) (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_88 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_647 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_765 e)

private theorem ec99905_3645_1_803 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_147 (nat_lit 1)) :=
  ec99905_3645_1_607 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec99905_3645_1_796

private theorem ec99905_3645_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) ec99905_3645_1_16 (ec99905_3645_1_674 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_79 (ec99905_3645_1_715 e) ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e)

private theorem ec99905_3645_1_807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_251 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_251 (ec99905_3645_1_806 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_251 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)

private theorem ec99905_3645_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_809 e)

private theorem ec99905_3645_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_3645_1_80 (ec99905_3645_1_693 e) ec99905_3645_1_16 (ec99905_3645_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_702 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)

private theorem ec99905_3645_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_224 (ec99905_3645_1_734 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e)

private theorem ec99905_3645_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e)) (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_238 ec99905_3645_1_224) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_749 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e)

private theorem ec99905_3645_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_285 (ec99905_3645_1_746 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e)

private theorem ec99905_3645_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_273 (ec99905_3645_1_761 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)

private theorem ec99905_3645_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_181 (ec99905_3645_1_709 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)

private theorem ec99905_3645_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_236 (ec99905_3645_1_805 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)

private theorem ec99905_3645_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_265 (ec99905_3645_1_738 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)

private theorem ec99905_3645_1_825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_135 (ec99905_3645_1_643 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)

private theorem ec99905_3645_1_826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_254 (ec99905_3645_1_744 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)

private theorem ec99905_3645_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_82 (ec99905_3645_1_594 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e)

private theorem ec99905_3645_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_255 (ec99905_3645_1_733 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e)

private theorem ec99905_3645_1_829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_239 (ec99905_3645_1_725 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)

private theorem ec99905_3645_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_34 (ec99905_3645_1_483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e)

private theorem ec99905_3645_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) ec99905_3645_1_2 (ec99905_3645_1_429 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_751 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)

private theorem ec99905_3645_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_233 (ec99905_3645_1_802 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e)

private theorem ec99905_3645_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_240 (ec99905_3645_1_696 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)

private theorem ec99905_3645_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_219 (ec99905_3645_1_687 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)

private theorem ec99905_3645_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_157 (ec99905_3645_1_632 e) (Nat.add ec99905_3645_1_194 ec99905_3645_1_485) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) (nat_lit 0) ec99905_3645_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_3645_1_654 e)) (ec99905_3645_1_648 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_655 e ec99905_3645_1_194 ec99905_3645_1_485 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_654 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (nat_lit 0) ec99905_3645_1_139 (ec99905_3645_1_658 e) (ec99905_3645_1_646 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_764 e)) (ec99905_3645_1_638 e)) (ec99905_3645_1_655 e ec99905_3645_1_234 ec99905_3645_1_407 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_654 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_111 (nat_lit 0) ec99905_3645_1_200 (ec99905_3645_1_658 e) (ec99905_3645_1_646 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_111 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 ec99905_3645_1_111 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_275)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_654 e) (ec99905_3645_1_434 e) (ec99905_3645_1_445 e) ec99905_3645_1_287 ec99905_3645_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_3645_1_654 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_159 ec99905_3645_1_173 (ec99905_3645_1_648 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_764 e)) (ec99905_3645_1_648 e ec99905_3645_1_16 ec99905_3645_1_111 (ec99905_3645_1_405 e) (ec99905_3645_1_736 e))) (ec99905_3645_1_646 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_482 e) (ec99905_3645_1_653 e)) (ec99905_3645_1_392 e))))

private theorem ec99905_3645_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_230 (ec99905_3645_1_683 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)

private theorem ec99905_3645_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_174 (ec99905_3645_1_679 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e)

private theorem ec99905_3645_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_3645_1_107 (ec99905_3645_1_330 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_123 (ec99905_3645_1_290 e) (ec99905_3645_1_330 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 110100504) ec99905_3645_1_72 (ec99905_3645_1_487 e) (Nat.add ec99905_3645_1_358 ec99905_3645_1_355) ec99905_3645_1_107 (ec99905_3645_1_290 e) (Nat.mul (nat_lit 27525120) ec99905_3645_1_133) (ec99905_3645_1_105 ec99905_3645_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_515 e) ec99905_3645_1_55 ec99905_3645_1_133 (nat_lit 27525120) (ec99905_3645_1_513 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504)) (ec99905_3645_1_727 e))) (ec99905_3645_1_517 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_515 e) ec99905_3645_1_358 ec99905_3645_1_355 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_515 e) ec99905_3645_1_338 Bool.true (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_515 e) ec99905_3645_1_101 (ec99905_3645_1_62 e) ec99905_3645_1_198 ec99905_3645_1_226 (ec99905_3645_1_518 e ec99905_3645_1_55 ec99905_3645_1_136 (nat_lit 5505024) (ec99905_3645_1_517 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 110100504)) (ec99905_3645_1_727 e))) (ec99905_3645_1_513 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26476548) ec99905_3645_1_90 (ec99905_3645_1_417 e) (Nat.add ec99905_3645_1_345 ec99905_3645_1_431) ec99905_3645_1_101 (ec99905_3645_1_62 e) (Nat.mul (nat_lit 5505024) ec99905_3645_1_126) (ec99905_3645_1_98 ec99905_3645_1_47) (ec99905_3645_1_523 e (nat_lit 5505024) (ec99905_3645_1_726 e)) (ec99905_3645_1_475 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_470 e) ec99905_3645_1_345 ec99905_3645_1_431 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_470 e) ec99905_3645_1_320 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_470 e) ec99905_3645_1_104 (ec99905_3645_1_103 e) ec99905_3645_1_197 ec99905_3645_1_209 (ec99905_3645_1_476 e ec99905_3645_1_55 ec99905_3645_1_164 (nat_lit 100) (ec99905_3645_1_475 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26476548)) (ec99905_3645_1_706 e))) (ec99905_3645_1_466 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e)) (ec99905_3645_1_125 ec99905_3645_1_296 (ec99905_3645_1_103 e) ec99905_3645_1_694 (ec99905_3645_1_493 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_470 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_103 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_62 e) ec99905_3645_1_118) ec99905_3645_1_228 ec99905_3645_1_342 (ec99905_3645_1_476 e (ec99905_3645_1_103 e) ec99905_3645_1_205 (nat_lit 65536) (ec99905_3645_1_475 e ec99905_3645_1_26 (ec99905_3645_1_103 e) ec99905_3645_1_184 (ec99905_3645_1_678 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_470 e) (ec99905_3645_1_62 e) ec99905_3645_1_118 ec99905_3645_1_215 ec99905_3645_1_187 (ec99905_3645_1_466 e ec99905_3645_1_47 (ec99905_3645_1_62 e) (ec99905_3645_1_327 e) (ec99905_3645_1_474 e)) (ec99905_3645_1_523 e (nat_lit 1048576) (ec99905_3645_1_726 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_3645_1_62 e)).2.1 (ec99905_3645_1_29 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_515 e) (ec99905_3645_1_100 e) (ec99905_3645_1_290 e) ec99905_3645_1_243 ec99905_3645_1_204 (ec99905_3645_1_518 e (ec99905_3645_1_62 e) ec99905_3645_1_231 (nat_lit 5) (ec99905_3645_1_517 e ec99905_3645_1_53 (ec99905_3645_1_62 e) (ec99905_3645_1_420 e) (ec99905_3645_1_516 e))) (ec99905_3645_1_513 e ec99905_3645_1_14 (ec99905_3645_1_290 e) ec99905_3645_1_207 (ec99905_3645_1_691 e)) (ec99905_3645_1_491 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) (ec99905_3645_1_299 e))

private theorem ec99905_3645_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_177 (ec99905_3645_1_799 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)

private theorem ec99905_3645_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_208 (ec99905_3645_1_670 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) (ec99905_3645_1_103 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_208) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e)

private theorem ec99905_3645_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (ec99905_3645_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 ec99905_3645_1_141) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_771 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)

private theorem ec99905_3645_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_141 (ec99905_3645_1_630 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)

private theorem ec99905_3645_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_77 (ec99905_3645_1_533 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e)

private theorem ec99905_3645_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_120 (ec99905_3645_1_589 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e)

private theorem ec99905_3645_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) ec99905_3645_1_282 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_120) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e)

private theorem ec99905_3645_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_41 ec99905_3645_1_422 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)

private theorem ec99905_3645_1_848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_87 (ec99905_3645_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e)

private theorem ec99905_3645_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_149 (ec99905_3645_1_763 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e)

private theorem ec99905_3645_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) ec99905_3645_1_0 ec99905_3645_1_206 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_777 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e)

private theorem ec99905_3645_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_39 (ec99905_3645_1_440 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e)

private theorem ec99905_3645_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_283 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_771 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600)) (ec99905_3645_1_850 e)

private theorem ec99905_3645_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_3645_1_282) (Nat.mul (nat_lit 1) ec99905_3645_1_335) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_789 e ec99905_3645_1_282 ec99905_3645_1_335 (nat_lit 1) (ec99905_3645_1_771 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e))

private theorem ec99905_3645_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e)) ec99905_3645_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_321 ec99905_3645_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_775 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e)

private theorem ec99905_3645_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) ec99905_3645_1_24 (ec99905_3645_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_768 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e)

private theorem ec99905_3645_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_76 (ec99905_3645_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e)

private theorem ec99905_3645_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_44 (ec99905_3645_1_714 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e)

private theorem ec99905_3645_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) ec99905_3645_1_23 (ec99905_3645_1_673 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_811 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e)

private theorem ec99905_3645_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_3645_1_55 (ec99905_3645_1_297 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 7215540862980) ec99905_3645_1_37 (ec99905_3645_1_428 e) (Nat.add ec99905_3645_1_266 ec99905_3645_1_212) ec99905_3645_1_55 (ec99905_3645_1_297 e) ec99905_3645_1_74 (ec99905_3645_1_60 ec99905_3645_1_25) (ec99905_3645_1_701 e) (ec99905_3645_1_457 e ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_460 e) ec99905_3645_1_266 ec99905_3645_1_212 Bool.true Bool.true (ec99905_3645_1_472 e ec99905_3645_1_113 (ec99905_3645_1_297 e) ec99905_3645_1_166 ec99905_3645_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_460 e) ec99905_3645_1_55 ec99905_3645_1_89 (nat_lit 1803885215744) (ec99905_3645_1_457 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862980)) (ec99905_3645_1_677 e))) (ec99905_3645_1_463 e ec99905_3645_1_25 (ec99905_3645_1_297 e) ec99905_3645_1_196 (ec99905_3645_1_455 e)) (ec99905_3645_1_161 (ec99905_3645_1_538 e) ec99905_3645_1_535 ec99905_3645_1_113 (ec99905_3645_1_297 e) ec99905_3645_1_203 ec99905_3645_1_171 (ec99905_3645_1_613 e (nat_lit 1803885215744) (ec99905_3645_1_762 e)) (ec99905_3645_1_567 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_564 e) ec99905_3645_1_360 ec99905_3645_1_433 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_564 e) ec99905_3645_1_334 Bool.true (nat_lit 65535) (ec99905_3645_1_570 e ec99905_3645_1_107 (ec99905_3645_1_330 e) ec99905_3645_1_193 ec99905_3645_1_223 (ec99905_3645_1_573 e ec99905_3645_1_55 ec99905_3645_1_155 (nat_lit 27525120) (ec99905_3645_1_567 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_741 e))) (ec99905_3645_1_565 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e)) (ec99905_3645_1_838 e ec_h0))) (ec99905_3645_1_570 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_330 e)) (ec99905_3645_1_304 e ec99905_3645_1_118) ec99905_3645_1_237 ec99905_3645_1_323 (ec99905_3645_1_573 e (ec99905_3645_1_330 e) ec99905_3645_1_218 (nat_lit 65536) (ec99905_3645_1_567 e ec99905_3645_1_50 (ec99905_3645_1_330 e) (ec99905_3645_1_426 e) (ec99905_3645_1_568 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_564 e) (ec99905_3645_1_297 e) ec99905_3645_1_118 ec99905_3645_1_179 ec99905_3645_1_172 (ec99905_3645_1_565 e ec99905_3645_1_6 (ec99905_3645_1_297 e) ec99905_3645_1_191 (ec99905_3645_1_713 e)) (ec99905_3645_1_613 e (nat_lit 1048576) (ec99905_3645_1_762 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_3645_1_297 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_297 e) (ec99905_3645_1_298 e))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_460 e) ec99905_3645_1_121 Bool.true (nat_lit 1803885215742) (ec99905_3645_1_472 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_460 e)) (ec99905_3645_1_701 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))

private theorem ec99905_3645_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_3645_1_296 (ec99905_3645_1_103 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_424 ec99905_3645_1_404) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e ec99905_3645_1_296 (ec99905_3645_1_103 e) ec99905_3645_1_424 ec99905_3645_1_404 (ec99905_3645_1_769 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)) (ec99905_3645_1_841 e)

private theorem ec99905_3645_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) (Nat.add ec99905_3645_1_437 ec99905_3645_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_793 e (ec99905_3645_1_450 e) ec99905_3645_1_314 ec99905_3645_1_437 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)) (ec99905_3645_1_853 e)

private theorem ec99905_3645_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_424 ec99905_3645_1_404) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_860 e (ec99905_3645_1_493 e ec_h0)

private theorem ec99905_3645_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (ec99905_3645_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_3645_1_251 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_807 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_3645_1_858 e)

private theorem ec99905_3645_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_3645_1_672 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_3645_1_251 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_810 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec99905_3645_1_858 e)

private theorem ec99905_3645_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_635 e)) (Nat.mul (nat_lit 2) ec99905_3645_1_288) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_812 e (ec99905_3645_1_635 e) ec99905_3645_1_288 (nat_lit 2) (ec99905_3645_1_807 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e))

private theorem ec99905_3645_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_521) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_521 Bool.false (nat_lit 1) (ec99905_3645_1_815 e (ec99905_3645_1_494 e) (ec99905_3645_1_503 e) ec99905_3645_1_380 ec99905_3645_1_371 (ec99905_3645_1_810 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e)) (ec99905_3645_1_807 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)) (ec99905_3645_1_498 e))

private theorem ec99905_3645_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (ec99905_3645_1_636 e) ec99905_3645_1_311 → @Eq Real (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) ec99905_3645_1_284 ec99905_3645_1_311 (ec99905_3645_1_810 e ec99905_3645_1_23 (ec99905_3645_1_635 e) (ec99905_3645_1_673 e) (ec99905_3645_1_857 e))

private theorem ec99905_3645_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_180 ec99905_3645_1_189) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_548 e ec99905_3645_1_113 (ec99905_3645_1_375 e) ec99905_3645_1_180 ec99905_3645_1_189 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_543 e) ec99905_3645_1_55 ec99905_3645_1_138 (nat_lit 1803885215744) (ec99905_3645_1_545 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215540862984)) (ec99905_3645_1_737 e))) (ec99905_3645_1_544 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)) (ec99905_3645_1_161 (ec99905_3645_1_593 e) ec99905_3645_1_535 ec99905_3645_1_113 (ec99905_3645_1_375 e) ec99905_3645_1_203 ec99905_3645_1_171 (ec99905_3645_1_662 e (nat_lit 1803885215744) (ec99905_3645_1_795 e)) (ec99905_3645_1_617 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_605 e) ec99905_3645_1_360 ec99905_3645_1_433 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_605 e) ec99905_3645_1_334 Bool.true (nat_lit 65535) (ec99905_3645_1_626 e ec99905_3645_1_107 (ec99905_3645_1_388 e) ec99905_3645_1_193 ec99905_3645_1_223 (ec99905_3645_1_620 e ec99905_3645_1_55 ec99905_3645_1_155 (nat_lit 27525120) (ec99905_3645_1_617 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7215545319428)) (ec99905_3645_1_758 e))) (ec99905_3645_1_611 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e)) (ec99905_3645_1_123 (ec99905_3645_1_330 e) (ec99905_3645_1_388 e) (ec99905_3645_1_838 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_3645_1_297 e) (ec99905_3645_1_375 e) (ec99905_3645_1_325 e) (ec99905_3645_1_298 e))))) (ec99905_3645_1_626 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_3645_1_388 e)) (ec99905_3645_1_378 e ec99905_3645_1_118) ec99905_3645_1_237 ec99905_3645_1_323 (ec99905_3645_1_620 e (ec99905_3645_1_388 e) ec99905_3645_1_218 (nat_lit 65536) (ec99905_3645_1_617 e ec99905_3645_1_50 (ec99905_3645_1_388 e) (ec99905_3645_1_473 e) (ec99905_3645_1_614 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_605 e) (ec99905_3645_1_375 e) ec99905_3645_1_118 ec99905_3645_1_179 ec99905_3645_1_172 (ec99905_3645_1_611 e ec99905_3645_1_6 (ec99905_3645_1_375 e) ec99905_3645_1_191 (ec99905_3645_1_731 e)) (ec99905_3645_1_662 e (nat_lit 1048576) (ec99905_3645_1_795 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_3645_1_375 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (ec99905_3645_1_638 e))))))

private theorem ec99905_3645_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) ec99905_3645_1_235 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_318 ec99905_3645_1_235) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_549 e ec99905_3645_1_318 ec99905_3645_1_235 Bool.true Bool.true (ec99905_3645_1_868 e ec_h0)

private theorem ec99905_3645_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_290 e) (ec99905_3645_1_100 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_402 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_774 e) (ec99905_3645_1_100 e) (ec99905_3645_1_290 e) ec99905_3645_1_402 ec99905_3645_1_387 (ec99905_3645_1_787 e (ec99905_3645_1_62 e) ec99905_3645_1_396 (nat_lit 5) (ec99905_3645_1_770 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e))) (ec99905_3645_1_842 e)

private theorem ec99905_3645_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 84) ec99905_3645_1_251 (Nat.add (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_262 ec99905_3645_1_236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) (ec99905_3645_1_262 ec99905_3645_1_236) (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_807 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_809 e) (ec99905_3645_1_629 e) ec99905_3645_1_356 (nat_lit 4) (ec99905_3645_1_810 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e)))

private theorem ec99905_3645_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 84) ec99905_3645_1_251 (Nat.add (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) (Nat.mul (Nat.succ (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) ec99905_3645_1_356) (ec99905_3645_1_262 ec99905_3645_1_236))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_871 e (nat_lit 0)

private theorem ec99905_3645_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec99905_3645_1_251 (ec99905_3645_1_806 e)) (Nat.add ec99905_3645_1_695 ec99905_3645_1_711) Bool.true → @LT.lt Real Real.instLT (ec99905_3645_1_317 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_3645_1_629 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_872 e ((by decide +kernel))

private theorem ec99905_3645_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) (Nat.add ec99905_3645_1_438 ec99905_3645_1_408) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_637 e) ec99905_3645_1_324 ec99905_3645_1_438 ec99905_3645_1_408 (ec99905_3645_1_775 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)) (ec99905_3645_1_798 e (nat_lit 2) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_3645_1_274 (ec99905_3645_1_62 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_363 ec99905_3645_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_786 e ec99905_3645_1_274 (ec99905_3645_1_62 e) ec99905_3645_1_363 ec99905_3645_1_397 (ec99905_3645_1_770 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e)) (ec99905_3645_1_771 e ec99905_3645_1_174 (ec99905_3645_1_62 e) (ec99905_3645_1_679 e) (ec99905_3645_1_834 e))

private theorem ec99905_3645_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_363 ec99905_3645_1_397) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_875 e (ec99905_3645_1_20 e ec_h0)

private theorem ec99905_3645_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_402 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_870 e (ec99905_3645_1_491 e)

private theorem ec99905_3645_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_551) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_780 e ec99905_3645_1_551 Bool.false (nat_lit 5119) (ec99905_3645_1_862 e ec_h0)

private theorem ec99905_3645_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_588 e) (Nat.add ec99905_3645_1_130 ec99905_3645_1_222) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_588 e) ec99905_3645_1_55 (ec99905_3645_1_297 e) ec99905_3645_1_130 ec99905_3645_1_222 (ec99905_3645_1_587 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_753 e)) (ec99905_3645_1_722 e) (ec99905_3645_1_859 e ec_h0)

private theorem ec99905_3645_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (Nat.add (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_294 ec99905_3645_1_219))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) (ec99905_3645_1_294 ec99905_3645_1_219) (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_771 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)) (ec99905_3645_1_787 e (ec99905_3645_1_290 e) ec99905_3645_1_376 (nat_lit 256) (ec99905_3645_1_770 e ec99905_3645_1_141 (ec99905_3645_1_290 e) (ec99905_3645_1_630 e) (ec99905_3645_1_837 e)))

private theorem ec99905_3645_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (Nat.add (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.mul (nat_lit 256) ec99905_3645_1_376) (ec99905_3645_1_294 ec99905_3645_1_219))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_880 e (nat_lit 99)

private theorem ec99905_3645_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) s → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_881 e ((by decide +kernel))

private theorem ec99905_3645_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9407839477591871325285600) ec99905_3645_1_283 (ec99905_3645_1_767 e)) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) Bool.true → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_882 e Bool.true

private theorem ec99905_3645_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_318 ec99905_3645_1_235) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_869 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_3645_1_543 e) ec99905_3645_1_190 Bool.true (nat_lit 1803885215742) (ec99905_3645_1_548 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_543 e)) (ec99905_3645_1_756 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_3645_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_525 ec99905_3645_1_480) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_525 ec99905_3645_1_480 Bool.false Bool.false (ec99905_3645_1_866 e)

private theorem ec99905_3645_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 127499)) ec99905_3645_1_524) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_524 Bool.false (nat_lit 127499) (ec99905_3645_1_876 e ec_h0)

private theorem ec99905_3645_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 25499)) ec99905_3645_1_532) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_532 Bool.false (nat_lit 25499) (ec99905_3645_1_877 e)

private theorem ec99905_3645_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_809 e) (ec99905_3645_1_640 e) ec99905_3645_1_307 → @Eq Real (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) ec99905_3645_1_271 ec99905_3645_1_307 (ec99905_3645_1_864 e)

private theorem ec99905_3645_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_559 ec99905_3645_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_782 e ec99905_3645_1_559 ec99905_3645_1_615 Bool.false Bool.false (ec99905_3645_1_878 e ec_h0)

private theorem ec99905_3645_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_3645_1_263 ec99905_3645_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_367 ec99905_3645_1_444) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_785 e ec99905_3645_1_104 ec99905_3645_1_263 ec99905_3645_1_367 ec99905_3645_1_444 (ec99905_3645_1_779 e ec99905_3645_1_55 ec99905_3645_1_347 (nat_lit 100) (ec99905_3645_1_769 e ec99905_3645_1_24 ec99905_3645_1_55 (ec99905_3645_1_361 e) (ec99905_3645_1_851 e))) (ec99905_3645_1_775 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e))

private theorem ec99905_3645_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_367 ec99905_3645_1_444) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_890 e ec99905_3645_1_384

private theorem ec99905_3645_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_348 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_792 e (ec99905_3645_1_330 e) (ec99905_3645_1_290 e) ec99905_3645_1_348 ec99905_3645_1_387 (ec99905_3645_1_770 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)) (ec99905_3645_1_842 e)

private theorem ec99905_3645_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_561 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_528 ec99905_3645_1_561) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_528 ec99905_3645_1_561 Bool.false Bool.false (ec99905_3645_1_886 e ec_h0)

private theorem ec99905_3645_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_348 ec99905_3645_1_387) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_892 e (ec99905_3645_1_299 e)

private theorem ec99905_3645_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_547) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_547 Bool.false (nat_lit 5119) (ec99905_3645_1_891 e)

private theorem ec99905_3645_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_543 e) (Nat.add ec99905_3645_1_308 ec99905_3645_1_427) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_549 e ec99905_3645_1_308 ec99905_3645_1_427 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_543 e) ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_214 ec99905_3645_1_140 (ec99905_3645_1_545 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)) (ec99905_3645_1_756 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_3645_1_111 ec99905_3645_1_55 ec99905_3645_1_275)) (ec99905_3645_1_884 e ec_h0)

private theorem ec99905_3645_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_388 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_436 ec99905_3645_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_786 e (ec99905_3645_1_450 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_388 e) ec99905_3645_1_314) ec99905_3645_1_436 ec99905_3645_1_537 (ec99905_3645_1_770 e ec99905_3645_1_254 (ec99905_3645_1_450 e) (ec99905_3645_1_744 e) (ec99905_3645_1_821 e)) (ec99905_3645_1_793 e (ec99905_3645_1_388 e) ec99905_3645_1_314 ec99905_3645_1_443 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)) (ec99905_3645_1_853 e))

private theorem ec99905_3645_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_588 e) (Nat.add ec99905_3645_1_412 ec99905_3645_1_313) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_588 e) ec99905_3645_1_412 ec99905_3645_1_313 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_588 e) (ec99905_3645_1_375 e) (ec99905_3645_1_304 e ec99905_3645_1_55) ec99905_3645_1_195 ec99905_3645_1_312 (ec99905_3645_1_587 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_588 e) (ec99905_3645_1_297 e) ec99905_3645_1_55 ec99905_3645_1_222 ec99905_3645_1_152 (ec99905_3645_1_722 e) (ec99905_3645_1_590 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_753 e))) (ec99905_3645_1_305 e).2) (ec99905_3645_1_879 e ec_h0)

private theorem ec99905_3645_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) (Nat.add ec99905_3645_1_404 ec99905_3645_1_369) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_103 e) ec99905_3645_1_28 ec99905_3645_1_404 ec99905_3645_1_369 (ec99905_3645_1_841 e) (ec99905_3645_1_775 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e))

private theorem ec99905_3645_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_3645_1_103 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_416 ec99905_3645_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_785 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_3645_1_103 e)) (ec99905_3645_1_344 e) ec99905_3645_1_416 ec99905_3645_1_381 (ec99905_3645_1_779 e (ec99905_3645_1_103 e) ec99905_3645_1_414 (nat_lit 3) (ec99905_3645_1_769 e ec99905_3645_1_208 (ec99905_3645_1_103 e) (ec99905_3645_1_670 e) (ec99905_3645_1_836 e))) (ec99905_3645_1_775 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e))

private theorem ec99905_3645_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_514) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_514 Bool.false (nat_lit 99) (ec99905_3645_1_894 e)

private theorem ec99905_3645_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_416 ec99905_3645_1_381) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_900 e (ec99905_3645_1_250 e).2.1

private theorem ec99905_3645_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_700 e) (Nat.add ec99905_3645_1_241 ec99905_3645_1_478) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_703 e ec99905_3645_1_241 ec99905_3645_1_478 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_700 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_445 e) (nat_lit 0) ec99905_3645_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_700 e)) (ec99905_3645_1_698 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)) (ec99905_3645_1_835 e)) (ec99905_3645_1_703 e ec99905_3645_1_202 ec99905_3645_1_403 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_700 e) (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_159 (nat_lit 0) (ec99905_3645_1_697 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_817 e)) (ec99905_3645_1_704 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 8) ec99905_3645_1_52 (ec99905_3645_1_552 e) (Nat.add ec99905_3645_1_201 ec99905_3645_1_253) (ec99905_3645_1_393 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_63 (nat_lit 1)) (nat_lit 0) (ec99905_3645_1_577 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec99905_3645_1_717 e)) (ec99905_3645_1_579 e) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_578 e) ec99905_3645_1_201 ec99905_3645_1_253 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_578 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_375 e) (nat_lit 0) ec99905_3645_1_151 (ec99905_3645_1_579 e) (ec99905_3645_1_577 e ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)) (ec99905_3645_1_638 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_578 e) (ec99905_3645_1_393 e) (ec99905_3645_1_379 e) ec99905_3645_1_75 ec99905_3645_1_158 (ec99905_3645_1_576 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec99905_3645_1_717 e)) (ec99905_3645_1_576 e ec99905_3645_1_7 (ec99905_3645_1_375 e) (ec99905_3645_1_425 e) (ec99905_3645_1_574 e)) (ec99905_3645_1_359 e)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_700 e) (ec99905_3645_1_563 e) (ec99905_3645_1_569 e) ec99905_3645_1_301 ec99905_3645_1_200 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_3645_1_700 e) (ec99905_3645_1_445 e) (ec99905_3645_1_399 e) ec99905_3645_1_220 ec99905_3645_1_139 (ec99905_3645_1_697 e ec99905_3645_1_42 (ec99905_3645_1_445 e) (ec99905_3645_1_675 e) (ec99905_3645_1_699 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_3645_1_700 e) (ec99905_3645_1_393 e) ec99905_3645_1_139 (ec99905_3645_1_698 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_817 e)))) (ec99905_3645_1_698 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)) (ec99905_3645_1_540 e)))

private theorem ec99905_3645_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_554 ec99905_3645_1_550) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_554 ec99905_3645_1_550 Bool.false Bool.false (ec99905_3645_1_895 e)

private theorem ec99905_3645_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_286 ec99905_3645_1_558) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_286 ec99905_3645_1_558 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_748 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_748 e)) (ec99905_3645_1_749 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841) (ec99905_3645_1_754 e (ec99905_3645_1_569 e) (ec99905_3645_1_563 e) ec99905_3645_1_346 ec99905_3645_1_477 (ec99905_3645_1_747 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_748 e) (ec99905_3645_1_445 e) (ec99905_3645_1_399 e) ec99905_3645_1_366 ec99905_3645_1_258 (ec99905_3645_1_819 e) (ec99905_3645_1_747 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_3645_1_831 e))) (ec99905_3645_1_540 e))

private theorem ec99905_3645_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_3645_1_111 (ec99905_3645_1_375 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 7215540862984) ec99905_3645_1_68 (ec99905_3645_1_519 e) (Nat.add ec99905_3645_1_308 ec99905_3645_1_427) ec99905_3645_1_111 (ec99905_3645_1_375 e) (ec99905_3645_1_115 ec99905_3645_1_36) (ec99905_3645_1_94 ec99905_3645_1_13) (ec99905_3645_1_544 e ec99905_3645_1_36 ec99905_3645_1_111 (ec99905_3645_1_467 e) (ec99905_3645_1_541 e)) (ec99905_3645_1_545 e ec99905_3645_1_13 (ec99905_3645_1_375 e) ec99905_3645_1_199 (ec99905_3645_1_707 e)) (nat_lit 0) ((by decide +kernel)) Bool.true (ec99905_3645_1_896 e ec_h0)

private theorem ec99905_3645_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_536) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_536 Bool.false (nat_lit 5119) (ec99905_3645_1_902 e)

private theorem ec99905_3645_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_539 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_522 ec99905_3645_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_522 ec99905_3645_1_539 Bool.false Bool.false (ec99905_3645_1_901 e)

private theorem ec99905_3645_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_297 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_557 e) (Nat.add ec99905_3645_1_412 ec99905_3645_1_313) (ec99905_3645_1_375 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_297 e)) ec99905_3645_1_176 (Nat.mul (nat_lit 2) ec99905_3645_1_216) (ec99905_3645_1_590 e ec99905_3645_1_10 (ec99905_3645_1_375 e) ec99905_3645_1_183 (ec99905_3645_1_723 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_588 e) (ec99905_3645_1_297 e) ec99905_3645_1_216 (nat_lit 2) (ec99905_3645_1_587 e ec99905_3645_1_33 (ec99905_3645_1_297 e) (ec99905_3645_1_468 e) (ec99905_3645_1_586 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_898 e ec_h0)

private theorem ec99905_3645_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_375 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_297 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_61 (ec99905_3645_1_375 e) (ec99905_3645_1_297 e) (ec99905_3645_1_638 e) (ec99905_3645_1_909 e ec_h0)

private theorem ec99905_3645_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_373 ec99905_3645_1_333) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_809 e) (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) ec99905_3645_1_373 ec99905_3645_1_333 (ec99905_3645_1_810 e ec99905_3645_1_177 (ec99905_3645_1_503 e) (ec99905_3645_1_799 e) (ec99905_3645_1_832 e)) (ec99905_3645_1_807 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e))

private theorem ec99905_3645_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_157 (ec99905_3645_1_693 e) (Nat.add ec99905_3645_1_241 ec99905_3645_1_478) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (nat_lit 0) ec99905_3645_1_173 (ec99905_3645_1_704 e) (ec99905_3645_1_697 e ec99905_3645_1_16 (ec99905_3645_1_569 e) (ec99905_3645_1_430 e) (ec99905_3645_1_797 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_903 e)

private theorem ec99905_3645_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (ec99905_3645_1_912 e)

private theorem ec99905_3645_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_109 ec99905_3645_1_274 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_337 ec99905_3645_1_365) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e ec99905_3645_1_109 ec99905_3645_1_274 ec99905_3645_1_337 ec99905_3645_1_365 (ec99905_3645_1_787 e ec99905_3645_1_55 ec99905_3645_1_322 (nat_lit 18446744073709551616) (ec99905_3645_1_770 e (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9407839477591871325285600)) (ec99905_3645_1_850 e))) (ec99905_3645_1_771 e ec99905_3645_1_77 ec99905_3645_1_274 (ec99905_3645_1_533 e) (ec99905_3645_1_843 e))

private theorem ec99905_3645_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Max.max Real Real.instMax (ec99905_3645_1_569 e) ec99905_3645_1_58) (ec99905_3645_1_569 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_3645_1_595 e).2.2.2 (ec99905_3645_1_913 e)

private theorem ec99905_3645_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_569 e) (ec99905_3645_1_596 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_569 e) (ec99905_3645_1_596 e) (ec99905_3645_1_912 e)

private theorem ec99905_3645_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_651 e) (Nat.add ec99905_3645_1_195 ec99905_3645_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_651 e) ec99905_3645_1_111 (ec99905_3645_1_375 e) ec99905_3645_1_195 ec99905_3645_1_152 (ec99905_3645_1_650 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e)) (ec99905_3645_1_801 e) (ec99905_3645_1_906 e ec_h0)

private theorem ec99905_3645_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_774 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) (Nat.add ec99905_3645_1_357 ec99905_3645_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_793 e (ec99905_3645_1_330 e) ec99905_3645_1_314 ec99905_3645_1_357 ec99905_3645_1_350 (ec99905_3645_1_771 e ec99905_3645_1_41 (ec99905_3645_1_330 e) ec99905_3645_1_422 (ec99905_3645_1_844 e)) (ec99905_3645_1_853 e)

private theorem ec99905_3645_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_599 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_423 ec99905_3645_1_529) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e (ec99905_3645_1_599 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_450 e) ec99905_3645_1_314) ec99905_3645_1_423 ec99905_3645_1_529 (ec99905_3645_1_770 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)) (ec99905_3645_1_861 e)

private theorem ec99905_3645_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_596 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_916 e (ec99905_3645_1_595 e).1

private theorem ec99905_3645_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_3645_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_3645_1_282) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_377 ec99905_3645_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_3645_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_3645_1_282) ec99905_3645_1_377 ec99905_3645_1_411 (ec99905_3645_1_779 e ec99905_3645_1_28 ec99905_3645_1_370 (nat_lit 256) (ec99905_3645_1_769 e ec99905_3645_1_39 ec99905_3645_1_28 (ec99905_3645_1_440 e) (ec99905_3645_1_848 e))) (ec99905_3645_1_798 e (nat_lit 595) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_377 ec99905_3645_1_411) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_921 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_3645_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_3645_1_596 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_3645_1_445 e))) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_596 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_61 (ec99905_3645_1_596 e) (ec99905_3645_1_445 e) (ec99905_3645_1_920 e)

private theorem ec99905_3645_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_309 ec99905_3645_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_415 ec99905_3645_1_372) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_791 e ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_415 ec99905_3645_1_372 (ec99905_3645_1_779 e ec99905_3645_1_282 ec99905_3645_1_394 (nat_lit 100) (ec99905_3645_1_769 e ec99905_3645_1_120 ec99905_3645_1_282 (ec99905_3645_1_589 e) (ec99905_3645_1_840 e))) (ec99905_3645_1_790 e ec99905_3645_1_55 ec99905_3645_1_349 (nat_lit 70) (ec99905_3645_1_854 e))

private theorem ec99905_3645_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_415 ec99905_3645_1_372) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_924 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_3645_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_3645_1_772 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) (Nat.add ec99905_3645_1_343 ec99905_3645_1_409) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_788 e (ec99905_3645_1_310 e) ec99905_3645_1_302 ec99905_3645_1_343 ec99905_3645_1_409 (ec99905_3645_1_775 e (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680)) (ec99905_3645_1_855 e)) (ec99905_3645_1_798 e (nat_lit 8) (ec99905_3645_1_846 e))

private theorem ec99905_3645_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 19)) ec99905_3645_1_530) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_530 Bool.false (nat_lit 19) (ec99905_3645_1_922 e)

private theorem ec99905_3645_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 630)) ec99905_3645_1_527) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_780 e ec99905_3645_1_527 Bool.true (nat_lit 630) (ec99905_3645_1_925 e)

private theorem ec99905_3645_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_435 ec99905_3645_1_446) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_435 ec99905_3645_1_446 Bool.false Bool.false (ec99905_3645_1_752 e (ec99905_3645_1_379 e) (ec99905_3645_1_393 e) ec99905_3645_1_281 ec99905_3645_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_3645_1_748 e) (ec99905_3645_1_375 e) ec99905_3645_1_281 (ec99905_3645_1_749 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e))) (ec99905_3645_1_749 e (nat_lit 1) (ec99905_3645_1_393 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32)) (ec99905_3645_1_831 e)) (ec99905_3645_1_359 e)) (ec99905_3645_1_752 e ec99905_3645_1_55 ec99905_3645_1_111 ec99905_3645_1_269 ec99905_3645_1_319 (ec99905_3645_1_747 e ec99905_3645_1_2 ec99905_3645_1_55 (ec99905_3645_1_429 e) (ec99905_3645_1_830 e)) (ec99905_3645_1_749 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e)) ec99905_3645_1_275)

private theorem ec99905_3645_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_692 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_546 ec99905_3645_1_692) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_546 ec99905_3645_1_692 Bool.false Bool.false (ec99905_3645_1_927 e)

private theorem ec99905_3645_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_3645_1_309 ec99905_3645_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_351 ec99905_3645_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_351 ec99905_3645_1_332 (ec99905_3645_1_787 e ec99905_3645_1_282 ec99905_3645_1_341 (nat_lit 100) (ec99905_3645_1_770 e ec99905_3645_1_0 ec99905_3645_1_282 ec99905_3645_1_206 (ec99905_3645_1_847 e))) (ec99905_3645_1_789 e ec99905_3645_1_55 ec99905_3645_1_316 (nat_lit 70) (ec99905_3645_1_852 e))

private theorem ec99905_3645_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_351 ec99905_3645_1_332) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_931 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_3645_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_306 ec99905_3645_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) ec99905_3645_1_306 ec99905_3645_1_354 (ec99905_3645_1_810 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e)) (ec99905_3645_1_807 e ec99905_3645_1_149 (ec99905_3645_1_629 e) (ec99905_3645_1_763 e) (ec99905_3645_1_839 e))

private theorem ec99905_3645_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_651 e) (Nat.add ec99905_3645_1_410 ec99905_3645_1_289) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_651 e) ec99905_3645_1_410 ec99905_3645_1_289 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_651 e) (ec99905_3645_1_445 e) (ec99905_3645_1_434 e) ec99905_3645_1_216 ec99905_3645_1_280 (ec99905_3645_1_650 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_3645_1_651 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_152 ec99905_3645_1_176 (ec99905_3645_1_801 e) (ec99905_3645_1_647 e ec99905_3645_1_10 ec99905_3645_1_111 (ec99905_3645_1_406 e) (ec99905_3645_1_735 e))) (ec99905_3645_1_392 e)) (ec99905_3645_1_917 e ec_h0)

private theorem ec99905_3645_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_306 ec99905_3645_1_354) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_933 e (ec99905_3645_1_597 e)

private theorem ec99905_3645_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 2)) ec99905_3645_1_501) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_501 Bool.true (nat_lit 2) (ec99905_3645_1_932 e)

private theorem ec99905_3645_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_441 ec99905_3645_1_506) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_783 e (ec99905_3645_1_388 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_330 e) ec99905_3645_1_314) ec99905_3645_1_441 ec99905_3645_1_506 (ec99905_3645_1_770 e ec99905_3645_1_273 (ec99905_3645_1_388 e) (ec99905_3645_1_761 e) (ec99905_3645_1_776 e)) (ec99905_3645_1_918 e)

private theorem ec99905_3645_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_3645_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_488 Bool.false (nat_lit 3) (ec99905_3645_1_935 e)

private theorem ec99905_3645_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_3645_1_585 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_459 ec99905_3645_1_520) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_794 e (ec99905_3645_1_585 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_310 e) ec99905_3645_1_302) ec99905_3645_1_459 ec99905_3645_1_520 (ec99905_3645_1_769 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e)) (ec99905_3645_1_926 e)

private theorem ec99905_3645_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_685 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_508 ec99905_3645_1_685) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_508 ec99905_3645_1_685 Bool.true Bool.false (ec99905_3645_1_936 e)

private theorem ec99905_3645_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_375 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 16) ec99905_3645_1_88 (ec99905_3645_1_631 e) (Nat.add ec99905_3645_1_410 ec99905_3645_1_289) (ec99905_3645_1_445 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_375 e)) ec99905_3645_1_222 (Nat.mul (nat_lit 2) ec99905_3645_1_130) (ec99905_3645_1_647 e ec99905_3645_1_33 (ec99905_3645_1_445 e) (ec99905_3645_1_479 e) (ec99905_3645_1_652 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_651 e) (ec99905_3645_1_375 e) ec99905_3645_1_130 (nat_lit 2) (ec99905_3645_1_650 e (nat_lit 1) (ec99905_3645_1_375 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec99905_3645_1_765 e))) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_3645_1_934 e ec_h0)

private theorem ec99905_3645_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_385 ec99905_3645_1_555) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_791 e (ec99905_3645_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_637 e) ec99905_3645_1_324) ec99905_3645_1_385 ec99905_3645_1_555 (ec99905_3645_1_769 e ec99905_3645_1_87 (ec99905_3645_1_344 e) (ec99905_3645_1_486 e) (ec99905_3645_1_845 e)) (ec99905_3645_1_874 e)

private theorem ec99905_3645_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_331 ec99905_3645_1_353) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_754 e (ec99905_3645_1_596 e) (ec99905_3645_1_569 e) ec99905_3645_1_331 ec99905_3645_1_353 (ec99905_3645_1_747 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)) (ec99905_3645_1_749 e ec99905_3645_1_181 (ec99905_3645_1_569 e) (ec99905_3645_1_709 e) (ec99905_3645_1_818 e)) (ec99905_3645_1_915 e)

private theorem ec99905_3645_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_336 ec99905_3645_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_814 e (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) ec99905_3645_1_336 ec99905_3645_1_264 (ec99905_3645_1_810 e ec99905_3645_1_76 (ec99905_3645_1_671 e) (ec99905_3645_1_740 e) (ec99905_3645_1_849 e)) (ec99905_3645_1_863 e)

private theorem ec99905_3645_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_867 e (ec99905_3645_1_807 e ec99905_3645_1_44 (ec99905_3645_1_636 e) (ec99905_3645_1_714 e) (ec99905_3645_1_856 e))

private theorem ec99905_3645_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) ec99905_3645_1_634 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_499 ec99905_3645_1_634) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_499 ec99905_3645_1_634 Bool.false Bool.true (ec99905_3645_1_943 e)

private theorem ec99905_3645_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_336 ec99905_3645_1_264) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_944 e (ec99905_3645_1_739 e)

private theorem ec99905_3645_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_284 ec99905_3645_1_311) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_945 e (ec99905_3645_1_732 e)

private theorem ec99905_3645_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_456) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_456 Bool.false (nat_lit 1) (ec99905_3645_1_947 e)

private theorem ec99905_3645_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 3)) ec99905_3645_1_462) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_462 Bool.false (nat_lit 3) (ec99905_3645_1_948 e)

private theorem ec99905_3645_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_528 ec99905_3645_1_561) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_893 e ec_h0 (ec99905_3645_1_781 e ec99905_3645_1_553 Bool.false (nat_lit 99) (ec99905_3645_1_792 e (ec99905_3645_1_580 e) (ec99905_3645_1_599 e) ec99905_3645_1_413 ec99905_3645_1_421 (ec99905_3645_1_770 e ec99905_3645_1_219 (ec99905_3645_1_580 e) (ec99905_3645_1_687 e) (ec99905_3645_1_829 e)) (ec99905_3645_1_771 e ec99905_3645_1_239 (ec99905_3645_1_599 e) (ec99905_3645_1_725 e) (ec99905_3645_1_826 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_3645_1_575 e) (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.int_toNat (ec99905_3645_1_560 e)))))

private theorem ec99905_3645_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_778 e (ec99905_3645_1_310 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_103 e) ec99905_3645_1_28) ec99905_3645_1_340 ec99905_3645_1_526 (ec99905_3645_1_769 e (nat_lit 1) (ec99905_3645_1_310 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2525680)) (ec99905_3645_1_855 e)) (ec99905_3645_1_899 e)

private theorem ec99905_3645_1_953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_340 ec99905_3645_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_952 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_3645_1_290 e) (ec99905_3645_1_62 e) Bool.false (nat_lit 5) (nat_lit 1) (ec99905_3645_1_277 e) ((by decide +kernel))).1 (ec99905_3645_1_492 e ec_h0))

private theorem ec99905_3645_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_504 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_481 ec99905_3645_1_504) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_481 ec99905_3645_1_504 Bool.false Bool.false (ec99905_3645_1_950 e)

private theorem ec99905_3645_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.mul (Nat.succ (nat_lit 5119)) ec99905_3645_1_600) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_780 e ec99905_3645_1_600 Bool.false (nat_lit 5119) (ec99905_3645_1_953 e ec_h0)

private theorem ec99905_3645_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_445 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_375 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_38 (nat_lit 1) (ec99905_3645_1_445 e) (ec99905_3645_1_375 e) (ec99905_3645_1_835 e) (ec99905_3645_1_941 e ec_h0)

private theorem ec99905_3645_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_888 e (ec99905_3645_1_865 e)

private theorem ec99905_3645_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_271 ec99905_3645_1_307) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_957 e (ec99905_3645_1_660 e)

private theorem ec99905_3645_1_959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_337 ec99905_3645_1_365) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_914 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 ec99905_3645_1_274 ec99905_3645_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec99905_3645_1_274 ec99905_3645_1_109) ec99905_3645_1_296 ec99905_3645_1_390 (ec99905_3645_1_38 (nat_lit 64) ec99905_3645_1_274 ec99905_3645_1_55 ec99905_3645_1_279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6640) ec99905_3645_1_147 ec99905_3645_1_583 (Nat.add ec99905_3645_1_500 ec99905_3645_1_489) ec99905_3645_1_390 ec99905_3645_1_296 (Nat.add ec99905_3645_1_217 ec99905_3645_1_257) (ec99905_3645_1_169 ec99905_3645_1_73) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 ec99905_3645_1_610 ec99905_3645_1_99 ec99905_3645_1_303 ec99905_3645_1_217 ec99905_3645_1_257 (ec99905_3645_1_607 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759) (ec99905_3645_1_619 ec99905_3645_1_282 ec99905_3645_1_245 (nat_lit 64) (ec99905_3645_1_607 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730))) (ec99905_3645_1_612 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616) (nat_lit 9) ((by decide +kernel)) (ec99905_3645_1_623 ec99905_3645_1_500 ec99905_3645_1_489 Bool.true Bool.true (ec99905_3645_1_623 ec99905_3645_1_261 ec99905_3645_1_401 Bool.false Bool.true (ec99905_3645_1_622 ec99905_3645_1_242 Bool.false (nat_lit 9) (ec99905_3645_1_625 ec99905_3645_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_227 (nat_lit 0) (ec99905_3645_1_612 ec99905_3645_1_1 ec99905_3645_1_99 ec99905_3645_1_192 ec99905_3645_1_759) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_3645_1_610) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_3645_1_99 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_3645_1_622 ec99905_3645_1_382 Bool.true (nat_lit 63) (ec99905_3645_1_624 ec99905_3645_1_300 ec99905_3645_1_96 ec99905_3645_1_252 ec99905_3645_1_229 (ec99905_3645_1_621 ec99905_3645_1_282 ec99905_3645_1_244 (nat_lit 10) (ec99905_3645_1_612 ec99905_3645_1_31 ec99905_3645_1_282 ec99905_3645_1_326 ec99905_3645_1_730)) (ec99905_3645_1_619 ec99905_3645_1_55 ec99905_3645_1_186 (nat_lit 7) ec99905_3645_1_803) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_3645_1_43 ec99905_3645_1_419 (Nat.add ec99905_3645_1_185 ec99905_3645_1_153) ec99905_3645_1_300 ec99905_3645_1_96 (Nat.mul (nat_lit 10) ec99905_3645_1_165) (Nat.mul (nat_lit 7) ec99905_3645_1_81) (ec99905_3645_1_465 ec99905_3645_1_282 ec99905_3645_1_165 (nat_lit 10) (ec99905_3645_1_454 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453)) (ec99905_3645_1_458 ec99905_3645_1_55 ec99905_3645_1_81 (nat_lit 7) (ec99905_3645_1_452 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_3645_1_676)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_3645_1_451 ec99905_3645_1_309 ec99905_3645_1_93 ec99905_3645_1_185 ec99905_3645_1_153 (ec99905_3645_1_458 ec99905_3645_1_282 ec99905_3645_1_144 (nat_lit 100) (ec99905_3645_1_452 ec99905_3645_1_22 ec99905_3645_1_282 ec99905_3645_1_175 ec99905_3645_1_453)) (ec99905_3645_1_465 ec99905_3645_1_55 ec99905_3645_1_85 (nat_lit 70) (ec99905_3645_1_454 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_3645_1_676)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_3645_1_623 ec99905_3645_1_400 ec99905_3645_1_249 Bool.false Bool.true (ec99905_3645_1_622 ec99905_3645_1_383 Bool.false (nat_lit 9) (ec99905_3645_1_625 ec99905_3645_1_104 ec99905_3645_1_296 ec99905_3645_1_221 ec99905_3645_1_259 (ec99905_3645_1_621 ec99905_3645_1_55 ec99905_3645_1_178 (nat_lit 100) (ec99905_3645_1_612 (nat_lit 1) ec99905_3645_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec99905_3645_1_796)) (ec99905_3645_1_607 ec99905_3645_1_73 ec99905_3645_1_296 ec99905_3645_1_496 ec99905_3645_1_616) ec99905_3645_1_694)) (ec99905_3645_1_622 ec99905_3645_1_232 Bool.true (nat_lit 551) (ec99905_3645_1_624 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_3645_1_610) ec99905_3645_1_803 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))))))

private theorem ec99905_3645_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.mul (Nat.succ (nat_lit 1)) ec99905_3645_1_448) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_816 e ec99905_3645_1_448 Bool.false (nat_lit 1) (ec99905_3645_1_958 e)

private theorem ec99905_3645_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 127499)) ec99905_3645_1_507) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_507 Bool.true (nat_lit 127499) (ec99905_3645_1_959 e)

private theorem ec99905_3645_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_511 ec99905_3645_1_710) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_511 ec99905_3645_1_710 Bool.true Bool.true (ec99905_3645_1_961 e)

private theorem ec99905_3645_1_963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_556 ec99905_3645_1_584) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_556 ec99905_3645_1_584 Bool.false Bool.false (ec99905_3645_1_752 e (ec99905_3645_1_434 e) (ec99905_3645_1_445 e) ec99905_3645_1_464 ec99905_3645_1_366 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_3645_1_748 e) (ec99905_3645_1_375 e) ec99905_3645_1_111 ec99905_3645_1_291 ec99905_3645_1_315 (ec99905_3645_1_747 e ec99905_3645_1_34 (ec99905_3645_1_375 e) (ec99905_3645_1_483 e) (ec99905_3645_1_827 e)) (ec99905_3645_1_747 e ec99905_3645_1_82 ec99905_3645_1_111 (ec99905_3645_1_594 e) (ec99905_3645_1_825 e))) (ec99905_3645_1_819 e) (ec99905_3645_1_392 e)) (ec99905_3645_1_929 e)

private theorem ec99905_3645_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_522 ec99905_3645_1_539) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_908 e (ec99905_3645_1_887 e)

private theorem ec99905_3645_1_965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_389 ec99905_3645_1_534) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_389 ec99905_3645_1_534 Bool.true Bool.true (ec99905_3645_1_780 e ec99905_3645_1_364 Bool.true (nat_lit 467829) (ec99905_3645_1_791 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_772 e)) (ec99905_3645_1_854 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_3645_1_928 e)

private theorem ec99905_3645_1_966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_729 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_682 ec99905_3645_1_729) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_784 e ec99905_3645_1_682 ec99905_3645_1_729 Bool.false Bool.true (ec99905_3645_1_964 e)

private theorem ec99905_3645_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_554 ec99905_3645_1_550) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_904 e (ec99905_3645_1_907 e)

private theorem ec99905_3645_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_441 ec99905_3645_1_506) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_937 e (ec99905_3645_1_910 e ec_h0)

private theorem ec99905_3645_1_969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_633) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_633 Bool.true (nat_lit 99) (ec99905_3645_1_968 e ec_h0)

private theorem ec99905_3645_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_659 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_639 ec99905_3645_1_659) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_639 ec99905_3645_1_659 Bool.true Bool.true (ec99905_3645_1_969 e ec_h0)

private theorem ec99905_3645_1_971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_531 ec99905_3645_1_469) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_531 ec99905_3645_1_469 Bool.false Bool.false (ec99905_3645_1_815 e (ec99905_3645_1_317 e) (ec99905_3645_1_502 e) ec99905_3645_1_395 ec99905_3645_1_398 (ec99905_3645_1_810 e ec99905_3645_1_236 (ec99905_3645_1_317 e) (ec99905_3645_1_805 e) (ec99905_3645_1_808 e)) (ec99905_3645_1_812 e (ec99905_3645_1_494 e) ec99905_3645_1_386 (nat_lit 2) (ec99905_3645_1_807 e ec99905_3645_1_233 (ec99905_3645_1_494 e) (ec99905_3645_1_802 e) (ec99905_3645_1_823 e))) (ec99905_3645_1_689 e)) (ec99905_3645_1_960 e)

private theorem ec99905_3645_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_525 ec99905_3645_1_480) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_885 e (ec99905_3645_1_949 e)

private theorem ec99905_3645_1_973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_499 ec99905_3645_1_634) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_946 e (ec99905_3645_1_905 e)

private theorem ec99905_3645_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) ec99905_3645_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_668 ec99905_3645_1_642) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_813 e ec99905_3645_1_668 ec99905_3645_1_642 Bool.false Bool.false (ec99905_3645_1_971 e)

private theorem ec99905_3645_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) ec99905_3645_1_690 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_755 e ec99905_3645_1_688 ec99905_3645_1_690 Bool.true Bool.false (ec99905_3645_1_973 e)

private theorem ec99905_3645_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_559 ec99905_3645_1_615) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_889 e ec_h0 (ec99905_3645_1_955 e ec_h0)

private theorem ec99905_3645_1_977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_582 ec99905_3645_1_641) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_582 ec99905_3645_1_641 Bool.false Bool.true (ec99905_3645_1_780 e ec99905_3645_1_572 Bool.false (nat_lit 5119) (ec99905_3645_1_794 e (ec99905_3645_1_170 e) (ec99905_3645_1_103 e) ec99905_3645_1_449 ec99905_3645_1_404 (ec99905_3645_1_769 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)) (ec99905_3645_1_841 e) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_3645_1_112 e) (ec99905_3645_1_62 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_3645_1_32 e) (ec99905_3645_1_9 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_le (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_108 (ec99905_3645_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_3645_1_108 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_3645_1_108 ec99905_3645_1_55 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_3645_1_30))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_3645_1_30 (ec99905_3645_1_32 e) (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.b_pos (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e))).1)))) (ec99905_3645_1_965 e)

private theorem ec99905_3645_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_436 ec99905_3645_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_897 e (ec99905_3645_1_956 e ec_h0)

private theorem ec99905_3645_1_979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_661) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_781 e ec99905_3645_1_661 Bool.false (nat_lit 99) (ec99905_3645_1_978 e ec_h0)

private theorem ec99905_3645_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_705 ec99905_3645_1_716) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_705 ec99905_3645_1_716 Bool.true Bool.false (ec99905_3645_1_977 e)

private theorem ec99905_3645_1_981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_581 ec99905_3645_1_686) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_581 ec99905_3645_1_686 Bool.false Bool.false (ec99905_3645_1_780 e ec99905_3645_1_571 Bool.false (nat_lit 5119) (ec99905_3645_1_785 e ec99905_3645_1_263 ec99905_3645_1_296 ec99905_3645_1_442 ec99905_3645_1_418 (ec99905_3645_1_769 e ec99905_3645_1_255 ec99905_3645_1_263 (ec99905_3645_1_733 e) (ec99905_3645_1_824 e)) (ec99905_3645_1_775 e ec99905_3645_1_230 ec99905_3645_1_296 (ec99905_3645_1_683 e) (ec99905_3645_1_833 e)) ec99905_3645_1_278)) (ec99905_3645_1_967 e)

private theorem ec99905_3645_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_362 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_665 ec99905_3645_1_362) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_665 ec99905_3645_1_362 Bool.false Bool.true (ec99905_3645_1_979 e ec_h0)

private theorem ec99905_3645_1_983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_508 ec99905_3645_1_685) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_940 e (ec99905_3645_1_951 e ec_h0)

private theorem ec99905_3645_1_984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_481 ec99905_3645_1_504) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_954 e (ec99905_3645_1_938 e)

private theorem ec99905_3645_1_985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_665 ec99905_3645_1_362) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_982 e ec_h0 (ec99905_3645_1_781 e ec99905_3645_1_339 Bool.true (nat_lit 2351959869397967831039789) (ec99905_3645_1_783 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_3645_1_55 (nat_lit 0) ec99905_3645_1_316 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_774 e)) (ec99905_3645_1_852 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_3645_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_708 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_684 ec99905_3645_1_708) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_684 ec99905_3645_1_708 Bool.true Bool.true (ec99905_3645_1_985 e ec_h0)

private theorem ec99905_3645_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_546 ec99905_3645_1_692) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_930 e (ec99905_3645_1_976 e ec_h0)

private theorem ec99905_3645_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_745 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_724 ec99905_3645_1_745) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_782 e ec99905_3645_1_724 ec99905_3645_1_745 Bool.false Bool.true (ec99905_3645_1_987 e ec_h0)

private theorem ec99905_3645_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_748 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_975 e (ec99905_3645_1_963 e)

private theorem ec99905_3645_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 32) ec99905_3645_1_238 (ec99905_3645_1_743 e) (Nat.add ec99905_3645_1_688 ec99905_3645_1_690) (ec99905_3645_1_596 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_3645_1_445 e)) (ec99905_3645_1_246 ec99905_3645_1_135) (Nat.mul (nat_lit 2) ec99905_3645_1_368) (ec99905_3645_1_749 e ec99905_3645_1_135 (ec99905_3645_1_596 e) (ec99905_3645_1_643 e) (ec99905_3645_1_822 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_3645_1_748 e) (ec99905_3645_1_445 e) ec99905_3645_1_368 (nat_lit 2) (ec99905_3645_1_747 e ec99905_3645_1_224 (ec99905_3645_1_445 e) (ec99905_3645_1_734 e) (ec99905_3645_1_750 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_3645_1_989 e)

private theorem ec99905_3645_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_705 ec99905_3645_1_716) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_980 e (ec99905_3645_1_981 e)

private theorem ec99905_3645_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_809 e) (Nat.add ec99905_3645_1_668 ec99905_3645_1_642) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_974 e (ec99905_3645_1_984 e)

private theorem ec99905_3645_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) ec99905_3645_1_800 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_772 e) (Nat.add ec99905_3645_1_760 ec99905_3645_1_800) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_782 e ec99905_3645_1_760 ec99905_3645_1_800 Bool.true Bool.true (ec99905_3645_1_991 e)

private theorem ec99905_3645_1_994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_3645_1_596 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_3645_1_445 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_923 e (ec99905_3645_1_990 e)

private theorem ec99905_3645_1_995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_684 ec99905_3645_1_708) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_986 e ec_h0 (ec99905_3645_1_983 e ec_h0)

private theorem ec99905_3645_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) ec99905_3645_1_757 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_784 e ec99905_3645_1_742 ec99905_3645_1_757 Bool.true Bool.true (ec99905_3645_1_995 e ec_h0)

private theorem ec99905_3645_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_423 ec99905_3645_1_529) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_919 e (ec99905_3645_1_994 e)

private theorem ec99905_3645_1_998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.mul (Nat.succ (nat_lit 99)) ec99905_3645_1_644) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_3645_1_781 e ec99905_3645_1_644 Bool.true (nat_lit 99) (ec99905_3645_1_997 e)

private theorem ec99905_3645_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_639 ec99905_3645_1_659) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_970 e ec_h0 (ec99905_3645_1_998 e)

private theorem ec99905_3645_1_1000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_511 ec99905_3645_1_710) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_962 e (ec99905_3645_1_999 e ec_h0)

private theorem ec99905_3645_1_1001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_682 ec99905_3645_1_729) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_966 e (ec99905_3645_1_1000 e ec_h0)

private theorem ec99905_3645_1_1002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_3645_1_774 e) (Nat.add ec99905_3645_1_742 ec99905_3645_1_757) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_996 e ec_h0 (ec99905_3645_1_1001 e ec_h0)

private theorem ec99905_3645_1_1003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (ec99905_3645_1_580 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec99905_3645_1_290 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_3645_1_883 e (ec99905_3645_1_1002 e ec_h0)

private theorem ec99905_3645_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_497 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_3645_1_669 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_3645_1_497 e) (ec99905_3645_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_3645_1_669 e) (ec99905_3645_1_497 e) h) (ec99905_3645_1_495 e).1

private theorem ec99905_3645_1_1005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_715 e) (Nat.add ec99905_3645_1_132 ec99905_3645_1_272) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_635 e) (nat_lit 0) ec99905_3645_1_146 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_3645_1_718 e)) (ec99905_3645_1_721 e ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_718 e) ec99905_3645_1_132 ec99905_3645_1_272 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_3645_1_718 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_672 e) (nat_lit 0) ec99905_3645_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_718 e)) (ec99905_3645_1_719 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_503 e) (ec99905_3645_1_671 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_494 e) (ec99905_3645_1_503 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_3645_1_42 (ec99905_3645_1_592 e) (Nat.add ec99905_3645_1_188 ec99905_3645_1_267) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_494 e) (nat_lit 0) ec99905_3645_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_3645_1_603 e)) (ec99905_3645_1_601 e (nat_lit 1) (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_728 e)) (nat_lit 1) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_3645_1_603 e) ec99905_3645_1_188 ec99905_3645_1_267 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_3645_1_603 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_3645_1_317 e) (nat_lit 0) ec99905_3645_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_3645_1_603 e)) (ec99905_3645_1_602 e ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)) ((ec99905_3645_1_247 e).1 (ec99905_3645_1_29 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_3645_1_603 e) (ec99905_3645_1_317 e) (ec99905_3645_1_502 e) ec99905_3645_1_146 ec99905_3645_1_124 (ec99905_3645_1_601 e ec99905_3645_1_16 (ec99905_3645_1_317 e) (ec99905_3645_1_509 e) (ec99905_3645_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_603 e) (ec99905_3645_1_494 e) ec99905_3645_1_67 (nat_lit 2) (ec99905_3645_1_602 e (nat_lit 1) (ec99905_3645_1_494 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_728 e))) (ec99905_3645_1_689 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_3645_1_503 e) (ec99905_3645_1_494 e) (ec99905_3645_1_498 e))) (ec99905_3645_1_1004 e h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_3645_1_671 e) (ec99905_3645_1_672 e) (ec99905_3645_1_739 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_3645_1_718 e) (ec99905_3645_1_672 e) (ec99905_3645_1_640 e) ec99905_3645_1_86 ec99905_3645_1_182 (ec99905_3645_1_721 e (nat_lit 1) (ec99905_3645_1_672 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_3645_1_804 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_3645_1_718 e) (ec99905_3645_1_635 e) ec99905_3645_1_137 (nat_lit 2) (ec99905_3645_1_719 e ec99905_3645_1_16 (ec99905_3645_1_635 e) (ec99905_3645_1_674 e) (ec99905_3645_1_720 e))) (ec99905_3645_1_660 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_3645_1_635 e) (ec99905_3645_1_636 e) (ec99905_3645_1_732 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_3645_1_636 e) (ec99905_3645_1_629 e) (ec99905_3645_1_597 e))

private theorem ec99905_3645_1_1006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 2525680) ec99905_3645_1_321 (ec99905_3645_1_766 e) (Nat.add ec99905_3645_1_760 ec99905_3645_1_800) (ec99905_3645_1_993 e (ec99905_3645_1_988 e ec_h0 (ec99905_3645_1_782 e ec99905_3645_1_681 ec99905_3645_1_712 Bool.false Bool.true (ec99905_3645_1_780 e ec99905_3645_1_680 Bool.false (nat_lit 5119) (ec99905_3645_1_778 e (ec99905_3645_1_637 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_3645_1_170 e) (ec99905_3645_1_585 e)) ec99905_3645_1_439 ec99905_3645_1_598 (ec99905_3645_1_769 e ec99905_3645_1_240 (ec99905_3645_1_637 e) (ec99905_3645_1_696 e) (ec99905_3645_1_828 e)) (ec99905_3645_1_788 e (ec99905_3645_1_170 e) (ec99905_3645_1_585 e) ec99905_3645_1_447 ec99905_3645_1_461 (ec99905_3645_1_775 e ec99905_3645_1_265 (ec99905_3645_1_170 e) (ec99905_3645_1_738 e) (ec99905_3645_1_820 e)) (ec99905_3645_1_775 e ec99905_3645_1_285 (ec99905_3645_1_585 e) (ec99905_3645_1_746 e) (ec99905_3645_1_773 e))) ((ec99905_3645_1_618 e).2.2.2.2.2.1 (ec99905_3645_1_1005 e h)))) (ec99905_3645_1_782 e ec99905_3645_1_664 ec99905_3645_1_663 Bool.true Bool.false (ec99905_3645_1_780 e ec99905_3645_1_656 Bool.true (nat_lit 5119) (ec99905_3645_1_942 e (ec99905_3645_1_46 (nat_lit 2) (ec99905_3645_1_317 e) (ec99905_3645_1_629 e) ((ec99905_3645_1_250 e).1 (ec99905_3645_1_492 e ec_h0)) (ec99905_3645_1_873 e (ec99905_3645_1_813 e ec99905_3645_1_695 ec99905_3645_1_711 Bool.true Bool.false (ec99905_3645_1_813 e ec99905_3645_1_510 ec99905_3645_1_666 Bool.true Bool.false (ec99905_3645_1_816 e ec99905_3645_1_505 Bool.true (nat_lit 1) (ec99905_3645_1_911 e (ec99905_3645_1_1004 e h))) (ec99905_3645_1_972 e)) (ec99905_3645_1_992 e)))))) (ec99905_3645_1_780 e ec99905_3645_1_657 Bool.false (nat_lit 5119) (ec99905_3645_1_939 e (ec99905_3645_1_38 (nat_lit 8) (ec99905_3645_1_580 e) (ec99905_3645_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_3645_1_580 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_3645_1_580 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_3645_1_629 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_3645_1_618 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_3645_1_32 e)).1) (ec99905_3645_1_1005 e h))) (ec99905_3645_1_1003 e ec_h0)))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma guess_size :
    (Fintype.card e.Guess : ℝ) ≤ exp ((e.s:ℝ)^3 / 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Int.card_Icc]
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_3645_1_669 e) (ec99905_3645_1_497 e)) (ec99905_3645_1_1006 e ec_h0)))

lemma format_sector_s841_oai :
    (Fintype.card e.Sector : ℝ) ≤ exp ((e.s:ℝ)^3) *
      Fintype.card e.Idle * (e.k:ℝ)^Fintype.card e.B := by
  rw [Fintype.card_congr e.sectorEquiv, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  have aux : (e.deg:ℝ)^Fintype.card e.B ≤ _ :=
    le_trans (by gcongr; simp)
      (e.format_aux_s841 (Fintype.card e.B) (by have := e.valid.b_le; omega))
  push_cast
  refine le_trans (mul_le_mul aux (mul_le_mul_of_nonneg_left e.guess_size (by positivity))
    (by positivity) (by positivity)) ?_
  nth_rw 3 [show (e.s:ℝ)^3 = (e.s:ℝ)^3/2 + (e.s:ℝ)^3/2 by ring]
  rw [Real.exp_add]
  exact le_of_eq (by ring)

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_s841_oai
