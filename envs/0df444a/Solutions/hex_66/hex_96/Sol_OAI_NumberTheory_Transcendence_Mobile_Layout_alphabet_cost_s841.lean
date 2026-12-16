-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:08:41.10323+00:00
-- url     : https://prove2.me/submissions/b4ddd2e9-34c2-47e3-a3d0-930c9da5d828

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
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
import Theorems.hex_91.hex_28.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_48.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard_s841
import Theorems.hex_b7.hex_a4.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2176_s841
import Theorems.hex_3e.hex_a6.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2212_s841
import Theorems.hex_0e.hex_8e.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2214_s841
import Theorems.hex_dc.hex_4e.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_10398_1_2221_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841
import Theorems.hex_9c.hex_44.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_recipe_length_s841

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

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]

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

section
variable (P : Prop) (a b : ℝ)

theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
theorem revEq' (f : P → a = b) (x : a < b) (p : P) : False := x.ne (f p)
end

end

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)

lemma card_tile (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10398_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10398_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).1

private theorem ec99905_10398_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).2

private theorem ec99905_10398_1_48 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec99905_10398_1_49 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_44 e ec_h0).2.2

private theorem ec99905_10398_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec99905_10398_1_48 (nat_lit 0)

private theorem ec99905_10398_1_122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (@LT.lt Real Real.instLT (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_133 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_10398_1_86 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_10398_1_86 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_86

private theorem ec99905_10398_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_178 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_184 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_143 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_143 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_209 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_10398_1_146 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_10398_1_146 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_10398_1_146

private theorem ec99905_10398_1_216 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_217 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec99905_10398_1_109 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_224 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec99905_10398_1_109), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 s ec99905_10398_1_109 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 12) ec99905_10398_1_109

private theorem ec99905_10398_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec99905_10398_1_56 (ec99905_10398_1_61 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec99905_10398_1_56) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_10398_1_56 (ec99905_10398_1_61 e)

private theorem ec99905_10398_1_295 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_10398_1_296 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 6) (nat_lit 1) (nat_lit 2) (nat_lit 3) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_10398_1_304 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 3) (nat_lit 256) (nat_lit 405) (nat_lit 406) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_367 e ec_h0).2

private theorem ec99905_10398_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_81 ((by decide +kernel))).2

private theorem ec99905_10398_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_62 ((by decide +kernel))).2

private theorem ec99905_10398_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_370 e).2.1

private theorem ec99905_10398_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_369 e).2.1

private theorem ec99905_10398_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_143 e) ec99905_10398_1_72 ((by decide +kernel))).2

private theorem ec99905_10398_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_143 e) ec99905_10398_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_390 e).2.1

private theorem ec99905_10398_1_414 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_10398_1_392

private theorem ec99905_10398_1_417 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392 :=
  ec99905_10398_1_414.2

private theorem ec99905_10398_1_418 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392) :=
  ec99905_10398_1_414.1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_71)

private theorem ec99905_10398_1_449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec99905_10398_1_377 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec99905_10398_1_377 e)) (@Nat.cast Real Real.instNatCast ec99905_10398_1_52)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_10398_1_377 e) ec99905_10398_1_52

private theorem ec99905_10398_1_468 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_159) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 4) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_159 ec99905_10398_1_86 Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_52)

private theorem ec99905_10398_1_472 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_10398_1_464 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_10398_1_464 e)

private theorem ec99905_10398_1_475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_464 e))) (ec99905_10398_1_464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_472 e).2

private theorem ec99905_10398_1_506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_10398_1_169 (ec99905_10398_1_143 e)) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_169 (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_56)

private theorem ec99905_10398_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_481 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_481 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_561 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_544 e)

private theorem ec99905_10398_1_565 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_392 ec99905_10398_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_10398_1_566 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_396 ec99905_10398_1_86 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5))

private theorem ec99905_10398_1_568 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_55 ec99905_10398_1_471 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_580 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_583 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_55 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471

private theorem ec99905_10398_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_481 e) (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_604 e)

private theorem ec99905_10398_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_645 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_10398_1_645 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_645 e)

private theorem ec99905_10398_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_659 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_659 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_659 e)

private theorem ec99905_10398_1_754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_481 e) → @LE.le Real Real.instLE (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_481 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_481 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_410 (ec99905_10398_1_88 e) ec99905_10398_1_418 (ec99905_10398_1_43 e ec_h0)

private theorem ec99905_10398_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_410 (ec99905_10398_1_88 e) (ec99905_10398_1_43 e ec_h0) ec99905_10398_1_418

private theorem ec99905_10398_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_592 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_592 e) ec99905_10398_1_396

private theorem ec99905_10398_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_756 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_756 e)

private theorem ec99905_10398_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_10398_1_466 e) (ec99905_10398_1_91 e) (ec99905_10398_1_44 e ec_h0).1 (ec99905_10398_1_472 e).1

private theorem ec99905_10398_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_452 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 6) (ec99905_10398_1_143 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_452 e) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 0) (ec99905_10398_1_506 e)

private theorem ec99905_10398_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_118 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_868 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_868 e)

private theorem ec99905_10398_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_118 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_118 (ec99905_10398_1_808 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e)

private theorem ec99905_10398_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_873 e)

private theorem ec99905_10398_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (ec99905_10398_1_143 e) ec99905_10398_1_596 (ec99905_10398_1_367 e ec_h0).1

private theorem ec99905_10398_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_748 e) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_748 e) ec99905_10398_1_396) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_748 e) ec99905_10398_1_396

private theorem ec99905_10398_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_369 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_62) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_370 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_592 e) (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_396 (ec99905_10398_1_88 e) Bool.false (nat_lit 5) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5)))

private theorem ec99905_10398_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_10398_1_512 e) (ec99905_10398_1_464 e) (ec99905_10398_1_475 e)

private theorem ec99905_10398_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_952 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_952 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_952 e)

private theorem ec99905_10398_1_955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_952 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_952 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_952 e)

private theorem ec99905_10398_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_983 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_983 e)

private theorem ec99905_10398_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_109 (ec99905_10398_1_942 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_942 e)

private theorem ec99905_10398_1_998 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_248 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568

private theorem ec99905_10398_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_109 (ec99905_10398_1_957 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_224 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_201 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_184 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_216 (ec99905_10398_1_957 e)

private theorem ec99905_10398_1_1010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1000 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1000 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1000 e)

private theorem ec99905_10398_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_1013 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_10398_1_1013 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_1013 e)

private theorem ec99905_10398_1_1022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec99905_10398_1_1013 e)) (ec99905_10398_1_1013 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_10398_1_1013 e)

private theorem ec99905_10398_1_1044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_10398_1_61 e) (ec99905_10398_1_23 e) (ec99905_10398_1_49 e ec_h0).2) (ec99905_10398_1_908 e ec_h0)

private theorem ec99905_10398_1_1072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_10398_1_1068 e) b → False) → @LT.lt Real Real.instLT b (ec99905_10398_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_10398_1_1068 e)

private theorem ec99905_10398_1_1095 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_1068 e)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec99905_10398_1_1068 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 6) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_1068 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 6) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_60 (nat_lit 6) (ec99905_10398_1_1068 e)

private theorem ec99905_10398_1_1147 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_452 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 6) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_10398_1_452 e) (ec99905_10398_1_143 e) Bool.false (nat_lit 6) (nat_lit 1) (ec99905_10398_1_506 e) ((by decide +kernel))).1 (ec99905_10398_1_908 e ec_h0)

private theorem ec99905_10398_1_1162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1063 e) (ec99905_10398_1_544 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_544 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1063 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_10398_1_1063 e) (ec99905_10398_1_544 e)).2.2.1

private theorem ec99905_10398_1_1179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_1176 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_1176 e)

private theorem ec99905_10398_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1187 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_1187 e) → @LE.le Real Real.instLE (ec99905_10398_1_1187 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_1187 e) ec99905_10398_1_52 ((by decide +kernel))).2.2

private theorem ec99905_10398_1_1224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_1187 e) ec99905_10398_1_52)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1187 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_1223 e).1

private theorem ec99905_10398_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).1 (ec99905_10398_1_908 e ec_h0) (ec99905_10398_1_915 e ec_h0)

private theorem ec99905_10398_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)

private theorem ec99905_10398_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_78 (ec99905_10398_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_893 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e)

private theorem ec99905_10398_1_1267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_359 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 92) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 92) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 92) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_359 (ec99905_10398_1_1249 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)

private theorem ec99905_10398_1_1273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1272 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1272 e)

private theorem ec99905_10398_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_10398_1_1268 e))) (ec99905_10398_1_1268 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_10398_1_1268 e)).2

private theorem ec99905_10398_1_1285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_102 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_102 (ec99905_10398_1_1258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6549405704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6549405704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6549405704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_102 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e)

private theorem ec99905_10398_1_1290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1283 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1283 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1283 e)

private theorem ec99905_10398_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_10398_1_1248 e ec_h0)

private theorem ec99905_10398_1_1321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_63 (ec99905_10398_1_827 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)

private theorem ec99905_10398_1_1325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_63 (ec99905_10398_1_851 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)

private theorem ec99905_10398_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_10398_1_146 (ec99905_10398_1_137 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_209 ec99905_10398_1_433 (ec99905_10398_1_137 e) (ec99905_10398_1_209 ec99905_10398_1_392 ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_392 ec99905_10398_1_146 ec99905_10398_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_433 ec99905_10398_1_392 ec99905_10398_1_417)) (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) ec99905_10398_1_15 ec99905_10398_1_257 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_893 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)

private theorem ec99905_10398_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_105 (ec99905_10398_1_1394 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_105 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6553862148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6553862148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6553862148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)

private theorem ec99905_10398_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1397 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1397 e)

private theorem ec99905_10398_1_1405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1397 e)

private theorem ec99905_10398_1_1410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) ec99905_10398_1_86 ec99905_10398_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1397 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_86) (Nat.mul n ec99905_10398_1_183) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1397 e) ec99905_10398_1_86 ec99905_10398_1_183

private theorem ec99905_10398_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_111 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400020) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400020) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400020) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_111 (ec99905_10398_1_1408 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e)

private theorem ec99905_10398_1_1417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1415 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1415 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1415 e)

private theorem ec99905_10398_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_942 e) ec99905_10398_1_19 (ec99905_10398_1_579 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_996 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)

private theorem ec99905_10398_1_1426 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec99905_10398_1_109 (ec99905_10398_1_957 e) ec99905_10398_1_19 (ec99905_10398_1_639 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1009 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)

private theorem ec99905_10398_1_1442 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1184 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1182 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_1184 e) (ec99905_10398_1_1182 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec99905_10398_1_1060 e) (ec99905_10398_1_544 e))

private theorem ec99905_10398_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_322 (ec99905_10398_1_1183 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e)

private theorem ec99905_10398_1_1462 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_64 ec99905_10398_1_470 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1288 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)

private theorem ec99905_10398_1_1488 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) ec99905_10398_1_12 ec99905_10398_1_264 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1288 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)

private theorem ec99905_10398_1_1496 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_270 (ec99905_10398_1_1096 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)

private theorem ec99905_10398_1_1500 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_53 (ec99905_10398_1_1235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1402 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e)

private theorem ec99905_10398_1_1504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_54 (ec99905_10398_1_1263 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1414 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e)

private theorem ec99905_10398_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_179 (ec99905_10398_1_1035 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e)

private theorem ec99905_10398_1_1522 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264670000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264670000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264670000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_669 (ec99905_10398_1_1517 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)

private theorem ec99905_10398_1_1527 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1528 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1529 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1530 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1531 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1532 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1533 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1534 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1535 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1525 e)

private theorem ec99905_10398_1_1536 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_233 e) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_233 e)

private theorem ec99905_10398_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_665 (ec99905_10398_1_1520 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 259498800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 259498800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 259498800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)

private theorem ec99905_10398_1_1543 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1544 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1545 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1546 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1548 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1538 e)

private theorem ec99905_10398_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_429 ec99905_10398_1_702 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_429) (Nat.mul n ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_429 ec99905_10398_1_702

private theorem ec99905_10398_1_1555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_429 ec99905_10398_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_10398_1_429) (Nat.mul n ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_429 ec99905_10398_1_699

private theorem ec99905_10398_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_128 (ec99905_10398_1_968 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)

private theorem ec99905_10398_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) ec99905_10398_1_13 ec99905_10398_1_290 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1402 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)

private theorem ec99905_10398_1_1560 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) ec99905_10398_1_0 ec99905_10398_1_240 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1414 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)

private theorem ec99905_10398_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_79 (ec99905_10398_1_650 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)

private theorem ec99905_10398_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_654 (ec99905_10398_1_1563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_105 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1400 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148)) (ec99905_10398_1_1557 e)

private theorem ec99905_10398_1_1585 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1192 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1185 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_1192 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_10398_1_1188 e) (ec99905_10398_1_1192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1442 e))) (ec99905_10398_1_1162 e))

private theorem ec99905_10398_1_1587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) (ec99905_10398_1_452 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 ec99905_10398_1_24) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1269 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e)

private theorem ec99905_10398_1_1588 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) ec99905_10398_1_24 ec99905_10398_1_249 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1270 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e)

private theorem ec99905_10398_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_359 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1269 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) (ec99905_10398_1_1588 e)

private theorem ec99905_10398_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_464 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_171 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_60 (nat_lit 0) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) (ec99905_10398_1_916 e ec_h0) (ec99905_10398_1_178 (ec99905_10398_1_942 e) (Nat.add ec99905_10398_1_432 ec99905_10398_1_437) (ec99905_10398_1_464 e) (ec99905_10398_1_171 e) ec99905_10398_1_242 ec99905_10398_1_316 (ec99905_10398_1_990 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_992 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_994 e) ec99905_10398_1_432 ec99905_10398_1_437 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_994 e) (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) ec99905_10398_1_236 ec99905_10398_1_204 (ec99905_10398_1_992 e ec99905_10398_1_19 (ec99905_10398_1_464 e) (ec99905_10398_1_579 e) (ec99905_10398_1_1321 e)) (ec99905_10398_1_990 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_475 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_994 e) (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) ec99905_10398_1_211 ec99905_10398_1_331 (ec99905_10398_1_992 e (nat_lit 1) (ec99905_10398_1_512 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1422 e)) (ec99905_10398_1_990 e ec99905_10398_1_63 (ec99905_10398_1_171 e) (ec99905_10398_1_827 e) (ec99905_10398_1_993 e)) (ec99905_10398_1_837 e ec_h0))))

private theorem ec99905_10398_1_1608 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_653) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e)

private theorem ec99905_10398_1_1609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_653 (ec99905_10398_1_1512 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e)

private theorem ec99905_10398_1_1610 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_137 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_649) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e)

private theorem ec99905_10398_1_1611 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_649 (ec99905_10398_1_1515 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e)

private theorem ec99905_10398_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_217 (ec99905_10398_1_957 e) ec99905_10398_1_879 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_591 e) (nat_lit 0) ec99905_10398_1_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1000 e)) (ec99905_10398_1_1004 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1011 e ec99905_10398_1_336 ec99905_10398_1_758 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_412 e) (nat_lit 0) ec99905_10398_1_242 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_377 e)).1) (ec99905_10398_1_1011 e ec99905_10398_1_346 ec99905_10398_1_614 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1000 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) ec99905_10398_1_331 (ec99905_10398_1_1010 e) (ec99905_10398_1_1008 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 20) ec99905_10398_1_55 ec99905_10398_1_471 (Nat.add ec99905_10398_1_300 ec99905_10398_1_391) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_159 (nat_lit 0) (ec99905_10398_1_94 ec99905_10398_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 ec99905_10398_1_575) (ec99905_10398_1_580 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 ec99905_10398_1_575 ec99905_10398_1_300 ec99905_10398_1_391 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 ec99905_10398_1_575 ec99905_10398_1_185 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_10398_1_575 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 ec99905_10398_1_575) (ec99905_10398_1_583 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 ec99905_10398_1_575 ec99905_10398_1_134 ec99905_10398_1_159 ec99905_10398_1_222 ec99905_10398_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_10398_1_575 ec99905_10398_1_86 ec99905_10398_1_98 (nat_lit 4) (ec99905_10398_1_580 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec99905_10398_1_998)) (ec99905_10398_1_583 ec99905_10398_1_36 ec99905_10398_1_159 ec99905_10398_1_248 ec99905_10398_1_568) ec99905_10398_1_468)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1000 e) (ec99905_10398_1_560 e) (ec99905_10398_1_591 e) ec99905_10398_1_499 ec99905_10398_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1000 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_236 ec99905_10398_1_316 (ec99905_10398_1_1004 e ec99905_10398_1_19 (ec99905_10398_1_412 e) (ec99905_10398_1_639 e) (ec99905_10398_1_1325 e)) (ec99905_10398_1_1004 e ec99905_10398_1_63 ec99905_10398_1_159 (ec99905_10398_1_851 e) (ec99905_10398_1_999 e))) (ec99905_10398_1_1008 e (nat_lit 1) (ec99905_10398_1_591 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec99905_10398_1_1426 e)) (ec99905_10398_1_449 e))))

private theorem ec99905_10398_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1068 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_s841 Bool.false (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)).2 ((ec99905_10398_1_561 e).2 (ec99905_10398_1_1612 e))

private theorem ec99905_10398_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_641 (ec99905_10398_1_1562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_635 (ec99905_10398_1_1510 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e)

private theorem ec99905_10398_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_637 (ec99905_10398_1_1511 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e)

private theorem ec99905_10398_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_611 (ec99905_10398_1_1558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e)

private theorem ec99905_10398_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_619 (ec99905_10398_1_1501 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e)

private theorem ec99905_10398_1_1621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_622 (ec99905_10398_1_1502 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e)

private theorem ec99905_10398_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e))) (Nat.mul (nat_lit 64) ec99905_10398_1_947) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1573 e (ec99905_10398_1_799 e) ec99905_10398_1_947 (nat_lit 64) (ec99905_10398_1_1566 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e))

private theorem ec99905_10398_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_10398_1_1200 e)) (Nat.mul (nat_lit 4) ec99905_10398_1_962) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e (ec99905_10398_1_1200 e) ec99905_10398_1_962 (nat_lit 4) (ec99905_10398_1_1524 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e))

private theorem ec99905_10398_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec99905_10398_1_1200 e)) (Nat.mul (nat_lit 4) ec99905_10398_1_963) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e (ec99905_10398_1_1200 e) ec99905_10398_1_963 (nat_lit 4) (ec99905_10398_1_1539 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e))

private theorem ec99905_10398_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1191 e) ec99905_10398_1_780 → @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) ec99905_10398_1_964 ec99905_10398_1_780 (ec99905_10398_1_1522 e ec99905_10398_1_619 (ec99905_10398_1_1200 e) (ec99905_10398_1_1501 e) (ec99905_10398_1_1616 e))

private theorem ec99905_10398_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_435 ec99905_10398_1_1052) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1275 e ec99905_10398_1_435 ec99905_10398_1_1052 Bool.true Bool.false (ec99905_10398_1_1273 e ec99905_10398_1_405 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1272 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_381 (ec99905_10398_1_1280 e) (ec99905_10398_1_1589 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_10398_1_1275 e ec99905_10398_1_922 ec99905_10398_1_539 Bool.false Bool.false (ec99905_10398_1_1273 e ec99905_10398_1_904 Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1272 e) ec99905_10398_1_351 (ec99905_10398_1_143 e) ec99905_10398_1_664 ec99905_10398_1_487 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1272 e) ec99905_10398_1_172 ec99905_10398_1_86 ec99905_10398_1_442 ec99905_10398_1_374 (ec99905_10398_1_1267 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)) (ec99905_10398_1_1267 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 92)) (ec99905_10398_1_1588 e))) (ec99905_10398_1_1269 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e)) (ec99905_10398_1_368 e ec_h0))) (ec99905_10398_1_1273 e ec99905_10398_1_492 Bool.false (nat_lit 5) (ec99905_10398_1_1277 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (nat_lit 0) ec99905_10398_1_438 (ec99905_10398_1_1280 e) (ec99905_10398_1_1269 e ec99905_10398_1_128 ec99905_10398_1_172 (ec99905_10398_1_968 e) (ec99905_10398_1_1508 e)) ec99905_10398_1_436)))

private theorem ec99905_10398_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1191 e) ec99905_10398_1_765 → @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) ec99905_10398_1_965 ec99905_10398_1_765 (ec99905_10398_1_1540 e ec99905_10398_1_622 (ec99905_10398_1_1200 e) (ec99905_10398_1_1502 e) (ec99905_10398_1_1617 e))

private theorem ec99905_10398_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_597 (ec99905_10398_1_1491 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_597) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_597) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_597 (ec99905_10398_1_1241 e) (ec99905_10398_1_1491 e) (ec99905_10398_1_1620 e)

private theorem ec99905_10398_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) ec99905_10398_1_1318 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1275 e ec99905_10398_1_1119 ec99905_10398_1_1318 Bool.true Bool.false (ec99905_10398_1_1637 e ec_h0)

private theorem ec99905_10398_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_599 (ec99905_10398_1_1494 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_599) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1241 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_599) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_599 (ec99905_10398_1_1241 e) (ec99905_10398_1_1494 e) (ec99905_10398_1_1621 e)

private theorem ec99905_10398_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_819 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_819 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_598) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_598 (ec99905_10398_1_1554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1207 e) ec99905_10398_1_971 → @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_948 ec99905_10398_1_971 (ec99905_10398_1_1645 e)

private theorem ec99905_10398_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1207 e) ec99905_10398_1_973 → @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_949 ec99905_10398_1_973 (ec99905_10398_1_1649 e)

private theorem ec99905_10398_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_491 e) (ec99905_10398_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_997 ec99905_10398_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_997 ec99905_10398_1_974 (ec99905_10398_1_1531 e (ec99905_10398_1_137 e) ec99905_10398_1_981 (nat_lit 1000) (ec99905_10398_1_1522 e ec99905_10398_1_653 (ec99905_10398_1_137 e) (ec99905_10398_1_1512 e) (ec99905_10398_1_1526 e))) (ec99905_10398_1_1524 e ec99905_10398_1_635 (ec99905_10398_1_491 e) (ec99905_10398_1_1510 e) (ec99905_10398_1_1609 e))

private theorem ec99905_10398_1_1663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_997 ec99905_10398_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1662 e (ec99905_10398_1_384 e)

private theorem ec99905_10398_1_1664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_569 (ec99905_10398_1_1483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_569) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_569 (ec99905_10398_1_502 e) (ec99905_10398_1_1483 e) (ec99905_10398_1_1643 e)

private theorem ec99905_10398_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_772 e) ec99905_10398_1_1019 → @Eq Real (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) ec99905_10398_1_935 ec99905_10398_1_1019 (ec99905_10398_1_1651 e)

private theorem ec99905_10398_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_491 e) (ec99905_10398_1_235 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_995 ec99905_10398_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_995 ec99905_10398_1_969 (ec99905_10398_1_1551 e (ec99905_10398_1_137 e) ec99905_10398_1_980 (nat_lit 1000) (ec99905_10398_1_1540 e ec99905_10398_1_649 (ec99905_10398_1_137 e) (ec99905_10398_1_1515 e) (ec99905_10398_1_1541 e))) (ec99905_10398_1_1539 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e))

private theorem ec99905_10398_1_1669 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_995 ec99905_10398_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1668 e (ec99905_10398_1_384 e)

private theorem ec99905_10398_1_1670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_502 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_576 (ec99905_10398_1_1486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_502 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_576) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_576 (ec99905_10398_1_502 e) (ec99905_10398_1_1486 e) (ec99905_10398_1_1647 e)

private theorem ec99905_10398_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1131 ec99905_10398_1_1043) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1275 e ec99905_10398_1_1131 ec99905_10398_1_1043 Bool.false Bool.false (ec99905_10398_1_1275 e ec99905_10398_1_972 ec99905_10398_1_731 Bool.false Bool.false (ec99905_10398_1_1278 e (ec99905_10398_1_591 e) (ec99905_10398_1_560 e) ec99905_10398_1_428 ec99905_10398_1_814 (ec99905_10398_1_1267 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1272 e) (ec99905_10398_1_412 e) ec99905_10398_1_159 ec99905_10398_1_521 ec99905_10398_1_553 (ec99905_10398_1_1269 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)) (ec99905_10398_1_1269 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e))) (ec99905_10398_1_449 e)) (ec99905_10398_1_1278 e (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) ec99905_10398_1_528 ec99905_10398_1_400 (ec99905_10398_1_1267 e ec99905_10398_1_270 (ec99905_10398_1_412 e) (ec99905_10398_1_1096 e) (ec99905_10398_1_1459 e)) (ec99905_10398_1_1587 e) (ec99905_10398_1_285 e))) (ec99905_10398_1_1275 e ec99905_10398_1_745 ec99905_10398_1_716 Bool.false Bool.false (ec99905_10398_1_1278 e ec99905_10398_1_159 ec99905_10398_1_134 ec99905_10398_1_546 ec99905_10398_1_408 (ec99905_10398_1_1267 e ec99905_10398_1_322 ec99905_10398_1_159 (ec99905_10398_1_1183 e) (ec99905_10398_1_1271 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1272 e) ec99905_10398_1_86 ec99905_10398_1_381 (nat_lit 4) (ec99905_10398_1_1589 e)) ec99905_10398_1_468) (ec99905_10398_1_1277 e (ec99905_10398_1_225 e) (ec99905_10398_1_452 e) ec99905_10398_1_533 ec99905_10398_1_400 (ec99905_10398_1_1274 e (ec99905_10398_1_143 e) ec99905_10398_1_484 (nat_lit 6) (ec99905_10398_1_1267 e ec99905_10398_1_179 (ec99905_10398_1_143 e) (ec99905_10398_1_1035 e) (ec99905_10398_1_1496 e))) (ec99905_10398_1_1587 e) (ec99905_10398_1_845 e)))

private theorem ec99905_10398_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_574 (ec99905_10398_1_1537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_604 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_574) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1232) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1232 Bool.false (nat_lit 3199) (ec99905_10398_1_1663 e)

private theorem ec99905_10398_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_232 e) ec99905_10398_1_991 → @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) ec99905_10398_1_938 ec99905_10398_1_991 (ec99905_10398_1_1664 e)

private theorem ec99905_10398_1_1683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1231) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1231 Bool.false (nat_lit 3199) (ec99905_10398_1_1669 e)

private theorem ec99905_10398_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_232 e) ec99905_10398_1_989 → @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) ec99905_10398_1_939 ec99905_10398_1_989 (ec99905_10398_1_1670 e)

private theorem ec99905_10398_1_1688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_554 (ec99905_10398_1_1479 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_554) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_554 (ec99905_10398_1_227 e) (ec99905_10398_1_1479 e) (ec99905_10398_1_1665 e)

private theorem ec99905_10398_1_1690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_551 (ec99905_10398_1_1480 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_227 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_551) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_551 (ec99905_10398_1_227 e) (ec99905_10398_1_1480 e) (ec99905_10398_1_1671 e)

private theorem ec99905_10398_1_1696 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_1241 e) ec99905_10398_1_951 → @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_931 ec99905_10398_1_951) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) ec99905_10398_1_931 ec99905_10398_1_951 (ec99905_10398_1_1689 e)

private theorem ec99905_10398_1_1698 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1241 e) ec99905_10398_1_950 → @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_932 ec99905_10398_1_950) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) ec99905_10398_1_932 ec99905_10398_1_950 (ec99905_10398_1_1692 e)

private theorem ec99905_10398_1_1699 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_535) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_535) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_535 (ec99905_10398_1_1474 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_535 (ec99905_10398_1_233 e) (ec99905_10398_1_1474 e) (ec99905_10398_1_1688 e)

private theorem ec99905_10398_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_868 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_547) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_547 (ec99905_10398_1_1513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_520 (ec99905_10398_1_1476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_520 (ec99905_10398_1_233 e) (ec99905_10398_1_1476 e) (ec99905_10398_1_1690 e)

private theorem ec99905_10398_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_46 ec99905_10398_1_828 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) ec99905_10398_1_46) (Nat.add ec99905_10398_1_921 ec99905_10398_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1536 e ec99905_10398_1_46 ec99905_10398_1_921 ec99905_10398_1_828 (ec99905_10398_1_1699 e)

private theorem ec99905_10398_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_137 e) ec99905_10398_1_979 → @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) ec99905_10398_1_909 ec99905_10398_1_979 (ec99905_10398_1_1700 e)

private theorem ec99905_10398_1_1716 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_502 e) ec99905_10398_1_936 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_921 ec99905_10398_1_936) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1536 e (ec99905_10398_1_502 e) ec99905_10398_1_921 ec99905_10398_1_936 (ec99905_10398_1_1699 e)

private theorem ec99905_10398_1_1718 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_233 e)) (Nat.mul (nat_lit 2) ec99905_10398_1_917) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e (ec99905_10398_1_233 e) ec99905_10398_1_917 (nat_lit 2) (ec99905_10398_1_1708 e)

private theorem ec99905_10398_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_46 ec99905_10398_1_812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) ec99905_10398_1_46) (Nat.add ec99905_10398_1_917 ec99905_10398_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_233 e) ec99905_10398_1_46 ec99905_10398_1_917 ec99905_10398_1_812 (ec99905_10398_1_1708 e)

private theorem ec99905_10398_1_1720 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_137 e) ec99905_10398_1_982 → @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) ec99905_10398_1_920 ec99905_10398_1_982 (ec99905_10398_1_1709 e)

private theorem ec99905_10398_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_477 (ec99905_10398_1_1469 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_477) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1723 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_477) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_477 ec99905_10398_1_392 (ec99905_10398_1_1469 e) (ec99905_10398_1_1701 e)

private theorem ec99905_10398_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_604 e) ec99905_10398_1_926 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_868 e) (ec99905_10398_1_604 e)) (Nat.add ec99905_10398_1_912 ec99905_10398_1_926) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_868 e) (ec99905_10398_1_604 e) ec99905_10398_1_912 ec99905_10398_1_926 (ec99905_10398_1_1704 e)

private theorem ec99905_10398_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_522 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_486 (ec99905_10398_1_1471 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_522 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_486) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_486 (ec99905_10398_1_522 e) (ec99905_10398_1_1471 e) (ec99905_10398_1_1707 e)

private theorem ec99905_10398_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1682 e (ec99905_10398_1_1530 e (ec99905_10398_1_137 e) ec99905_10398_1_979 (nat_lit 200) (ec99905_10398_1_1608 e))

private theorem ec99905_10398_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_938 ec99905_10398_1_991) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1730 e (ec99905_10398_1_385 e)

private theorem ec99905_10398_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_502 e) (ec99905_10398_1_232 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1684 e (ec99905_10398_1_1547 e (ec99905_10398_1_137 e) ec99905_10398_1_982 (nat_lit 200) (ec99905_10398_1_1610 e))

private theorem ec99905_10398_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_939 ec99905_10398_1_989) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1733 e (ec99905_10398_1_385 e)

private theorem ec99905_10398_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1118 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_536) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_536 (ec99905_10398_1_1505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1118 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_536) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1739 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_433 ec99905_10398_1_838 → @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_901 ec99905_10398_1_838 (ec99905_10398_1_1723 e)

private theorem ec99905_10398_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_301 e) ec99905_10398_1_927 → @Eq Real (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) ec99905_10398_1_903 ec99905_10398_1_927 (ec99905_10398_1_1729 e)

private theorem ec99905_10398_1_1741 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_502 e) ec99905_10398_1_937 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_907 ec99905_10398_1_937) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_522 e) (ec99905_10398_1_502 e) ec99905_10398_1_907 ec99905_10398_1_937 (ec99905_10398_1_1727 e)

private theorem ec99905_10398_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_458 (ec99905_10398_1_1465 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_458) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_458 ec99905_10398_1_45 (ec99905_10398_1_1465 e) (ec99905_10398_1_1721 e)

private theorem ec99905_10398_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1218) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1218 Bool.false (nat_lit 12799) (ec99905_10398_1_1731 e)

private theorem ec99905_10398_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_443) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_443) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_443 (ec99905_10398_1_1464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_443 ec99905_10398_1_392 (ec99905_10398_1_1464 e) (ec99905_10398_1_1728 e)

private theorem ec99905_10398_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1219) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1219 Bool.false (nat_lit 12799) (ec99905_10398_1_1734 e)

private theorem ec99905_10398_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_819 e) ec99905_10398_1_940 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (Nat.add ec99905_10398_1_899 ec99905_10398_1_940) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e) ec99905_10398_1_899 ec99905_10398_1_940 (ec99905_10398_1_1735 e)

private theorem ec99905_10398_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10398_1_45)) (Nat.mul (nat_lit 256) ec99905_10398_1_892) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_45 ec99905_10398_1_892 (nat_lit 256) (ec99905_10398_1_1744 e)

private theorem ec99905_10398_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1308 e) ec99905_10398_1_1117 → @Eq Real (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) ec99905_10398_1_900 ec99905_10398_1_1117 (ec99905_10398_1_1737 e)

private theorem ec99905_10398_1_1753 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1715 e (ec99905_10398_1_1608 e)

private theorem ec99905_10398_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_909 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1753 e (ec99905_10398_1_1044 e ec_h0)

private theorem ec99905_10398_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_426 (ec99905_10398_1_1461 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_426) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_426 ec99905_10398_1_47 (ec99905_10398_1_1461 e) (ec99905_10398_1_1743 e)

private theorem ec99905_10398_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_433 ec99905_10398_1_824 → @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e ec99905_10398_1_392 ec99905_10398_1_433 ec99905_10398_1_878 ec99905_10398_1_824 (ec99905_10398_1_1747 e)

private theorem ec99905_10398_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_233 e) (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1720 e (ec99905_10398_1_1610 e)

private theorem ec99905_10398_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_920 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1759 e (ec99905_10398_1_1044 e ec_h0)

private theorem ec99905_10398_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_504 (ec99905_10398_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_756 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1658 e (ec99905_10398_1_1631 e)

private theorem ec99905_10398_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_424) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_424 (ec99905_10398_1_1460 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_424) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_424 ec99905_10398_1_45 (ec99905_10398_1_1460 e) (ec99905_10398_1_1748 e)

private theorem ec99905_10398_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_948 ec99905_10398_1_971) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1765 e (ec99905_10398_1_1224 e)

private theorem ec99905_10398_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_975 ec99905_10398_1_930) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) ec99905_10398_1_975 ec99905_10398_1_930 (ec99905_10398_1_1540 e ec99905_10398_1_637 (ec99905_10398_1_491 e) (ec99905_10398_1_1511 e) (ec99905_10398_1_1611 e)) (ec99905_10398_1_1691 e)

private theorem ec99905_10398_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1661 e (ec99905_10398_1_1633 e)

private theorem ec99905_10398_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_949 ec99905_10398_1_973) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1772 e (ec99905_10398_1_1224 e)

private theorem ec99905_10398_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_451 ec99905_10398_1_719 → @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e ec99905_10398_1_82 ec99905_10398_1_451 ec99905_10398_1_905 ec99905_10398_1_719 (ec99905_10398_1_1751 e)

private theorem ec99905_10398_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 25599)) ec99905_10398_1_1197) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1197 Bool.false (nat_lit 25599) (ec99905_10398_1_1754 e ec_h0)

private theorem ec99905_10398_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_47) (Nat.mul (nat_lit 1) ec99905_10398_1_858) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_47 ec99905_10398_1_858 (nat_lit 1) (ec99905_10398_1_1757 e)

private theorem ec99905_10398_1_1778 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_429 ec99905_10398_1_702 → @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e ec99905_10398_1_47 ec99905_10398_1_429 ec99905_10398_1_856 ec99905_10398_1_702 (ec99905_10398_1_1755 e)

private theorem ec99905_10398_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 38399)) ec99905_10398_1_1202) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1202 Bool.false (nat_lit 38399) (ec99905_10398_1_1760 e ec_h0)

private theorem ec99905_10398_1_1780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_10398_1_45)) (Nat.mul (nat_lit 256) ec99905_10398_1_860) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_45 ec99905_10398_1_860 (nat_lit 256) (ec99905_10398_1_1766 e)

private theorem ec99905_10398_1_1781 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_395) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_395 (ec99905_10398_1_1455 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_395 ec99905_10398_1_433 (ec99905_10398_1_1455 e) (ec99905_10398_1_1756 e)

private theorem ec99905_10398_1_1785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1214) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1214 Bool.false (nat_lit 3199) (ec99905_10398_1_1769 e)

private theorem ec99905_10398_1_1787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_47 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_47) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_399) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_399 (ec99905_10398_1_1457 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_399 ec99905_10398_1_47 (ec99905_10398_1_1457 e) (ec99905_10398_1_1767 e)

private theorem ec99905_10398_1_1790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1215) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1215 Bool.false (nat_lit 3199) (ec99905_10398_1_1773 e)

private theorem ec99905_10398_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1272 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1646 e ec_h0 (ec99905_10398_1_1676 e)

private theorem ec99905_10398_1_1792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_45 ec99905_10398_1_888 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_889 ec99905_10398_1_888) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e ec99905_10398_1_90 ec99905_10398_1_45 ec99905_10398_1_889 ec99905_10398_1_888 (ec99905_10398_1_1777 e)

private theorem ec99905_10398_1_1793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1211 ec99905_10398_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1211 ec99905_10398_1_1307 Bool.false Bool.false (ec99905_10398_1_1776 e ec_h0)

private theorem ec99905_10398_1_1794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_983 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_453 (ec99905_10398_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1304 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1213 ec99905_10398_1_1304) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1213 ec99905_10398_1_1304 Bool.false Bool.false (ec99905_10398_1_1779 e ec_h0)

private theorem ec99905_10398_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_451 ec99905_10398_1_727 → @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e ec99905_10398_1_82 ec99905_10398_1_451 ec99905_10398_1_877 ec99905_10398_1_727 (ec99905_10398_1_1780 e)

private theorem ec99905_10398_1_1801 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_137 e) ec99905_10398_1_979 → @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1529 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_840 ec99905_10398_1_979 (ec99905_10398_1_1781 e)

private theorem ec99905_10398_1_1802 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_975 ec99905_10398_1_930) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1770 e (ec99905_10398_1_1599 e ec_h0)

private theorem ec99905_10398_1_1803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_383 (ec99905_10398_1_1452 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_383 ec99905_10398_1_46 (ec99905_10398_1_1452 e) (ec99905_10398_1_1783 e)

private theorem ec99905_10398_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_47) (Nat.mul (nat_lit 1) ec99905_10398_1_848) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_47 ec99905_10398_1_848 (nat_lit 1) (ec99905_10398_1_1787 e)

private theorem ec99905_10398_1_1808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_429 ec99905_10398_1_699 → @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e ec99905_10398_1_47 ec99905_10398_1_429 ec99905_10398_1_842 ec99905_10398_1_699 (ec99905_10398_1_1788 e)

private theorem ec99905_10398_1_1809 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_382 (ec99905_10398_1_1451 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_382 ec99905_10398_1_433 (ec99905_10398_1_1451 e) (ec99905_10398_1_1789 e)

private theorem ec99905_10398_1_1813 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_756 e) ec99905_10398_1_883 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_983 e) (ec99905_10398_1_756 e)) (Nat.add ec99905_10398_1_861 ec99905_10398_1_883) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_983 e) (ec99905_10398_1_756 e) ec99905_10398_1_861 ec99905_10398_1_883 (ec99905_10398_1_1794 e)

private theorem ec99905_10398_1_1815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 3199)) ec99905_10398_1_1203) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1203 Bool.false (nat_lit 3199) (ec99905_10398_1_1802 e ec_h0)

private theorem ec99905_10398_1_1816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_931 ec99905_10398_1_951) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1696 e (ec99905_10398_1_1644 e)

private theorem ec99905_10398_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_45 ec99905_10398_1_865 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_864 ec99905_10398_1_865) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e ec99905_10398_1_90 ec99905_10398_1_45 ec99905_10398_1_864 ec99905_10398_1_865 (ec99905_10398_1_1806 e)

private theorem ec99905_10398_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_294 ec99905_10398_1_1140 → @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e ec99905_10398_1_46 ec99905_10398_1_294 ec99905_10398_1_821 ec99905_10398_1_1140 (ec99905_10398_1_1803 e)

private theorem ec99905_10398_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1025 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_431) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_431 (ec99905_10398_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_343 (ec99905_10398_1_1420 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_343) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_343 (ec99905_10398_1_1076 e) (ec99905_10398_1_1420 e) (ec99905_10398_1_1805 e)

private theorem ec99905_10398_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_932 ec99905_10398_1_950) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1698 e (ec99905_10398_1_1648 e)

private theorem ec99905_10398_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_137 e) ec99905_10398_1_982 → @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e ec99905_10398_1_433 (ec99905_10398_1_137 e) ec99905_10398_1_825 ec99905_10398_1_982 (ec99905_10398_1_1809 e)

private theorem ec99905_10398_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e) (ec99905_10398_1_1810 e)

private theorem ec99905_10398_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_363 (ec99905_10398_1_1446 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e) (ec99905_10398_1_1810 e)

private theorem ec99905_10398_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_363 ec99905_10398_1_46 (ec99905_10398_1_1446 e) (ec99905_10398_1_1810 e)

private theorem ec99905_10398_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1388 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1209 ec99905_10398_1_1388) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1209 ec99905_10398_1_1388 Bool.false Bool.true (ec99905_10398_1_1815 e ec_h0)

private theorem ec99905_10398_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_452 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 92) ec99905_10398_1_359 (ec99905_10398_1_1249 e) (Nat.add ec99905_10398_1_1119 ec99905_10398_1_1318) (ec99905_10398_1_591 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec99905_10398_1_452 e)) (ec99905_10398_1_365 ec99905_10398_1_79) (Nat.mul (nat_lit 2) ec99905_10398_1_402) (ec99905_10398_1_1269 e ec99905_10398_1_79 (ec99905_10398_1_591 e) (ec99905_10398_1_650 e) (ec99905_10398_1_1556 e)) (ec99905_10398_1_1274 e (ec99905_10398_1_452 e) ec99905_10398_1_402 (nat_lit 2) (ec99905_10398_1_1267 e ec99905_10398_1_24 (ec99905_10398_1_452 e) ec99905_10398_1_249 (ec99905_10398_1_1564 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_10398_1_1791 e ec_h0)

private theorem ec99905_10398_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_308 (ec99905_10398_1_1390 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_308 (ec99905_10398_1_609 e) (ec99905_10398_1_1390 e) (ec99905_10398_1_1822 e)

private theorem ec99905_10398_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1801 e (ec99905_10398_1_1608 e)

private theorem ec99905_10398_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_840 ec99905_10398_1_979) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1836 e (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_294 ec99905_10398_1_1129 → @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e ec99905_10398_1_46 ec99905_10398_1_294 ec99905_10398_1_818 ec99905_10398_1_1129 (ec99905_10398_1_1830 e)

private theorem ec99905_10398_1_1839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1051 e) ec99905_10398_1_1170 → @Eq Real (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) ec99905_10398_1_847 ec99905_10398_1_1170 (ec99905_10398_1_1819 e)

private theorem ec99905_10398_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_313) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_313 (ec99905_10398_1_1409 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_313 (ec99905_10398_1_1076 e) (ec99905_10398_1_1409 e) (ec99905_10398_1_1829 e)

private theorem ec99905_10398_1_1844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1067 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_394 (ec99905_10398_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1067 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_394) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1172) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1172 Bool.false (nat_lit 614399) (ec99905_10398_1_1837 e ec_h0)

private theorem ec99905_10398_1_1850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_258 (ec99905_10398_1_1198 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_1191 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_258) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_258 (ec99905_10398_1_1191 e) (ec99905_10398_1_1198 e) (ec99905_10398_1_1835 e)

private theorem ec99905_10398_1_1853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_921 ec99905_10398_1_936) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1716 e (ec99905_10398_1_1666 e)

private theorem ec99905_10398_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_256 (ec99905_10398_1_1371 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_609 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_256) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_256 (ec99905_10398_1_609 e) (ec99905_10398_1_1371 e) (ec99905_10398_1_1843 e)

private theorem ec99905_10398_1_1857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) ec99905_10398_1_1042 → @LE.le Real Real.instLE (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_798 ec99905_10398_1_1042) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) ec99905_10398_1_798 ec99905_10398_1_1042 (ec99905_10398_1_1841 e)

private theorem ec99905_10398_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_433 (ec99905_10398_1_137 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1827 e (ec99905_10398_1_1610 e)

private theorem ec99905_10398_1_1859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_825 ec99905_10398_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1858 e (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1025 e) ec99905_10398_1_844 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e)) (Nat.add ec99905_10398_1_831 ec99905_10398_1_844) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e) ec99905_10398_1_831 ec99905_10398_1_844 (ec99905_10398_1_1846 e)

private theorem ec99905_10398_1_1861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1146 e) ec99905_10398_1_1135 → @Eq Real (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) ec99905_10398_1_822 ec99905_10398_1_1135 (ec99905_10398_1_1844 e)

private theorem ec99905_10398_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_655 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_189) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_189 (ec99905_10398_1_1056 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_189 (ec99905_10398_1_655 e) (ec99905_10398_1_1056 e) (ec99905_10398_1_1850 e)

private theorem ec99905_10398_1_1865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_738 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1180 ec99905_10398_1_738) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1180 ec99905_10398_1_738 Bool.false Bool.true (ec99905_10398_1_1849 e ec_h0)

private theorem ec99905_10398_1_1866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1268 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1268 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_371) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_371 (ec99905_10398_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1118 e) (ec99905_10398_1_819 e)) (Nat.add ec99905_10398_1_899 ec99905_10398_1_940) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1750 e (ec99905_10398_1_1650 e)

private theorem ec99905_10398_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_868 e) (ec99905_10398_1_604 e)) (Nat.add ec99905_10398_1_912 ec99905_10398_1_926) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1724 e (ec99905_10398_1_1679 e)

private theorem ec99905_10398_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) ec99905_10398_1_1036 → @LT.lt Real Real.instLT (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) ec99905_10398_1_779 ec99905_10398_1_1036 (ec99905_10398_1_1856 e)

private theorem ec99905_10398_1_1873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1076 e) ec99905_10398_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_782 ec99905_10398_1_795) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e) ec99905_10398_1_782 ec99905_10398_1_795 (ec99905_10398_1_1854 e)

private theorem ec99905_10398_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_202 (ec99905_10398_1_1155 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1191 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_1191 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_202) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_202 (ec99905_10398_1_1191 e) (ec99905_10398_1_1155 e) (ec99905_10398_1_1855 e)

private theorem ec99905_10398_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1168) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1168 Bool.false (nat_lit 601599) (ec99905_10398_1_1859 e ec_h0)

private theorem ec99905_10398_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec99905_10398_1_591 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec99905_10398_1_452 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec99905_10398_1_591 e) (ec99905_10398_1_452 e) (ec99905_10398_1_1612 e) (ec99905_10398_1_1832 e ec_h0)

private theorem ec99905_10398_1_1879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_96 (ec99905_10398_1_897 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (ec99905_10398_1_488 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_488 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_96 (ec99905_10398_1_488 e) (ec99905_10398_1_897 e) (ec99905_10398_1_1864 e)

private theorem ec99905_10398_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) (Nat.add ec99905_10398_1_907 ec99905_10398_1_937) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1741 e (ec99905_10398_1_1672 e)

private theorem ec99905_10398_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_460 ec99905_10398_1_717 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_655 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1533 e (ec99905_10398_1_655 e) ec99905_10398_1_460 ec99905_10398_1_769 ec99905_10398_1_717 (ec99905_10398_1_1863 e)

private theorem ec99905_10398_1_1885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_628 e) ec99905_10398_1_1173 → @Eq Real (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) ec99905_10398_1_764 ec99905_10398_1_1173 (ec99905_10398_1_1862 e)

private theorem ec99905_10398_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_353 (ec99905_10398_1_1347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1293 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_353) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_809 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_101) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_101 (ec99905_10398_1_911 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_101 (ec99905_10398_1_809 e) (ec99905_10398_1_911 e) (ec99905_10398_1_1874 e)

private theorem ec99905_10398_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1259 e) ec99905_10398_1_1167 → @Eq Real (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) ec99905_10398_1_810 ec99905_10398_1_1167 (ec99905_10398_1_1867 e)

private theorem ec99905_10398_1_1895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1174 ec99905_10398_1_742) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1174 ec99905_10398_1_742 Bool.false Bool.true (ec99905_10398_1_1877 e ec_h0)

private theorem ec99905_10398_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_1178 e) ec99905_10398_1_1071 → @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1549 e (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) ec99905_10398_1_762 ec99905_10398_1_1071 (ec99905_10398_1_1875 e)

private theorem ec99905_10398_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_434 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_65) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_65 ec99905_10398_1_634 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_65 (ec99905_10398_1_434 e) ec99905_10398_1_634 (ec99905_10398_1_1879 e)

private theorem ec99905_10398_1_1900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_347 e) ec99905_10398_1_1134 → @Eq Real (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_750 ec99905_10398_1_1134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) ec99905_10398_1_750 ec99905_10398_1_1134 (ec99905_10398_1_1881 e)

private theorem ec99905_10398_1_1901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_488 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638 (ec99905_10398_1_1892 e)

private theorem ec99905_10398_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_75 ec99905_10398_1_638 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638 (ec99905_10398_1_1892 e)

private theorem ec99905_10398_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (ec99905_10398_1_488 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_75) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_75 (ec99905_10398_1_488 e) ec99905_10398_1_638 (ec99905_10398_1_1892 e)

private theorem ec99905_10398_1_1904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_460 ec99905_10398_1_723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_743 ec99905_10398_1_723) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_809 e) ec99905_10398_1_460 ec99905_10398_1_743 ec99905_10398_1_723 (ec99905_10398_1_1890 e)

private theorem ec99905_10398_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) ec99905_10398_1_1166 → @Eq Real (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) ec99905_10398_1_744 ec99905_10398_1_1166 (ec99905_10398_1_1891 e)

private theorem ec99905_10398_1_1906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 ec99905_10398_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 ec99905_10398_1_18) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) ec99905_10398_1_18 ec99905_10398_1_262 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1523 e ec99905_10398_1_18 ec99905_10398_1_429 ec99905_10398_1_262 (ec99905_10398_1_1898 e)

private theorem ec99905_10398_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_334 (ec99905_10398_1_1324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (ec99905_10398_1_488 e) ec99905_10398_1_747 → @Eq Real (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1527 e (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) ec99905_10398_1_724 ec99905_10398_1_747 (ec99905_10398_1_1897 e)

private theorem ec99905_10398_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_1268 e) ec99905_10398_1_811 → @Eq Real (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) ec99905_10398_1_800 ec99905_10398_1_811 (ec99905_10398_1_1889 e)

private theorem ec99905_10398_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 ec99905_10398_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_429) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 ec99905_10398_1_4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) ec99905_10398_1_4 ec99905_10398_1_286 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1542 e ec99905_10398_1_4 ec99905_10398_1_429 ec99905_10398_1_286 (ec99905_10398_1_1902 e)

private theorem ec99905_10398_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_463 ec99905_10398_1_715 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_714 ec99905_10398_1_715) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1544 e (ec99905_10398_1_488 e) ec99905_10398_1_463 ec99905_10398_1_714 ec99905_10398_1_715 (ec99905_10398_1_1903 e)

private theorem ec99905_10398_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (ec99905_10398_1_347 e) ec99905_10398_1_1130 → @Eq Real (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_720 ec99905_10398_1_1130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1548 e (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) ec99905_10398_1_720 ec99905_10398_1_1130 (ec99905_10398_1_1901 e)

private theorem ec99905_10398_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_669 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1522 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000)) (ec99905_10398_1_1908 e)

private theorem ec99905_10398_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_669 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1524 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264670000)) (ec99905_10398_1_1908 e)

private theorem ec99905_10398_1_1928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_429)) (Nat.mul (nat_lit 100) ec99905_10398_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_429 ec99905_10398_1_703 (nat_lit 100) (ec99905_10398_1_1907 e)

private theorem ec99905_10398_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10398_1_429) (Nat.mul (nat_lit 406) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 406) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429) (Nat.mul (nat_lit 6) ec99905_10398_1_702) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1552 e (nat_lit 6) (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_238) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_238 (ec99905_10398_1_1125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_665 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1539 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800)) (ec99905_10398_1_1920 e)

private theorem ec99905_10398_1_1939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_665 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1540 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 259498800)) (ec99905_10398_1_1920 e)

private theorem ec99905_10398_1_1941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec99905_10398_1_429) (Nat.mul (nat_lit 6) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 6) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_429)) (Nat.mul (nat_lit 100) ec99905_10398_1_711) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_429 ec99905_10398_1_711 (nat_lit 100) (ec99905_10398_1_1919 e)

private theorem ec99905_10398_1_1943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 406) ec99905_10398_1_429) (Nat.mul (nat_lit 406) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 406) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec99905_10398_1_429) (Nat.mul (nat_lit 1) ec99905_10398_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1555 e (nat_lit 1) (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_1945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86) (Nat.mul (nat_lit 70) ec99905_10398_1_692) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1530 e ec99905_10398_1_86 ec99905_10398_1_692 (nat_lit 70) (ec99905_10398_1_1926 e)

private theorem ec99905_10398_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86)) (Nat.mul (nat_lit 100) ec99905_10398_1_687) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1531 e ec99905_10398_1_86 ec99905_10398_1_687 (nat_lit 100) (ec99905_10398_1_1925 e)

private theorem ec99905_10398_1_1947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_522 e) (ec99905_10398_1_301 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1740 e (ec99905_10398_1_1718 e)

private theorem ec99905_10398_1_1948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_903 ec99905_10398_1_927) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1947 e (ec99905_10398_1_409 e)

private theorem ec99905_10398_1_1949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_152 ec99905_10398_1_707 → @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_718 ec99905_10398_1_707 (ec99905_10398_1_1928 e)

private theorem ec99905_10398_1_1951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_10398_1_86)) (Nat.mul (nat_lit 100) ec99905_10398_1_691) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1551 e ec99905_10398_1_86 ec99905_10398_1_691 (nat_lit 100) (ec99905_10398_1_1939 e)

private theorem ec99905_10398_1_1952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_10398_1_86) (Nat.mul (nat_lit 70) ec99905_10398_1_685) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1547 e ec99905_10398_1_86 ec99905_10398_1_685 (nat_lit 70) (ec99905_10398_1_1938 e)

private theorem ec99905_10398_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_188 (ec99905_10398_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_152 ec99905_10398_1_701 → @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_730 ec99905_10398_1_701 (ec99905_10398_1_1942 e)

private theorem ec99905_10398_1_1957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add (nat_lit 0) ec99905_10398_1_692) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1532 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1525 e)) (ec99905_10398_1_1926 e)

private theorem ec99905_10398_1_1958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add (nat_lit 0) ec99905_10398_1_692) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1957 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_10398_1_1960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) ec99905_10398_1_392 ec99905_10398_1_902 → @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1528 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_709 ec99905_10398_1_902 (ec99905_10398_1_1946 e)

private theorem ec99905_10398_1_1961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1163) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1163 Bool.false (nat_lit 12799) (ec99905_10398_1_1948 e)

private theorem ec99905_10398_1_1963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add (nat_lit 0) ec99905_10398_1_685) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1545 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1538 e)) (ec99905_10398_1_1938 e)

private theorem ec99905_10398_1_1964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add (nat_lit 0) ec99905_10398_1_685) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1963 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_10398_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1634 e (ec99905_10398_1_1852 e)

private theorem ec99905_10398_1_1966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) ec99905_10398_1_392 ec99905_10398_1_881 → @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1546 e ec99905_10398_1_146 ec99905_10398_1_392 ec99905_10398_1_705 ec99905_10398_1_881 (ec99905_10398_1_1951 e)

private theorem ec99905_10398_1_1967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 61354109)) ec99905_10398_1_698) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_698 Bool.true (nat_lit 61354109) (ec99905_10398_1_1958 e)

private theorem ec99905_10398_1_1969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_88 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_113) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_113 (ec99905_10398_1_943 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1973 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1171 ec99905_10398_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1171 ec99905_10398_1_1225 Bool.false Bool.false (ec99905_10398_1_1961 e)

private theorem ec99905_10398_1_1974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 60074109)) ec99905_10398_1_706) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_706 Bool.true (nat_lit 60074109) (ec99905_10398_1_1964 e)

private theorem ec99905_10398_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e))) (Nat.mul (nat_lit 64) ec99905_10398_1_947) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) ec99905_10398_1_757 (Nat.mul (nat_lit 64) ec99905_10398_1_947) (ec99905_10398_1_1935 e)

private theorem ec99905_10398_1_1976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_964 ec99905_10398_1_780) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1965 e (ec99905_10398_1_1585 e)

private theorem ec99905_10398_1_1977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_88 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_721) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_88 e) ec99905_10398_1_721 (nat_lit 5) (ec99905_10398_1_1969 e)

private theorem ec99905_10398_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_68 (ec99905_10398_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) ec99905_10398_1_396 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1983 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1200 e) (ec99905_10398_1_1191 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1638 e (ec99905_10398_1_1876 e)

private theorem ec99905_10398_1_1986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) ec99905_10398_1_46) (Nat.add ec99905_10398_1_921 ec99905_10398_1_828) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1714 e (ec99905_10398_1_1804 e)

private theorem ec99905_10398_1_1987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1739 e (ec99905_10398_1_1782 e)

private theorem ec99905_10398_1_1988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_901 ec99905_10398_1_838) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1987 e ec99905_10398_1_417

private theorem ec99905_10398_1_1989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1142 Bool.false (nat_lit 12799) (ec99905_10398_1_1976 e)

private theorem ec99905_10398_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_41 ec99905_10398_1_265 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_592 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_592 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_1994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) ec99905_10398_1_147 ec99905_10398_1_688 → @Eq Real ec99905_10398_1_396 ec99905_10398_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e ec99905_10398_1_396 ec99905_10398_1_147 ec99905_10398_1_708 ec99905_10398_1_688 (ec99905_10398_1_1980 e)

private theorem ec99905_10398_1_1995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_965 ec99905_10398_1_765) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1983 e (ec99905_10398_1_1585 e)

private theorem ec99905_10398_1_1996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_889 ec99905_10398_1_888) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1792 e (ec99905_10398_1_1742 e)

private theorem ec99905_10398_1_1997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1137 Bool.false (nat_lit 614399) (ec99905_10398_1_1988 e)

private theorem ec99905_10398_1_1998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1150 ec99905_10398_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1150 ec99905_10398_1_1342 Bool.false Bool.false (ec99905_10398_1_1989 e)

private theorem ec99905_10398_1_1999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_233 e) ec99905_10398_1_46) (Nat.add ec99905_10398_1_917 ec99905_10398_1_812) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1719 e (ec99905_10398_1_1828 e)

private theorem ec99905_10398_1_2000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472)) (ec99905_10398_1_1991 e)

private theorem ec99905_10398_1_2002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_662 e) (ec99905_10398_1_1068 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_970 ec99905_10398_1_757) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e (ec99905_10398_1_662 e) (ec99905_10398_1_1068 e) ec99905_10398_1_970 ec99905_10398_1_757 (ec99905_10398_1_1573 e (ec99905_10398_1_643 e) ec99905_10398_1_956 (nat_lit 64) (ec99905_10398_1_1566 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e))) (ec99905_10398_1_1935 e)

private theorem ec99905_10398_1_2003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1136) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1136 Bool.false (nat_lit 12799) (ec99905_10398_1_1995 e)

private theorem ec99905_10398_1_2004 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_164 e) ec99905_10398_1_749 → @Eq Real (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) ec99905_10398_1_682 ec99905_10398_1_749 (ec99905_10398_1_1993 e)

private theorem ec99905_10398_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) ec99905_10398_1_396 ec99905_10398_1_710 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) (Nat.add ec99905_10398_1_686 ec99905_10398_1_710) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1576 e (ec99905_10398_1_592 e) ec99905_10398_1_396 ec99905_10398_1_686 ec99905_10398_1_710 (ec99905_10398_1_1992 e)

private theorem ec99905_10398_1_2006 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1145 ec99905_10398_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1145 ec99905_10398_1_1222 Bool.false Bool.false (ec99905_10398_1_1997 e)

private theorem ec99905_10398_1_2008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_10398_1_86) (Nat.mul (nat_lit 5) ec99905_10398_1_668) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e ec99905_10398_1_86 ec99905_10398_1_668 (nat_lit 5) (ec99905_10398_1_2000 e)

private theorem ec99905_10398_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1386 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1144 ec99905_10398_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1144 ec99905_10398_1_1386 Bool.false Bool.false (ec99905_10398_1_2003 e)

private theorem ec99905_10398_1_2011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_433 ec99905_10398_1_392 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1758 e (ec99905_10398_1_1811 e)

private theorem ec99905_10398_1_2012 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_878 ec99905_10398_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2011 e ec99905_10398_1_417

private theorem ec99905_10398_1_2013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_983 e) (ec99905_10398_1_756 e)) (Nat.add ec99905_10398_1_861 ec99905_10398_1_883) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1813 e (ec99905_10398_1_1763 e)

private theorem ec99905_10398_1_2014 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add (nat_lit 0) ec99905_10398_1_668) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1567 e)) (ec99905_10398_1_2000 e)

private theorem ec99905_10398_1_2015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add (nat_lit 0) ec99905_10398_1_668) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2014 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_10398_1_2017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_10398_1_90 ec99905_10398_1_45) (Nat.add ec99905_10398_1_864 ec99905_10398_1_865) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1817 e (ec99905_10398_1_1768 e)

private theorem ec99905_10398_1_2019 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1124) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1124 Bool.false (nat_lit 601599) (ec99905_10398_1_2012 e)

private theorem ec99905_10398_1_2020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 23611832414348226068159)) ec99905_10398_1_690) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_690 Bool.true (nat_lit 23611832414348226068159) (ec99905_10398_1_2015 e)

private theorem ec99905_10398_1_2021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1132 ec99905_10398_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1132 ec99905_10398_1_1220 Bool.false Bool.false (ec99905_10398_1_2019 e)

private theorem ec99905_10398_1_2022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1975 e (ec99905_10398_1_1629 e)

private theorem ec99905_10398_1_2023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 94447329657392904297472) ec99905_10398_1_654 (Nat.add (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Nat.mul (Nat.succ (nat_lit 6)) (Nat.add (Nat.mul (nat_lit 64) ec99905_10398_1_947) ec99905_10398_1_757)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2022 e (nat_lit 6)

private theorem ec99905_10398_1_2024 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) s → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2023 e ((by decide +kernel))

private theorem ec99905_10398_1_2025 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) Bool.true → @LE.le Real Real.instLE (ec99905_10398_1_1068 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec99905_10398_1_799 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2024 e Bool.true

private theorem ec99905_10398_1_2026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_712 ec99905_10398_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_712 ec99905_10398_1_1100 Bool.true Bool.false (ec99905_10398_1_2020 e)

private theorem ec99905_10398_1_2035 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1960 e (ec99905_10398_1_1722 e)

private theorem ec99905_10398_1_2036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_709 ec99905_10398_1_902) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2035 e ec99905_10398_1_565

private theorem ec99905_10398_1_2037 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e)) (Nat.add ec99905_10398_1_831 ec99905_10398_1_844) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1860 e (ec99905_10398_1_1820 e)

private theorem ec99905_10398_1_2038 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1778 e (ec99905_10398_1_1906 e)

private theorem ec99905_10398_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_856 ec99905_10398_1_702) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2038 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_10398_1_2040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 614399)) ec99905_10398_1_1092) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1092 Bool.false (nat_lit 614399) (ec99905_10398_1_2036 e)

private theorem ec99905_10398_1_2042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1774 e (ec99905_10398_1_1929 e)

private theorem ec99905_10398_1_2043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_905 ec99905_10398_1_719) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2042 e ec99905_10398_1_304

private theorem ec99905_10398_1_2046 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1073) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1073 Bool.false (nat_lit 12799) (ec99905_10398_1_2039 e)

private theorem ec99905_10398_1_2047 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1101 ec99905_10398_1_1239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1101 ec99905_10398_1_1239 Bool.false Bool.false (ec99905_10398_1_2040 e)

private theorem ec99905_10398_1_2048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_392 ec99905_10398_1_146 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1966 e (ec99905_10398_1_1746 e)

private theorem ec99905_10398_1_2049 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_705 ec99905_10398_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2048 e ec99905_10398_1_565

private theorem ec99905_10398_1_2050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_10398_1_1098) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1098 Bool.false (nat_lit 49) (ec99905_10398_1_2043 e)

private theorem ec99905_10398_1_2051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1839 e (ec99905_10398_1_1871 e)

private theorem ec99905_10398_1_2052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_609 e) (ec99905_10398_1_1076 e)) (Nat.add ec99905_10398_1_782 ec99905_10398_1_795) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1873 e (ec99905_10398_1_1842 e)

private theorem ec99905_10398_1_2053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_47 ec99905_10398_1_429 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1808 e (ec99905_10398_1_1918 e)

private theorem ec99905_10398_1_2054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_842 ec99905_10398_1_699) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2053 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_10398_1_2055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1171 ec99905_10398_1_1225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1973 e (ec99905_10398_1_1749 e)

private theorem ec99905_10398_1_2056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 601599)) ec99905_10398_1_1077) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1077 Bool.false (nat_lit 601599) (ec99905_10398_1_2049 e)

private theorem ec99905_10398_1_2057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1418 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1105 ec99905_10398_1_1418) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1105 ec99905_10398_1_1418 Bool.false Bool.false (ec99905_10398_1_2050 e)

private theorem ec99905_10398_1_2058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_10398_1_82 ec99905_10398_1_451 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1800 e (ec99905_10398_1_1943 e)

private theorem ec99905_10398_1_2059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_877 ec99905_10398_1_727) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2058 e ec99905_10398_1_304

private theorem ec99905_10398_1_2060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1065) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1065 Bool.false (nat_lit 12799) (ec99905_10398_1_2054 e)

private theorem ec99905_10398_1_2061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_847 ec99905_10398_1_1170) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2051 e (ec99905_10398_1_221 e (ec99905_10398_1_952 e) (ec99905_10398_1_919 e) (ec99905_10398_1_1025 e) (ec99905_10398_1_1051 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_362 e (ec99905_10398_1_952 e)) (ec99905_10398_1_1025 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_199 e (ec99905_10398_1_952 e) (ec99905_10398_1_422 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_187 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_143 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1022 e))) (ec99905_10398_1_955 e (ec99905_10398_1_143 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_422 e) (ec99905_10398_1_1061 e) (ec99905_10398_1_954 e) (ec99905_10398_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_143 e) (ec99905_10398_1_1013 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1017 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_143 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 (ec99905_10398_1_868 e) (ec99905_10398_1_604 e) (ec99905_10398_1_884 e) (ec99905_10398_1_621 e)) (ec99905_10398_1_914 e))

private theorem ec99905_10398_1_2062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_655 e) (ec99905_10398_1_628 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1885 e (ec99905_10398_1_1853 e)

private theorem ec99905_10398_1_2063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_764 ec99905_10398_1_1173) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2062 e (ec99905_10398_1_1314 e ec_h0)

private theorem ec99905_10398_1_2064 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1238 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1097 ec99905_10398_1_1238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1097 ec99905_10398_1_1238 Bool.false Bool.false (ec99905_10398_1_2056 e)

private theorem ec99905_10398_1_2065 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 49)) ec99905_10398_1_1086) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1086 Bool.false (nat_lit 49) (ec99905_10398_1_2059 e)

private theorem ec99905_10398_1_2068 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1306) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1306 Bool.false (nat_lit 12799) (ec99905_10398_1_2063 e ec_h0)

private theorem ec99905_10398_1_2069 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1312) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1312 Bool.false (nat_lit 63) (ec99905_10398_1_2061 e)

private theorem ec99905_10398_1_2070 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1411 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1099 ec99905_10398_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1099 ec99905_10398_1_1411 Bool.false Bool.false (ec99905_10398_1_2065 e)

private theorem ec99905_10398_1_2071 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1268 e) (ec99905_10398_1_1259 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1893 e (ec99905_10398_1_1870 e)

private theorem ec99905_10398_1_2072 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_810 ec99905_10398_1_1167) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2071 e (ec99905_10398_1_1260 e)

private theorem ec99905_10398_1_2075 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1293 e) (ec99905_10398_1_1268 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1915 e (ec99905_10398_1_1866 e)

private theorem ec99905_10398_1_2078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_800 ec99905_10398_1_811) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2075 e (ec99905_10398_1_1281 e)

private theorem ec99905_10398_1_2079 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1309) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1309 Bool.false (nat_lit 63) (ec99905_10398_1_2072 e)

private theorem ec99905_10398_1_2080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_809 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_522 e) (ec99905_10398_1_502 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1905 e (ec99905_10398_1_1882 e)

private theorem ec99905_10398_1_2081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_744 ec99905_10398_1_1166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2080 e ((ec99905_10398_1_754 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_10398_1_754 e).1 ((ec99905_10398_1_390 e).1 (ec99905_10398_1_908 e ec_h0)) (ec99905_10398_1_915 e ec_h0)))

private theorem ec99905_10398_1_2082 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_434 e) (ec99905_10398_1_488 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1913 e (ec99905_10398_1_1880 e)

private theorem ec99905_10398_1_2083 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_724 ec99905_10398_1_747) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2082 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_10398_1_412 e) (ec99905_10398_1_452 e) (ec99905_10398_1_285 e))

private theorem ec99905_10398_1_2084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1089) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1089 Bool.false (nat_lit 63) (ec99905_10398_1_2078 e)

private theorem ec99905_10398_1_2085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1525 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_655 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1883 e (ec99905_10398_1_1930 e)

private theorem ec99905_10398_1_2086 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1237 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1310 ec99905_10398_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1310 ec99905_10398_1_1237 Bool.false Bool.false (ec99905_10398_1_2079 e)

private theorem ec99905_10398_1_2087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1041) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1041 Bool.false (nat_lit 12799) (ec99905_10398_1_2083 e)

private theorem ec99905_10398_1_2088 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1296) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1296 Bool.false (nat_lit 12799) (ec99905_10398_1_2081 e ec_h0)

private theorem ec99905_10398_1_2089 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1145 ec99905_10398_1_1222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2006 e (ec99905_10398_1_1785 e)

private theorem ec99905_10398_1_2090 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1054 ec99905_10398_1_1226) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1054 ec99905_10398_1_1226 Bool.false Bool.false (ec99905_10398_1_2087 e)

private theorem ec99905_10398_1_2091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1818 e (ec99905_10398_1_1996 e)

private theorem ec99905_10398_1_2092 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_821 ec99905_10398_1_1140) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2091 e ec99905_10398_1_296

private theorem ec99905_10398_1_2094 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1180 ec99905_10398_1_738) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1865 e ec_h0 (ec99905_10398_1_1967 e)

private theorem ec99905_10398_1_2096 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) (Nat.add ec99905_10398_1_743 ec99905_10398_1_723) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1904 e (ec99905_10398_1_1941 e)

private theorem ec99905_10398_1_2097 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1295) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1295 Bool.false (nat_lit 12799) (ec99905_10398_1_2092 e)

private theorem ec99905_10398_1_2100 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_1076 e)) (ec99905_10398_1_680 ec99905_10398_1_343) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ n) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717) (ec99905_10398_1_680 ec99905_10398_1_343) (ec99905_10398_1_2085 e)

private theorem ec99905_10398_1_2101 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1425 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1305 ec99905_10398_1_1425) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1305 ec99905_10398_1_1425 Bool.true Bool.true (ec99905_10398_1_2094 e ec_h0)

private theorem ec99905_10398_1_2102 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1538 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) (Nat.add ec99905_10398_1_714 ec99905_10398_1_715) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1921 e (ec99905_10398_1_1944 e)

private theorem ec99905_10398_1_2103 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1083 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1303 ec99905_10398_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1303 ec99905_10398_1_1083 Bool.false Bool.false (ec99905_10398_1_2097 e)

private theorem ec99905_10398_1_2104 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1101 ec99905_10398_1_1239) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2047 e (ec99905_10398_1_1681 e)

private theorem ec99905_10398_1_2105 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1132 ec99905_10398_1_1220) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2021 e (ec99905_10398_1_1790 e)

private theorem ec99905_10398_1_2106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1174 ec99905_10398_1_742) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1895 e ec_h0 (ec99905_10398_1_1974 e)

private theorem ec99905_10398_1_2107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1949 e (ec99905_10398_1_1945 e)

private theorem ec99905_10398_1_2108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_718 ec99905_10398_1_707) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2107 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_10398_1_2109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1437 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1365 ec99905_10398_1_1437) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1365 ec99905_10398_1_1437 Bool.false Bool.false (ec99905_10398_1_2104 e)

private theorem ec99905_10398_1_2110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1424 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1300 ec99905_10398_1_1424) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1300 ec99905_10398_1_1424 Bool.true Bool.true (ec99905_10398_1_2106 e ec_h0)

private theorem ec99905_10398_1_2111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_750 ec99905_10398_1_1134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1900 e (ec99905_10398_1_1986 e)

private theorem ec99905_10398_1_2112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 1226)) ec99905_10398_1_1030) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1030 Bool.true (nat_lit 1226) (ec99905_10398_1_2108 e)

private theorem ec99905_10398_1_2113 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_750 ec99905_10398_1_1134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2111 e (ec99905_10398_1_1147 e ec_h0)

private theorem ec99905_10398_1_2114 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1097 ec99905_10398_1_1238) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2064 e (ec99905_10398_1_1683 e)

private theorem ec99905_10398_1_2115 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_46 ec99905_10398_1_294 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1838 e (ec99905_10398_1_2017 e)

private theorem ec99905_10398_1_2116 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_439 ec99905_10398_1_152 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1956 e (ec99905_10398_1_1952 e)

private theorem ec99905_10398_1_2117 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_730 ec99905_10398_1_701) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2116 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_10398_1_2118 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_818 ec99905_10398_1_1129) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2115 e ec99905_10398_1_296

private theorem ec99905_10398_1_2119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1257) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1535 e ec99905_10398_1_1257 Bool.false (nat_lit 12799) (ec99905_10398_1_2113 e ec_h0)

private theorem ec99905_10398_1_2120 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1037 ec99905_10398_1_1370) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1037 ec99905_10398_1_1370 Bool.true Bool.false (ec99905_10398_1_2112 e)

private theorem ec99905_10398_1_2121 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 1226)) ec99905_10398_1_1028) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1028 Bool.true (nat_lit 1226) (ec99905_10398_1_2117 e)

private theorem ec99905_10398_1_2122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1266) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1266 Bool.false (nat_lit 12799) (ec99905_10398_1_2118 e)

private theorem ec99905_10398_1_2123 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1752 e (ec99905_10398_1_2037 e)

private theorem ec99905_10398_1_2124 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1861 e (ec99905_10398_1_2013 e)

private theorem ec99905_10398_1_2125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1352 ec99905_10398_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1352 ec99905_10398_1_1443 Bool.false Bool.false (ec99905_10398_1_2114 e)

private theorem ec99905_10398_1_2126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1195 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1262 ec99905_10398_1_1195) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1262 ec99905_10398_1_1195 Bool.false Bool.true (ec99905_10398_1_2119 e ec_h0)

private theorem ec99905_10398_1_2127 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1367 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1039 ec99905_10398_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1039 ec99905_10398_1_1367 Bool.true Bool.false (ec99905_10398_1_2121 e)

private theorem ec99905_10398_1_2128 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1074 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1279 ec99905_10398_1_1074) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1279 ec99905_10398_1_1074 Bool.false Bool.false (ec99905_10398_1_2122 e)

private theorem ec99905_10398_1_2129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_822 ec99905_10398_1_1135) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2124 e (ec99905_10398_1_507 e (ec99905_10398_1_952 e) (ec99905_10398_1_919 e) (ec99905_10398_1_1067 e) (ec99905_10398_1_1146 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_589 e (ec99905_10398_1_952 e)) (ec99905_10398_1_1067 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_511 e (ec99905_10398_1_952 e) (ec99905_10398_1_645 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_509 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_952 e) (ec99905_10398_1_645 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_648 e))) (ec99905_10398_1_955 e (ec99905_10398_1_481 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_645 e) (ec99905_10398_1_1113 e) (ec99905_10398_1_954 e) (ec99905_10398_1_509 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_952 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_645 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_10398_1_645 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_481 e) (ec99905_10398_1_748 e) ec99905_10398_1_396 (ec99905_10398_1_983 e) (ec99905_10398_1_756 e) (ec99905_10398_1_986 e) (ec99905_10398_1_777 e)) (ec99905_10398_1_914 e))

private theorem ec99905_10398_1_2130 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_488 e) (ec99905_10398_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_720 ec99905_10398_1_1130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1922 e (ec99905_10398_1_1999 e)

private theorem ec99905_10398_1_2131 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_720 ec99905_10398_1_1130) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2130 e (ec99905_10398_1_1147 e ec_h0)

private theorem ec99905_10398_1_2132 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_900 ec99905_10398_1_1117) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2123 e (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_952 e) (ec99905_10398_1_659 e) (ec99905_10398_1_605 e) (ec99905_10398_1_1118 e) (ec99905_10398_1_1308 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_984 e (ec99905_10398_1_659 e)) (ec99905_10398_1_1118 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_955 e (ec99905_10398_1_659 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_781 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_954 e) (ec99905_10398_1_666 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_10398_1_659 e) (ec99905_10398_1_1013 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1017 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_659 e) (ec99905_10398_1_952 e) (ec99905_10398_1_781 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1154 e) (ec99905_10398_1_666 e) (ec99905_10398_1_954 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_10398_1_659 e) ec99905_10398_1_86 (ec99905_10398_1_1013 e) (ec99905_10398_1_1013 e) (ec99905_10398_1_1022 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_10398_1_952 e) (ec99905_10398_1_481 e) (ec99905_10398_1_143 e) (ec99905_10398_1_1067 e) (ec99905_10398_1_1025 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_1067 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_1025 e))) (ec99905_10398_1_608 e))

private theorem ec99905_10398_1_2133 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1254) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1254 Bool.false (nat_lit 12799) (ec99905_10398_1_2131 e ec_h0)

private theorem ec99905_10398_1_2134 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1284) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1284 Bool.false (nat_lit 63) (ec99905_10398_1_2129 e)

private theorem ec99905_10398_1_2135 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1282) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1282 Bool.false (nat_lit 63) (ec99905_10398_1_2132 e)

private theorem ec99905_10398_1_2136 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1391 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1255 ec99905_10398_1_1391) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1255 ec99905_10398_1_1391 Bool.false Bool.true (ec99905_10398_1_2133 e ec_h0)

private theorem ec99905_10398_1_2137 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1299 ec99905_10398_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1299 ec99905_10398_1_1313 Bool.false Bool.false (ec99905_10398_1_2134 e)

private theorem ec99905_10398_1_2138 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1438 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1298 ec99905_10398_1_1438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1298 ec99905_10398_1_1438 Bool.false Bool.false (ec99905_10398_1_2135 e)

private theorem ec99905_10398_1_2140 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_592 e) (ec99905_10398_1_164 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2004 e (ec99905_10398_1_1977 e)

private theorem ec99905_10398_1_2141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_592 e) ec99905_10398_1_396) (Nat.add ec99905_10398_1_686 ec99905_10398_1_710) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2005 e (ec99905_10398_1_1979 e)

private theorem ec99905_10398_1_2142 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_682 ec99905_10398_1_749) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2140 e (ec99905_10398_1_941 e)

private theorem ec99905_10398_1_2145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1211 ec99905_10398_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1793 e ec_h0 (ec99905_10398_1_2068 e ec_h0)

private theorem ec99905_10398_1_2146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1031) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1031 Bool.false (nat_lit 63) (ec99905_10398_1_2142 e)

private theorem ec99905_10398_1_2148 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_10398_1_396 ec99905_10398_1_147 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1994 e (ec99905_10398_1_2008 e)

private theorem ec99905_10398_1_2149 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_708 ec99905_10398_1_688) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2148 e ec99905_10398_1_566

private theorem ec99905_10398_1_2150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1027 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1040 ec99905_10398_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1040 ec99905_10398_1_1027 Bool.false Bool.false (ec99905_10398_1_2146 e)

private theorem ec99905_10398_1_2151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1054 ec99905_10398_1_1226) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2090 e (ec99905_10398_1_1745 e)

private theorem ec99905_10398_1_2152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1014) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1014 Bool.false (nat_lit 63) (ec99905_10398_1_2149 e)

private theorem ec99905_10398_1_2155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1213 ec99905_10398_1_1304) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1799 e ec_h0 (ec99905_10398_1_2088 e ec_h0)

private theorem ec99905_10398_1_2156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1191 e) (ec99905_10398_1_1178 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1896 e (ec99905_10398_1_2052 e)

private theorem ec99905_10398_1_2158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_762 ec99905_10398_1_1071) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2156 e (ec99905_10398_1_1613 e)

private theorem ec99905_10398_1_2159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_819 e) (ec99905_10398_1_772 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1667 e (ec99905_10398_1_2141 e)

private theorem ec99905_10398_1_2160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_935 ec99905_10398_1_1019) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2159 e (ec99905_10398_1_776 e)

private theorem ec99905_10398_1_2161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ n) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2100 e (ec99905_10398_1_1824 e)

private theorem ec99905_10398_1_2162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 264670000) ec99905_10398_1_669 (Nat.add (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Nat.mul (Nat.succ (nat_lit 12799)) (Nat.add (ec99905_10398_1_680 ec99905_10398_1_343) (Nat.add ec99905_10398_1_769 ec99905_10398_1_717))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2161 e (nat_lit 12799)

private theorem ec99905_10398_1_2163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264670000) ec99905_10398_1_669 (ec99905_10398_1_1517 e)) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) Bool.true → @LT.lt Real Real.instLT (ec99905_10398_1_872 e) (ec99905_10398_1_1076 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2162 e ((by decide +kernel))

private theorem ec99905_10398_1_2164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1228) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1228 Bool.false (nat_lit 12799) (ec99905_10398_1_2158 e)

private theorem ec99905_10398_1_2166 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1233) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1233 Bool.false (nat_lit 63) (ec99905_10398_1_2160 e)

private theorem ec99905_10398_1_2167 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_10398_1_1076 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_809 e) ec99905_10398_1_460) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_798 ec99905_10398_1_1042) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1857 e (ec99905_10398_1_2096 e)

private theorem ec99905_10398_1_2168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_10398_1_609 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_488 e) ec99905_10398_1_463) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1872 e (ec99905_10398_1_2102 e)

private theorem ec99905_10398_1_2172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1144 ec99905_10398_1_1386) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2010 e (ec99905_10398_1_2055 e)

private theorem ec99905_10398_1_2183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_712 ec99905_10398_1_1100) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2026 e (ec99905_10398_1_2084 e)

private theorem ec99905_10398_1_2185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1421 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1230 ec99905_10398_1_1421) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1230 ec99905_10398_1_1421 Bool.true Bool.false (ec99905_10398_1_2183 e)

private theorem ec99905_10398_1_2187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1303 ec99905_10398_1_1083) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2103 e (ec99905_10398_1_2046 e)

private theorem ec99905_10398_1_2188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1387 ec99905_10398_1_1447) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1387 ec99905_10398_1_1447 Bool.false Bool.false (ec99905_10398_1_2187 e)

private theorem ec99905_10398_1_2189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1150 ec99905_10398_1_1342) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1998 e (ec99905_10398_1_2151 e)

private theorem ec99905_10398_1_2190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_779 ec99905_10398_1_1036) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2168 e (ec99905_10398_1_1878 e ec_h0)

private theorem ec99905_10398_1_2191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.mul (Nat.succ (nat_lit 12799)) ec99905_10398_1_1193) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1550 e ec99905_10398_1_1193 Bool.true (nat_lit 12799) (ec99905_10398_1_2190 e ec_h0)

private theorem ec99905_10398_1_2192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1205 ec99905_10398_1_1217) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1205 ec99905_10398_1_1217 Bool.true Bool.false (ec99905_10398_1_2191 e ec_h0)

private theorem ec99905_10398_1_2193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1279 ec99905_10398_1_1074) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2128 e (ec99905_10398_1_2060 e)

private theorem ec99905_10398_1_2194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1372 ec99905_10398_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1372 ec99905_10398_1_1445 Bool.false Bool.false (ec99905_10398_1_2193 e)

private theorem ec99905_10398_1_2195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1037 ec99905_10398_1_1370) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2120 e (ec99905_10398_1_2089 e)

private theorem ec99905_10398_1_2196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1299 ec99905_10398_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2137 e (ec99905_10398_1_2069 e)

private theorem ec99905_10398_1_2197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1105 ec99905_10398_1_1418) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2057 e (ec99905_10398_1_2145 e ec_h0)

private theorem ec99905_10398_1_2198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1039 ec99905_10398_1_1367) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2127 e (ec99905_10398_1_2105 e)

private theorem ec99905_10398_1_2200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1099 ec99905_10398_1_1411) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2070 e (ec99905_10398_1_2155 e ec_h0)

private theorem ec99905_10398_1_2201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1310 ec99905_10398_1_1237) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2086 e (ec99905_10398_1_2166 e)

private theorem ec99905_10398_1_2202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1040 ec99905_10398_1_1027) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2150 e (ec99905_10398_1_2152 e)

private theorem ec99905_10398_1_2203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1468 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1286 ec99905_10398_1_1468) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1286 ec99905_10398_1_1468 Bool.false Bool.false (ec99905_10398_1_2202 e)

private theorem ec99905_10398_1_2204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1352 ec99905_10398_1_1443) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2125 e (ec99905_10398_1_2172 e)

private theorem ec99905_10398_1_2206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1365 ec99905_10398_1_1437) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2109 e (ec99905_10398_1_2189 e)

private theorem ec99905_10398_1_2207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1305 ec99905_10398_1_1425) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2101 e ec_h0 (ec99905_10398_1_2195 e)

private theorem ec99905_10398_1_2208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1466 ec99905_10398_1_1477) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1466 ec99905_10398_1_1477 Bool.true Bool.false (ec99905_10398_1_2207 e ec_h0)

private theorem ec99905_10398_1_2209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1300 ec99905_10398_1_1424) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2110 e ec_h0 (ec99905_10398_1_2198 e)

private theorem ec99905_10398_1_2210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1481 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1463 ec99905_10398_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1463 ec99905_10398_1_1481 Bool.true Bool.false (ec99905_10398_1_2209 e ec_h0)

private theorem ec99905_10398_1_2211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1298 ec99905_10398_1_1438) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2138 e (ec99905_10398_1_2196 e)

private theorem ec99905_10398_1_2215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1387 ec99905_10398_1_1447) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2188 e (ec99905_10398_1_2197 e ec_h0)

private theorem ec99905_10398_1_2216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1493 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1489 ec99905_10398_1_1493) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1489 ec99905_10398_1_1493 Bool.false Bool.true (ec99905_10398_1_2215 e ec_h0)

private theorem ec99905_10398_1_2217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1230 ec99905_10398_1_1421) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2185 e (ec99905_10398_1_2201 e)

private theorem ec99905_10398_1_2218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1458 ec99905_10398_1_1490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1458 ec99905_10398_1_1490 Bool.true Bool.false (ec99905_10398_1_2217 e)

private theorem ec99905_10398_1_2219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1372 ec99905_10398_1_1445) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2194 e (ec99905_10398_1_2200 e ec_h0)

private theorem ec99905_10398_1_2220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1499 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1487 ec99905_10398_1_1499) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1487 ec99905_10398_1_1499 Bool.false Bool.true (ec99905_10398_1_2219 e ec_h0)

private theorem ec99905_10398_1_2222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1463 ec99905_10398_1_1481) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2210 e ec_h0 (ec99905_10398_1_2204 e)

private theorem ec99905_10398_1_2223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1286 ec99905_10398_1_1468) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2203 e (ec99905_10398_1_2211 e)

private theorem ec99905_10398_1_2224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) ec99905_10398_1_1577 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1538 e) (Nat.add ec99905_10398_1_1516 ec99905_10398_1_1577) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1543 e ec99905_10398_1_1516 ec99905_10398_1_1577 Bool.true Bool.true (ec99905_10398_1_2222 e ec_h0)

private theorem ec99905_10398_1_2225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1466 ec99905_10398_1_1477) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2208 e ec_h0 (ec99905_10398_1_2206 e)

private theorem ec99905_10398_1_2226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) ec99905_10398_1_1561 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1525 e) (Nat.add ec99905_10398_1_1514 ec99905_10398_1_1561) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1534 e ec99905_10398_1_1514 ec99905_10398_1_1561 Bool.true Bool.true (ec99905_10398_1_2225 e ec_h0)

private theorem ec99905_10398_1_2227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1458 ec99905_10398_1_1490) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2218 e (ec99905_10398_1_2223 e)

private theorem ec99905_10398_1_2228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1521 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1518 ec99905_10398_1_1521) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1518 ec99905_10398_1_1521 Bool.true Bool.true (ec99905_10398_1_2227 e)

private theorem ec99905_10398_1_2229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_466 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_91 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_837 e ec_h0

private theorem ec99905_10398_1_2230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (ec99905_10398_1_108 e) (ec99905_10398_1_1236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e) h

private theorem ec99905_10398_1_2231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_10398_1_171 e) (ec99905_10398_1_1236 e) (ec99905_10398_1_2230 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) (ec99905_10398_1_916 e ec_h0) (ec99905_10398_1_946 e)) (ec99905_10398_1_2229 e ec_h0))

private theorem ec99905_10398_1_2232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_1236 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ ec99905_10398_1_2231 e ec_h0 h

private theorem ec99905_10398_1_2233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e)) ↦ ec99905_10398_1_1072 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_10398_1_1070 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1185 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_591 e) (ec99905_10398_1_1068 e)).2.2.2.2.2.1 (ec99905_10398_1_561 e).1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1236 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_10398_1_1223 e).2 h_1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_171 e) (ec99905_10398_1_1236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_512 e) (ec99905_10398_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_464 e) (ec99905_10398_1_512 e) (ec99905_10398_1_122 e ec99905_10398_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1 (ec99905_10398_1_946 e)) (ec99905_10398_1_2229 e ec_h0)) (ec99905_10398_1_2230 e h)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_10398_1_1192 e) (ec99905_10398_1_1188 e) (ec99905_10398_1_1442 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 (ec99905_10398_1_1188 e) (ec99905_10398_1_1185 e) (ec99905_10398_1_1162 e))))

private theorem ec99905_10398_1_2234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) → Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.Tile e (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.instFintypeTile (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) e))) (Real.exp (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (@Nat.cast Real Real.instNatCast (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 7) (@instOfNatAtLeastTwo Real (nat_lit 7) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))))) (OAI.NumberTheory.Transcendence.Mobile.Config.frameBound (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OfNat.ofNat Real (nat_lit 5) (@instOfNatAtLeastTwo Real (nat_lit 5) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) (h_1 : Not (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e) (fun (h_2 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1192 e)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 259498800) ec99905_10398_1_665 (ec99905_10398_1_1520 e) (Nat.add ec99905_10398_1_1516 ec99905_10398_1_1577) (ec99905_10398_1_2224 e ec_h0 (ec99905_10398_1_2220 e ec_h0 (ec99905_10398_1_1543 e ec99905_10398_1_1453 ec99905_10398_1_1444 Bool.true Bool.true (ec99905_10398_1_2136 e ec_h0 (ec99905_10398_1_1543 e ec99905_10398_1_1194 ec99905_10398_1_1234 Bool.true Bool.false (ec99905_10398_1_1550 e ec99905_10398_1_1181 Bool.true (nat_lit 3199) (ec99905_10398_1_1826 e (ec99905_10398_1_2232 e ec_h0 h_1))) (ec99905_10398_1_2164 e))) (ec99905_10398_1_1831 e ec_h0 (ec99905_10398_1_2192 e ec_h0 (ec99905_10398_1_1550 e ec99905_10398_1_1206 Bool.false (nat_lit 12799) (ec99905_10398_1_2167 e (ec99905_10398_1_1095 e (ec99905_10398_1_799 e) (ec99905_10398_1_2233 e ec_h0 h_1 h_2) (ec99905_10398_1_2025 e (ec99905_10398_1_2228 e (ec99905_10398_1_2214_s841 e ec_h0 (ec99905_10398_1_1571 e ec99905_10398_1_1323 ec99905_10398_1_1439 Bool.true Bool.true (ec99905_10398_1_2176_s841 e ec_h0 h (ec99905_10398_1_1570 e ec99905_10398_1_1141 Bool.true (nat_lit 56) (ec99905_10398_1_2002 e (ec99905_10398_1_1072 e (ec99905_10398_1_662 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_10398_1_1070 e (ec99905_10398_1_662 e)) (ec99905_10398_1_1076 e) (ec99905_10398_1_872 e) (ec99905_10398_1_1095 e (ec99905_10398_1_643 e) (ec99905_10398_1_2233 e ec_h0 h_1 h_2)) (ec99905_10398_1_2163 e (ec99905_10398_1_2226 e ec_h0 (ec99905_10398_1_2216 e ec_h0 (ec99905_10398_1_1534 e ec99905_10398_1_1403 ec99905_10398_1_1449 Bool.true Bool.false (ec99905_10398_1_2126 e ec_h0 (ec99905_10398_1_1535 e ec99905_10398_1_1186 Bool.true (nat_lit 3199) (ec99905_10398_1_1816 e (ec99905_10398_1_2232 e ec_h0 h_1)))) (ec99905_10398_1_2212_s841 e ec_h0)))))))))) (ec99905_10398_1_2221_s841 e ec_h0))))))))))))) ((by decide +kernel))) fun (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 6549405704) ec99905_10398_1_102 (ec99905_10398_1_1258 e) (Nat.add ec99905_10398_1_652 ec99905_10398_1_658) (ec99905_10398_1_1290 e ec99905_10398_1_652 ec99905_10398_1_658 Bool.true Bool.true (ec99905_10398_1_1290 e ec99905_10398_1_500 ec99905_10398_1_324 Bool.true Bool.false (ec99905_10398_1_1291 e (ec99905_10398_1_1192 e) ec99905_10398_1_191 ec99905_10398_1_319 ec99905_10398_1_287 (ec99905_10398_1_1289 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1283 e) ec99905_10398_1_86 ec99905_10398_1_213 (nat_lit 1637351424) (ec99905_10398_1_1289 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704)) (ec99905_10398_1_1488 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 6553862148) ec99905_10398_1_105 (ec99905_10398_1_1394 e) (Nat.add ec99905_10398_1_541 ec99905_10398_1_647) (ec99905_10398_1_1192 e) ec99905_10398_1_191 (ec99905_10398_1_132 ec99905_10398_1_13) ec99905_10398_1_288 (ec99905_10398_1_1400 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_10398_1_1397 e) ec99905_10398_1_158 ec99905_10398_1_288 (ec99905_10398_1_1410 e (nat_lit 1637351424) (ec99905_10398_1_1580 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1397 e) ec99905_10398_1_541 ec99905_10398_1_647 Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1397 e) ec99905_10398_1_497 Bool.true (nat_lit 65535) (ec99905_10398_1_1404 e ec99905_10398_1_144 (ec99905_10398_1_1200 e) ec99905_10398_1_253 ec99905_10398_1_305 (ec99905_10398_1_1405 e ec99905_10398_1_86 ec99905_10398_1_210 (nat_lit 25000) (ec99905_10398_1_1396 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6553862148)) (ec99905_10398_1_1557 e))) (ec99905_10398_1_1400 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 400020) ec99905_10398_1_111 (ec99905_10398_1_1408 e) (Nat.add ec99905_10398_1_457 ec99905_10398_1_523) ec99905_10398_1_144 (ec99905_10398_1_1200 e) (Nat.mul (nat_lit 25000) ec99905_10398_1_190) (ec99905_10398_1_155 ec99905_10398_1_54) (ec99905_10398_1_1417 e ec99905_10398_1_86 ec99905_10398_1_190 (nat_lit 25000) (ec99905_10398_1_1413 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020)) (ec99905_10398_1_1560 e))) (ec99905_10398_1_1412 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e)) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1415 e) ec99905_10398_1_457 ec99905_10398_1_523 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1415 e) ec99905_10398_1_150 (ec99905_10398_1_1241 e) ec99905_10398_1_261 ec99905_10398_1_254 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1415 e) ec99905_10398_1_86 ec99905_10398_1_182 (nat_lit 100000) (ec99905_10398_1_1412 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400020)) (ec99905_10398_1_1560 e))) (ec99905_10398_1_1413 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec99905_10398_1_150 (ec99905_10398_1_227 e) (ec99905_10398_1_1241 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_10398_1_150 (ec99905_10398_1_491 e) (ec99905_10398_1_227 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_10398_1_118 (ec99905_10398_1_808 e) (Nat.add ec99905_10398_1_537 ec99905_10398_1_531) ec99905_10398_1_150 (ec99905_10398_1_491 e) (Nat.mul (nat_lit 100000) ec99905_10398_1_196) (ec99905_10398_1_165 ec99905_10398_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_873 e) ec99905_10398_1_86 ec99905_10398_1_196 (nat_lit 100000) (ec99905_10398_1_886 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_10398_1_1369 e))) (ec99905_10398_1_882 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_873 e) ec99905_10398_1_537 ec99905_10398_1_531 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_873 e) ec99905_10398_1_495 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_873 e) ec99905_10398_1_146 (ec99905_10398_1_137 e) ec99905_10398_1_255 ec99905_10398_1_320 (ec99905_10398_1_894 e ec99905_10398_1_86 ec99905_10398_1_174 (nat_lit 100) (ec99905_10398_1_882 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_10398_1_1369 e))) (ec99905_10398_1_886 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e)) (ec99905_10398_1_1343 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_873 e) (ec99905_10398_1_235 e) (ec99905_10398_1_491 e) ec99905_10398_1_361 ec99905_10398_1_271 (ec99905_10398_1_894 e (ec99905_10398_1_137 e) ec99905_10398_1_323 (nat_lit 1000) (ec99905_10398_1_882 e ec99905_10398_1_78 (ec99905_10398_1_137 e) (ec99905_10398_1_671 e) (ec99905_10398_1_887 e))) (ec99905_10398_1_886 e ec99905_10398_1_15 (ec99905_10398_1_491 e) ec99905_10398_1_257 (ec99905_10398_1_1265 e)) (ec99905_10398_1_384 e)))) (ec99905_10398_1_1599 e ec_h0)) (ec99905_10398_1_2231 e ec_h0 h_1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1415 e) (ec99905_10398_1_1241 e) (ec99905_10398_1_1207 e) ec99905_10398_1_274 ec99905_10398_1_342 (ec99905_10398_1_1412 e ec99905_10398_1_0 (ec99905_10398_1_1241 e) ec99905_10398_1_240 (ec99905_10398_1_1504 e)) (ec99905_10398_1_1417 e (ec99905_10398_1_1200 e) ec99905_10398_1_333 (nat_lit 4) (ec99905_10398_1_1413 e ec99905_10398_1_54 (ec99905_10398_1_1200 e) (ec99905_10398_1_1263 e) (ec99905_10398_1_1416 e))) (ec99905_10398_1_1224 e)))))) (ec99905_10398_1_1404 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_10398_1_1200 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_10398_1_1196 e) ec99905_10398_1_140) ec99905_10398_1_348 ec99905_10398_1_448 (ec99905_10398_1_1405 e (ec99905_10398_1_1200 e) ec99905_10398_1_315 (nat_lit 65536) (ec99905_10398_1_1396 e ec99905_10398_1_53 (ec99905_10398_1_1200 e) (ec99905_10398_1_1235 e) (ec99905_10398_1_1398 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1397 e) (ec99905_10398_1_1196 e) ec99905_10398_1_140 ec99905_10398_1_279 ec99905_10398_1_267 (ec99905_10398_1_1396 e ec99905_10398_1_13 (ec99905_10398_1_1192 e) ec99905_10398_1_290 (ec99905_10398_1_1500 e)) (ec99905_10398_1_1410 e (nat_lit 1048576) (ec99905_10398_1_1580 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_10398_1_1192 e)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero h)))))) (ec99905_10398_1_1294 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 (nat_lit 0) ec99905_10398_1_284 (ec99905_10398_1_1292 e) (ec99905_10398_1_1285 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)) ec99905_10398_1_295)) (ec99905_10398_1_1290 e ec99905_10398_1_338 ec99905_10398_1_501 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1283 e) ec99905_10398_1_247 Bool.true (nat_lit 1637351423) (ec99905_10398_1_1291 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_203 (ec99905_10398_1_1292 e) (ec99905_10398_1_1285 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6549405704)) (ec99905_10398_1_1488 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_10398_1_1294 e ec99905_10398_1_156 (ec99905_10398_1_1192 e) ec99905_10398_1_282 ec99905_10398_1_332 (ec99905_10398_1_1289 e ec99905_10398_1_12 ec99905_10398_1_156 ec99905_10398_1_264 (ec99905_10398_1_1462 e)) (ec99905_10398_1_1285 e ec99905_10398_1_64 (ec99905_10398_1_1192 e) ec99905_10398_1_470 (ec99905_10398_1_1287 e)) (ec99905_10398_1_133 (ec99905_10398_1_1184 e) ((ec99905_10398_1_1179 e).2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revEq' (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_1184 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_1184 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec99905_10398_1_1192 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_10398_1_1184 e)).1 (ec99905_10398_1_1179 e).1) h))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma alphabet_cost_s841_oai :
    log ((Fintype.card (e.Tile (7*e.frameBound)) ^ e.recipe.length : ℕ) : ℝ)^4 ≤ log e.k := by
  rw [recipe_length_s841]
  have h := e.card_tile (r := 7 * e.frameBound) (by unfold Config.frameBound; positivity)
  exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec99905_10398_1_1236 e) (ec99905_10398_1_108 e)) (ec99905_10398_1_2234 e ec_h0 h)))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841_oai
