-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2064_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:06:45.448466+00:00
-- url     : https://prove2.me/submissions/615df2d9-1443-41cf-9024-167b9ca35181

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
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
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
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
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
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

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

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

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

private theorem ec99905_8828_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_8828_1_19 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 10)

private theorem ec99905_8828_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).2

private theorem ec99905_8828_1_30 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_6 e ec_h0).1

private theorem ec99905_8828_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).2

private theorem ec99905_8828_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_29 e ec_h0).1

private theorem ec99905_8828_1_40 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).2

private theorem ec99905_8828_1_41 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_32 e ec_h0).1

private theorem ec99905_8828_1_55 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec99905_8828_1_86 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_72 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_102 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 25) (nat_lit 2) (nat_lit 5) ((by decide +kernel))

private theorem ec99905_8828_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8828_1_72 e)

private theorem ec99905_8828_1_114 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_8828_1_105 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_8828_1_105 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_8828_1_105

private theorem ec99905_8828_1_159 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_8828_1_160 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel))

private theorem ec99905_8828_1_161 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).2

private theorem ec99905_8828_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_8828_1_54 e)) (@Nat.cast Real Real.instNatCast (ec99905_8828_1_1 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec99905_8828_1_54 e) (ec99905_8828_1_1 e) (ec99905_8828_1_40 e ec_h0).2

private theorem ec99905_8828_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_111 e ec99905_8828_1_50 ((by decide +kernel))

private theorem ec99905_8828_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (ec99905_8828_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_8828_1_41 e ec_h0)

private theorem ec99905_8828_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_111 e ec99905_8828_1_44 ((by decide +kernel))).2

private theorem ec99905_8828_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LE.le Real Real.instLE (ec99905_8828_1_66 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8828_1_66 e) ec99905_8828_1_48 ((by decide +kernel))).2

private theorem ec99905_8828_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_190 e).2

private theorem ec99905_8828_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_197 e).2.1

private theorem ec99905_8828_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_198 e).2.1

private theorem ec99905_8828_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_196 e).2.1

private theorem ec99905_8828_1_228 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_8828_1_222)) ec99905_8828_1_222) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_8828_1_222

private theorem ec99905_8828_1_233 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_8828_1_222) :=
  ec99905_8828_1_228.1

private theorem ec99905_8828_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_227 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_227 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_8828_1_227 e)

private theorem ec99905_8828_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_8828_1_252 e)

private theorem ec99905_8828_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_8828_1_252 e))) (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).2

private theorem ec99905_8828_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_8828_1_252 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_271 e).1

private theorem ec99905_8828_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec99905_8828_1_95 (ec99905_8828_1_99 e)) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_8828_1_95 (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_8828_1_53)

private theorem ec99905_8828_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)

private theorem ec99905_8828_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_302 e).2.2.2.2

private theorem ec99905_8828_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_255 e) → @LE.le Real Real.instLE (ec99905_8828_1_255 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_303 e).2.2.2.2

private theorem ec99905_8828_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_257 e) → @LE.le Real Real.instLE (ec99905_8828_1_257 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8828_1_72 e) (ec99905_8828_1_257 e)

private theorem ec99905_8828_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_252 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_8828_1_252 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_8828_1_66 e) ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_8828_1_385 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_386 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_57 ec99905_8828_1_356 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_388 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_57 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356

private theorem ec99905_8828_1_395 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_8828_1_387

private theorem ec99905_8828_1_396 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_8828_1_387 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_8828_1_387

private theorem ec99905_8828_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_46 (ec99905_8828_1_372 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_46 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e)

private theorem ec99905_8828_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_267 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_33 e ec_h0) (ec99905_8828_1_273 e)

private theorem ec99905_8828_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_72 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_267 e) (ec99905_8828_1_72 e) (ec99905_8828_1_273 e) (ec99905_8828_1_33 e ec_h0)

private theorem ec99905_8828_1_540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_75 (ec99905_8828_1_476 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_75 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e)

private theorem ec99905_8828_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_552 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_552 e)

private theorem ec99905_8828_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_99 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_98 (ec99905_8828_1_99 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_98 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_8828_1_98 ec99905_8828_1_61 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_8828_1_59))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_8828_1_59 (ec99905_8828_1_54 e) (ec99905_8828_1_40 e ec_h0).1).1

private theorem ec99905_8828_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_50) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_198 e).1 (ec99905_8828_1_512 e ec_h0)

private theorem ec99905_8828_1_634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_335 e) ec99905_8828_1_246) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec99905_8828_1_335 e) ec99905_8828_1_246 Bool.false (nat_lit 1) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec99905_8828_1_217 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 10)))

private theorem ec99905_8828_1_642 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_332 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_8828_1_314 e) (ec99905_8828_1_332 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec99905_8828_1_201 e) (ec99905_8828_1_9 e))

private theorem ec99905_8828_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_124 (ec99905_8828_1_641 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_124 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)

private theorem ec99905_8828_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_8828_1_99 e) (ec99905_8828_1_66 e) (ec99905_8828_1_179 e ec_h0) (ec99905_8828_1_565 e ec_h0)

private theorem ec99905_8828_1_687 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_688 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_678 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_691 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_678 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_678 e)

private theorem ec99905_8828_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_51 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_51 (ec99905_8828_1_712 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_51 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)

private theorem ec99905_8828_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_728 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_728 e)

private theorem ec99905_8828_1_730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_728 e)

private theorem ec99905_8828_1_749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_302 e).1 ((ec99905_8828_1_196 e).1 (ec99905_8828_1_512 e ec_h0)) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_303 e).1 (ec99905_8828_1_606 e ec_h0) (ec99905_8828_1_194 e ec_h0)

private theorem ec99905_8828_1_755 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_138 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386

private theorem ec99905_8828_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_99 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 200) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8828_1_257 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 1) (ec99905_8828_1_289 e) ((by decide +kernel))).1 (ec99905_8828_1_565 e ec_h0)

private theorem ec99905_8828_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_17 (ec99905_8828_1_304 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e)

private theorem ec99905_8828_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (b : Real), (@LE.le Real Real.instLE (ec99905_8828_1_804 e) b → False) → @LT.lt Real Real.instLT b (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8828_1_804 e)

private theorem ec99905_8828_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) ec99905_8828_1_122 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) ec99905_8828_1_218 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) (Nat.add ec99905_8828_1_122 ec99905_8828_1_218) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_728 e) ec99905_8828_1_122 ec99905_8828_1_218

private theorem ec99905_8828_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_312 e).2.2.2.2.2.2.1 (ec99905_8828_1_749 e ec_h0)

private theorem ec99905_8828_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_255 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_255 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_315 e).2.2.2.2.2.2.1 (ec99905_8828_1_750 e ec_h0)

private theorem ec99905_8828_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_314 e) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_804 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_314 e) → @LE.le Real Real.instLE (ec99905_8828_1_314 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_804 e) → @LE.le Real Real.instLE (ec99905_8828_1_804 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_8828_1_314 e) (ec99905_8828_1_804 e)).2.2.2.2.2

private theorem ec99905_8828_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_56 (ec99905_8828_1_370 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)

private theorem ec99905_8828_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_85 ec99905_8828_1_446 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)

private theorem ec99905_8828_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) ec99905_8828_1_22 ec99905_8828_1_151 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_553 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)

private theorem ec99905_8828_1_987 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_335 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec99905_8828_1_524 e) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 10) (ec99905_8828_1_634 e) ((by decide +kernel))).1 (ec99905_8828_1_749 e ec_h0)

private theorem ec99905_8828_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_51 ec99905_8828_1_23) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_727 e ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e)

private theorem ec99905_8828_1_994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_23 (ec99905_8828_1_360 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e)

private theorem ec99905_8828_1_1017 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_52 ec99905_8828_1_270 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)

private theorem ec99905_8828_1_1028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e)) (ec99905_8828_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_51 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_724 e (nat_lit 1) (ec99905_8828_1_335 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_8828_1_994 e)

private theorem ec99905_8828_1_1043 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) ec99905_8828_1_28 ec99905_8828_1_155 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_680 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)

private theorem ec99905_8828_1_1055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_124 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_682 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e)

private theorem ec99905_8828_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_332 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_353 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec99905_8828_1_332 e) (ec99905_8828_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_8828_1_72 e) (ec99905_8828_1_227 e) (ec99905_8828_1_257 e) (ec99905_8828_1_332 e) (ec99905_8828_1_353 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_8828_1_174 e (ec99905_8828_1_227 e)) (ec99905_8828_1_332 e) (ec99905_8828_1_398 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_72 e) (ec99905_8828_1_227 e) (ec99905_8828_1_220 e) (ec99905_8828_1_336 e) (ec99905_8828_1_398 e) (ec99905_8828_1_86 e) (ec99905_8828_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_8828_1_72 e) ec99905_8828_1_61 (ec99905_8828_1_336 e) (ec99905_8828_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_8828_1_336 e)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_8828_1_227 e) (ec99905_8828_1_72 e) (ec99905_8828_1_336 e) (ec99905_8828_1_220 e) (ec99905_8828_1_398 e) (ec99905_8828_1_243 e) (ec99905_8828_1_86 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_8828_1_72 e) (ec99905_8828_1_336 e) ec99905_8828_1_61 (ec99905_8828_1_336 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_8828_1_336 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_8828_1_353 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec99905_8828_1_53 (ec99905_8828_1_54 e)))

private theorem ec99905_8828_1_1145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_728 e) (Nat.add ec99905_8828_1_83 ec99905_8828_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_728 e) (ec99905_8828_1_335 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_524 e)) ec99905_8828_1_83 ec99905_8828_1_137 (ec99905_8828_1_727 e (nat_lit 1) (ec99905_8828_1_335 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec99905_8828_1_994 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_728 e) (ec99905_8828_1_524 e) ec99905_8828_1_128 (nat_lit 10) (ec99905_8828_1_724 e ec99905_8828_1_23 (ec99905_8828_1_524 e) (ec99905_8828_1_360 e) (ec99905_8828_1_725 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_524 e) (ec99905_8828_1_335 e) Bool.false (nat_lit 1) (nat_lit 9) (ec99905_8828_1_634 e))

private theorem ec99905_8828_1_1171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_324 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_8828_1_324 e).1 (ec99905_8828_1_512 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (Nat.add ec99905_8828_1_178 ec99905_8828_1_215) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_257 e) (nat_lit 0) (ec99905_8828_1_64 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_414 e)) (ec99905_8828_1_415 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_414 e) ec99905_8828_1_178 ec99905_8828_1_215 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_414 e) ec99905_8828_1_149 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_414 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_99 e) (nat_lit 0) ec99905_8828_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_414 e)) (ec99905_8828_1_417 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e)) (ec99905_8828_1_565 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_414 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_8828_1_99 e)) (ec99905_8828_1_257 e) ec99905_8828_1_141 ec99905_8828_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_414 e) (ec99905_8828_1_99 e) ec99905_8828_1_126 (nat_lit 200) (ec99905_8828_1_415 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e))) (ec99905_8828_1_417 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_257 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_8828_1_289 e))))))

private theorem ec99905_8828_1_1175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_451 (ec99905_8828_1_1166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29014219596964123914093895680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29014219596964123914093895680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29014219596964123914093895680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)

private theorem ec99905_8828_1_1179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_1174 e)

private theorem ec99905_8828_1_1190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_61 ec99905_8828_1_474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_61 ec99905_8828_1_474

private theorem ec99905_8828_1_1191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_238 ec99905_8828_1_519 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_238) (Nat.mul n ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_238 ec99905_8828_1_519

private theorem ec99905_8828_1_1192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_37 ec99905_8828_1_707 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_37) (Nat.mul n ec99905_8828_1_707) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_37 ec99905_8828_1_707

private theorem ec99905_8828_1_1203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_438 (ec99905_8828_1_1149 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e)

private theorem ec99905_8828_1_1210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_422 (ec99905_8828_1_1146 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)

private theorem ec99905_8828_1_1211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_422) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)

private theorem ec99905_8828_1_1221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_34) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_412) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_412 (ec99905_8828_1_1143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_412 ec99905_8828_1_34 (ec99905_8828_1_1143 e) (ec99905_8828_1_1210 e)

private theorem ec99905_8828_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_328 (ec99905_8828_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (Nat.add ec99905_8828_1_450 ec99905_8828_1_436) ec99905_8828_1_328 (ec99905_8828_1_286 e) (Nat.add ec99905_8828_1_170 ec99905_8828_1_200) (ec99905_8828_1_136 ec99905_8828_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_678 e) ec99905_8828_1_110 ec99905_8828_1_256 ec99905_8828_1_170 ec99905_8828_1_200 (ec99905_8828_1_682 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (ec99905_8828_1_688 e ec99905_8828_1_238 ec99905_8828_1_186 (nat_lit 64) (ec99905_8828_1_682 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)))) (ec99905_8828_1_685 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_691 e ec99905_8828_1_450 ec99905_8828_1_436 Bool.true Bool.true (ec99905_8828_1_691 e ec99905_8828_1_213 ec99905_8828_1_343 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_184 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_171 (nat_lit 0) (ec99905_8828_1_685 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_678 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_8828_1_692 e ec99905_8828_1_323 Bool.true (nat_lit 63) (ec99905_8828_1_690 e ec99905_8828_1_253 ec99905_8828_1_90 ec99905_8828_1_205 ec99905_8828_1_177 (ec99905_8828_1_687 e ec99905_8828_1_238 ec99905_8828_1_182 (nat_lit 10) (ec99905_8828_1_685 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e))) (ec99905_8828_1_688 e ec99905_8828_1_61 ec99905_8828_1_142 (nat_lit 7) (ec99905_8828_1_1055 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (Nat.add ec99905_8828_1_148 ec99905_8828_1_120) ec99905_8828_1_253 ec99905_8828_1_90 (Nat.mul (nat_lit 10) ec99905_8828_1_117) (Nat.mul (nat_lit 7) ec99905_8828_1_88) (ec99905_8828_1_396 ec99905_8828_1_238 ec99905_8828_1_117 (nat_lit 10) (ec99905_8828_1_388 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_395 ec99905_8828_1_61 ec99905_8828_1_88 (nat_lit 7) (ec99905_8828_1_385 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8828_1_387 ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_148 ec99905_8828_1_120 (ec99905_8828_1_395 ec99905_8828_1_238 ec99905_8828_1_121 (nat_lit 100) (ec99905_8828_1_385 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_396 ec99905_8828_1_61 ec99905_8828_1_87 (nat_lit 70) (ec99905_8828_1_388 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_8828_1_691 e ec99905_8828_1_342 ec99905_8828_1_193 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_317 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_107 (ec99905_8828_1_286 e) ec99905_8828_1_169 ec99905_8828_1_203 (ec99905_8828_1_687 e ec99905_8828_1_61 ec99905_8828_1_157 (nat_lit 100000) (ec99905_8828_1_685 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e))) (ec99905_8828_1_682 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (Nat.add ec99905_8828_1_301 ec99905_8828_1_299) ec99905_8828_1_107 (ec99905_8828_1_286 e) (Nat.mul (nat_lit 100000) ec99905_8828_1_116) (ec99905_8828_1_97 ec99905_8828_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_552 e) ec99905_8828_1_61 ec99905_8828_1_116 (nat_lit 100000) (ec99905_8828_1_547 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_549 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_552 e) ec99905_8828_1_301 ec99905_8828_1_299 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_552 e) ec99905_8828_1_287 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_552 e) ec99905_8828_1_105 (ec99905_8828_1_93 e) ec99905_8828_1_146 ec99905_8828_1_167 (ec99905_8828_1_554 e ec99905_8828_1_61 ec99905_8828_1_113 (nat_lit 100) (ec99905_8828_1_549 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_547 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)) (ec99905_8828_1_114 ec99905_8828_1_245 (ec99905_8828_1_93 e) (ec99905_8828_1_114 ec99905_8828_1_222 ec99905_8828_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_222 ec99905_8828_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8828_1_222 ec99905_8828_1_61 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_245 ec99905_8828_1_222 ec99905_8828_1_228.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8828_1_232 (ec99905_8828_1_66 e) (ec99905_8828_1_30 e ec_h0) ec99905_8828_1_233)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_552 e) (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_183 ec99905_8828_1_150 (ec99905_8828_1_554 e (ec99905_8828_1_93 e) ec99905_8828_1_173 (nat_lit 1000) (ec99905_8828_1_549 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e))) (ec99905_8828_1_547 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (ec99905_8828_1_209 e)))))) (ec99905_8828_1_692 e ec99905_8828_1_172 Bool.true (nat_lit 999551) (ec99905_8828_1_690 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_678 e)) (ec99905_8828_1_1055 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_8828_1_1226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_38 ec99905_8828_1_482 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_715 ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e ec99905_8828_1_69 ec99905_8828_1_38 ec99905_8828_1_715 ec99905_8828_1_482 (ec99905_8828_1_1192 e (nat_lit 1) (ec99905_8828_1_1211 e))

private theorem ec99905_8828_1_1230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_31 ec99905_8828_1_709 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_714 ec99905_8828_1_709) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e ec99905_8828_1_68 ec99905_8828_1_31 ec99905_8828_1_714 ec99905_8828_1_709 (ec99905_8828_1_1192 e (nat_lit 3) (ec99905_8828_1_1211 e))

private theorem ec99905_8828_1_1231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101) (ec99905_8828_1_286 e) ec99905_8828_1_328 (ec99905_8828_1_55 (nat_lit 64) (ec99905_8828_1_252 e) ec99905_8828_1_61 ((ec99905_8828_1_197 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_232 (ec99905_8828_1_66 e) ec99905_8828_1_233 (ec99905_8828_1_30 e ec_h0)))) (ec99905_8828_1_1225 e ec_h0)

private theorem ec99905_8828_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8828_1_252 e) ec99905_8828_1_101 (ec99905_8828_1_1231 e ec_h0)

private theorem ec99905_8828_1_1240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_153 ec99905_8828_1_926 → @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_34 ec99905_8828_1_153 ec99905_8828_1_702 ec99905_8828_1_926 (ec99905_8828_1_1222 e)

private theorem ec99905_8828_1_1247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_389 (ec99905_8828_1_1138 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_389) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_389 (ec99905_8828_1_135 e) (ec99905_8828_1_1138 e) (ec99905_8828_1_1223 e)

private theorem ec99905_8828_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_93 e) ec99905_8828_1_609 → @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) ec99905_8828_1_696 ec99905_8828_1_609 (ec99905_8828_1_1248 e)

private theorem ec99905_8828_1_1265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_34 ec99905_8828_1_705 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_698 ec99905_8828_1_705) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_135 e) ec99905_8828_1_34 ec99905_8828_1_698 ec99905_8828_1_705 (ec99905_8828_1_1249 e)

private theorem ec99905_8828_1_1266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_714 ec99905_8828_1_709) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1230 e (ec99905_8828_1_1176 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e))

private theorem ec99905_8828_1_1278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_275 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_382) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_382 (ec99905_8828_1_1120 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_382 (ec99905_8828_1_275 e) (ec99905_8828_1_1120 e) (ec99905_8828_1_1247 e)

private theorem ec99905_8828_1_1293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_181 e) ec99905_8828_1_903 → @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) ec99905_8828_1_683 ec99905_8828_1_903 (ec99905_8828_1_1278 e)

private theorem ec99905_8828_1_1298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_361 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_376) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_376 (ec99905_8828_1_1114 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_376 (ec99905_8828_1_361 e) (ec99905_8828_1_1114 e) (ec99905_8828_1_1280 e)

private theorem ec99905_8828_1_1319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_340 e) ec99905_8828_1_895 → @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) ec99905_8828_1_671 ec99905_8828_1_895 (ec99905_8828_1_1299 e)

private theorem ec99905_8828_1_1327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_362 (ec99905_8828_1_1095 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_280 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_280 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_362) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_362 (ec99905_8828_1_280 e) (ec99905_8828_1_1095 e) (ec99905_8828_1_1300 e)

private theorem ec99905_8828_1_1348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_47 e) ec99905_8828_1_640 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e)) (Nat.add ec99905_8828_1_665 ec99905_8828_1_640) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_280 e) (ec99905_8828_1_47 e) ec99905_8828_1_665 ec99905_8828_1_640 (ec99905_8828_1_1329 e)

private theorem ec99905_8828_1_1349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_133 e) ec99905_8828_1_653 → @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) ec99905_8828_1_668 ec99905_8828_1_653 (ec99905_8828_1_1328 e)

private theorem ec99905_8828_1_1354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_346 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_359 (ec99905_8828_1_1091 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_346 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_359) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_359 (ec99905_8828_1_346 e) (ec99905_8828_1_1091 e) (ec99905_8828_1_1327 e)

private theorem ec99905_8828_1_1373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_698 ec99905_8828_1_705) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1265 e (ec99905_8828_1_1221 e)

private theorem ec99905_8828_1_1380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_262 ec99905_8828_1_534 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_346 e) ec99905_8828_1_262) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_346 e) ec99905_8828_1_262 ec99905_8828_1_663 ec99905_8828_1_534 (ec99905_8828_1_1354 e)

private theorem ec99905_8828_1_1386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_316 e) ec99905_8828_1_880 → @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) ec99905_8828_1_661 ec99905_8828_1_880 (ec99905_8828_1_1356 e)

private theorem ec99905_8828_1_1388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_349 (ec99905_8828_1_1084 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_347 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_347 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_349) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_349 (ec99905_8828_1_347 e) (ec99905_8828_1_1084 e) (ec99905_8828_1_1355 e)

private theorem ec99905_8828_1_1403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1240 e (ec99905_8828_1_1266 e)

private theorem ec99905_8828_1_1404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_702 ec99905_8828_1_926) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1403 e ec99905_8828_1_159

private theorem ec99905_8828_1_1412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_361 e) ec99905_8828_1_672 → @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) ec99905_8828_1_650 ec99905_8828_1_672 (ec99905_8828_1_1390 e)

private theorem ec99905_8828_1_1422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_339) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_339 (ec99905_8828_1_1081 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_339 (ec99905_8828_1_109 e) (ec99905_8828_1_1081 e) (ec99905_8828_1_1388 e)

private theorem ec99905_8828_1_1435 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_988) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_988 Bool.false (nat_lit 65535999) (ec99905_8828_1_1404 e)

private theorem ec99905_8828_1_1447 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec99905_8828_1_109 e)) (Nat.mul (nat_lit 3) ec99905_8828_1_643) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e (ec99905_8828_1_109 e) ec99905_8828_1_643 (nat_lit 3) (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1448 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 10) ec99905_8828_1_648) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_109 e) ec99905_8828_1_648 (nat_lit 10) (ec99905_8828_1_1423 e)

private theorem ec99905_8828_1_1449 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_275 e) ec99905_8828_1_681 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_643 ec99905_8828_1_681) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_109 e) (ec99905_8828_1_275 e) ec99905_8828_1_643 ec99905_8828_1_681 (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1459 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_322 (ec99905_8828_1_1078 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1460 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_322) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_322 (ec99905_8828_1_47 e) (ec99905_8828_1_1078 e) (ec99905_8828_1_1424 e)

private theorem ec99905_8828_1_1466 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_999 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_989 ec99905_8828_1_999) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_989 ec99905_8828_1_999 Bool.false Bool.false (ec99905_8828_1_1435 e)

private theorem ec99905_8828_1_1468 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_277 e) ec99905_8828_1_628 → @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_130 e) (ec99905_8828_1_277 e) ec99905_8828_1_657 ec99905_8828_1_628 (ec99905_8828_1_1448 e)

private theorem ec99905_8828_1_1485 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1486 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_306) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1487 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_306 (ec99905_8828_1_1072 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_306 (ec99905_8828_1_277 e) (ec99905_8828_1_1072 e) (ec99905_8828_1_1459 e)

private theorem ec99905_8828_1_1506 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_639 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_633 ec99905_8828_1_639) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1184 e (ec99905_8828_1_277 e) (ec99905_8828_1_47 e) ec99905_8828_1_633 ec99905_8828_1_639 (ec99905_8828_1_1485 e)

private theorem ec99905_8828_1_1512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1513 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_294 (ec99905_8828_1_1067 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1514 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_294) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_294 (ec99905_8828_1_352 e) (ec99905_8828_1_1067 e) (ec99905_8828_1_1487 e)

private theorem ec99905_8828_1_1526 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) ec99905_8828_1_562 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_623 ec99905_8828_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1184 e (ec99905_8828_1_352 e) ec99905_8828_1_35 ec99905_8828_1_623 ec99905_8828_1_562 (ec99905_8828_1_1512 e)

private theorem ec99905_8828_1_1537 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_281 (ec99905_8828_1_1062 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1538 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_93 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1539 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_281) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_281 (ec99905_8828_1_93 e) (ec99905_8828_1_1062 e) (ec99905_8828_1_1513 e)

private theorem ec99905_8828_1_1552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8828_1_93 e))) (Nat.mul (nat_lit 1000) ec99905_8828_1_607) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_93 e) ec99905_8828_1_607 (nat_lit 1000) (ec99905_8828_1_1539 e)

private theorem ec99905_8828_1_1557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_263 (ec99905_8828_1_1054 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1558 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_286 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_263) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_263 (ec99905_8828_1_286 e) (ec99905_8828_1_1054 e) (ec99905_8828_1_1537 e)

private theorem ec99905_8828_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_286 e) ec99905_8828_1_601 → @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_621 ec99905_8828_1_601 (ec99905_8828_1_1552 e)

private theorem ec99905_8828_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_286 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_603) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e (ec99905_8828_1_286 e) ec99905_8828_1_603 (nat_lit 65536) (ec99905_8828_1_1558 e)

private theorem ec99905_8828_1_1578 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1579 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_237 (ec99905_8828_1_1030 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1580 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_814 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_237) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_237 (ec99905_8828_1_814 e) (ec99905_8828_1_1030 e) (ec99905_8828_1_1557 e)

private theorem ec99905_8828_1_1586 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1293 e (ec99905_8828_1_1373 e)

private theorem ec99905_8828_1_1589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_683 ec99905_8828_1_903) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1586 e (ec99905_8828_1_789 e ec_h0)

private theorem ec99905_8828_1_1591 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_327 e) ec99905_8828_1_751 → @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) ec99905_8828_1_613 ec99905_8828_1_751 (ec99905_8828_1_1573 e)

private theorem ec99905_8828_1_1603 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_219 (ec99905_8828_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1604 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1605 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_219) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_219 (ec99905_8828_1_329 e) (ec99905_8828_1_1020 e) (ec99905_8828_1_1579 e)

private theorem ec99905_8828_1_1612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_982) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_982 Bool.false (nat_lit 65535999) (ec99905_8828_1_1589 e ec_h0)

private theorem ec99905_8828_1_1624 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_347 e) ec99905_8828_1_656 → @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) ec99905_8828_1_585 ec99905_8828_1_656 (ec99905_8828_1_1605 e)

private theorem ec99905_8828_1_1625 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_814 e) ec99905_8828_1_593 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_589 ec99905_8828_1_593) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_329 e) (ec99905_8828_1_814 e) ec99905_8828_1_589 ec99905_8828_1_593 (ec99905_8828_1_1604 e)

private theorem ec99905_8828_1_1627 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_877 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_877 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_204) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1629 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_204 (ec99905_8828_1_945 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_204 (ec99905_8828_1_877 e) (ec99905_8828_1_945 e) (ec99905_8828_1_1603 e)

private theorem ec99905_8828_1_1631 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_643 ec99905_8828_1_681) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1449 e (ec99905_8828_1_1279 e)

private theorem ec99905_8828_1_1634 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1412 e (ec99905_8828_1_1298 e)

private theorem ec99905_8828_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1040 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_985 ec99905_8828_1_1040) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_985 ec99905_8828_1_1040 Bool.false Bool.false (ec99905_8828_1_1612 e ec_h0)

private theorem ec99905_8828_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_650 ec99905_8828_1_672) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1634 e (ec99905_8828_1_1080 e)

private theorem ec99905_8828_1_1643 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1644 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1645 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_188 (ec99905_8828_1_930 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_188 ec99905_8828_1_39 (ec99905_8828_1_930 e) (ec99905_8828_1_1629 e)

private theorem ec99905_8828_1_1646 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_870 e) ec99905_8828_1_824 → @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_579 ec99905_8828_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) ec99905_8828_1_579 ec99905_8828_1_824 (ec99905_8828_1_1628 e)

private theorem ec99905_8828_1_1655 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_894) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_894 Bool.false (nat_lit 65535999) (ec99905_8828_1_1641 e)

private theorem ec99905_8828_1_1658 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39)) ec99905_8828_1_573 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8828_1_1174 e) ec99905_8828_1_39 ec99905_8828_1_573 (ec99905_8828_1_1644 e)

private theorem ec99905_8828_1_1659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_162) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_162 (ec99905_8828_1_902 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_162 ec99905_8828_1_35 (ec99905_8828_1_902 e) (ec99905_8828_1_1645 e)

private theorem ec99905_8828_1_1662 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_144 ec99905_8828_1_852 → @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_39 ec99905_8828_1_144 ec99905_8828_1_567 ec99905_8828_1_852 (ec99905_8828_1_1643 e)

private theorem ec99905_8828_1_1675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_35 ec99905_8828_1_559 → @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e ec99905_8828_1_49 ec99905_8828_1_35 ec99905_8828_1_573 ec99905_8828_1_559 (ec99905_8828_1_1658 e)

private theorem ec99905_8828_1_1676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_145 (ec99905_8828_1_840 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_145) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_145 (ec99905_8828_1_252 e) (ec99905_8828_1_840 e) (ec99905_8828_1_1661 e)

private theorem ec99905_8828_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1264 e (ec99905_8828_1_1538 e)

private theorem ec99905_8828_1_1697 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_696 ec99905_8828_1_609) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1693 e (ec99905_8828_1_686 e ec_h0)

private theorem ec99905_8828_1_1708 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_92 ec99905_8828_1_484 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_543 ec99905_8828_1_484) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1186 e (ec99905_8828_1_252 e) ec99905_8828_1_92 ec99905_8828_1_543 ec99905_8828_1_484 (ec99905_8828_1_1678 e)

private theorem ec99905_8828_1_1709 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_125 (ec99905_8828_1_742 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_125) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_125 (ec99905_8828_1_290 e) (ec99905_8828_1_742 e) (ec99905_8828_1_1676 e)

private theorem ec99905_8828_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_290 e) ec99905_8828_1_526 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_542 ec99905_8828_1_526 (ec99905_8828_1_1677 e)

private theorem ec99905_8828_1_1714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_280 e) (ec99905_8828_1_133 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1349 e (ec99905_8828_1_1447 e)

private theorem ec99905_8828_1_1715 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_668 ec99905_8828_1_653) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1714 e (ec99905_8828_1_210 e)

private theorem ec99905_8828_1_1721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_280 e) (ec99905_8828_1_47 e)) (Nat.add ec99905_8828_1_665 ec99905_8828_1_640) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1348 e (ec99905_8828_1_1461 e)

private theorem ec99905_8828_1_1731 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_881) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_881 Bool.false (nat_lit 65535999) (ec99905_8828_1_1697 e ec_h0)

private theorem ec99905_8828_1_1732 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_82) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1734 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_82 (ec99905_8828_1_662 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_82 ec99905_8828_1_238 (ec99905_8828_1_662 e) (ec99905_8828_1_1710 e)

private theorem ec99905_8828_1_1735 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_109 e) ec99905_8828_1_643 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_535 ec99905_8828_1_643 (ec99905_8828_1_1711 e)

private theorem ec99905_8828_1_1737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_888) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_888 Bool.false (nat_lit 65535999) (ec99905_8828_1_1715 e)

private theorem ec99905_8828_1_1747 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8828_1_238) (Nat.mul (nat_lit 595) ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1191 e (nat_lit 595) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1748 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_238)) (Nat.mul (nat_lit 100) ec99905_8828_1_521) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_238 ec99905_8828_1_521 (nat_lit 100) (ec99905_8828_1_1733 e)

private theorem ec99905_8828_1_1749 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec99905_8828_1_238) (Nat.mul (nat_lit 3) ec99905_8828_1_519) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1191 e (nat_lit 3) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_43 ec99905_8828_1_231 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_539 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1752 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (ec99905_8828_1_539 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_43) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_43 (ec99905_8828_1_539 e) ec99905_8828_1_231 (ec99905_8828_1_1734 e)

private theorem ec99905_8828_1_1754 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_975 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_886 ec99905_8828_1_975) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_886 ec99905_8828_1_975 Bool.false Bool.false (ec99905_8828_1_1731 e ec_h0)

private theorem ec99905_8828_1_1755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_899 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_897 ec99905_8828_1_899) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_897 ec99905_8828_1_899 Bool.false Bool.false (ec99905_8828_1_1737 e)

private theorem ec99905_8828_1_1759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 ec99905_8828_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) ec99905_8828_1_15 ec99905_8828_1_156 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1178 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 ec99905_8828_1_15) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e ec99905_8828_1_15 ec99905_8828_1_38 ec99905_8828_1_156 (ec99905_8828_1_1750 e)

private theorem ec99905_8828_1_1763 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_103 ec99905_8828_1_490 → @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_530 ec99905_8828_1_490 (ec99905_8828_1_1748 e)

private theorem ec99905_8828_1_1764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_877 e) ec99905_8828_1_575 → @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_503 ec99905_8828_1_575) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) ec99905_8828_1_503 ec99905_8828_1_575 (ec99905_8828_1_1751 e)

private theorem ec99905_8828_1_1772 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_451 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1175 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680)) (ec99905_8828_1_1760 e)

private theorem ec99905_8828_1_1773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_451 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1176 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29014219596964123914093895680)) (ec99905_8828_1_1760 e)

private theorem ec99905_8828_1_1774 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_38) (Nat.mul (nat_lit 2) ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1183 e ec99905_8828_1_38 ec99905_8828_1_482 (nat_lit 2) (ec99905_8828_1_1761 e)

private theorem ec99905_8828_1_1775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8828_1_38)) (Nat.mul (nat_lit 256) ec99905_8828_1_485) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_38 ec99905_8828_1_485 (nat_lit 256) (ec99905_8828_1_1759 e)

private theorem ec99905_8828_1_1782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61) (Nat.mul (nat_lit 70) ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1190 e (nat_lit 70) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_474) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1190 e (nat_lit 1048576) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1784 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_472) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1185 e ec99905_8828_1_61 ec99905_8828_1_472 (nat_lit 18446744073709551616) (ec99905_8828_1_1772 e)

private theorem ec99905_8828_1_1788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) ec99905_8828_1_261 ec99905_8828_1_527 → @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1181 e ec99905_8828_1_62 ec99905_8828_1_261 ec99905_8828_1_504 ec99905_8828_1_527 (ec99905_8828_1_1775 e)

private theorem ec99905_8828_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add (nat_lit 0) ec99905_8828_1_474) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_474 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_1174 e)) (ec99905_8828_1_1773 e)

private theorem ec99905_8828_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add (nat_lit 0) ec99905_8828_1_474) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1795 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_1799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_252 e) ec99905_8828_1_543 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1179 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_487 ec99905_8828_1_543 (ec99905_8828_1_1784 e)

private theorem ec99905_8828_1_1806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_37 ec99905_8828_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_706 ec99905_8828_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_37 ec99905_8828_1_238 ec99905_8828_1_706 ec99905_8828_1_519 (ec99905_8828_1_1175 e ec99905_8828_1_422 ec99905_8828_1_37 (ec99905_8828_1_1146 e) (ec99905_8828_1_1203 e)) (ec99905_8828_1_1732 e)

private theorem ec99905_8828_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_706 ec99905_8828_1_519) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1806 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8828_1_1811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 7253554899241030973885457407)) ec99905_8828_1_486) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_486 Bool.true (nat_lit 7253554899241030973885457407) (ec99905_8828_1_1796 e)

private theorem ec99905_8828_1_1817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1468 e (ec99905_8828_1_1486 e)

private theorem ec99905_8828_1_1818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_657 ec99905_8828_1_628) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1817 e (ec99905_8828_1_211 e)

private theorem ec99905_8828_1_1819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 262143999)) ec99905_8828_1_855) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_855 Bool.false (nat_lit 262143999) (ec99905_8828_1_1807 e)

private theorem ec99905_8828_1_1820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_31 ec99905_8828_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_711 ec99905_8828_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1180 e ec99905_8828_1_31 ec99905_8828_1_65 ec99905_8828_1_711 ec99905_8828_1_507 (ec99905_8828_1_1175 e ec99905_8828_1_438 ec99905_8828_1_31 (ec99905_8828_1_1149 e) (ec99905_8828_1_1177 e)) (ec99905_8828_1_1774 e)

private theorem ec99905_8828_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_711 ec99905_8828_1_507) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1820 e ec99905_8828_1_102

private theorem ec99905_8828_1_1823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_758 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_510 ec99905_8828_1_758) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_510 ec99905_8828_1_758 Bool.true Bool.true (ec99905_8828_1_1811 e)

private theorem ec99905_8828_1_1824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_633 ec99905_8828_1_639) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1506 e (ec99905_8828_1_1460 e)

private theorem ec99905_8828_1_1826 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1319 e (ec99905_8828_1_1631 e)

private theorem ec99905_8828_1_1827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_867) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_867 Bool.false (nat_lit 65535999) (ec99905_8828_1_1818 e)

private theorem ec99905_8828_1_1828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_856) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_856 Bool.false (nat_lit 65535999) (ec99905_8828_1_1821 e)

private theorem ec99905_8828_1_1829 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_861 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_860 ec99905_8828_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_860 ec99905_8828_1_861 Bool.false Bool.false (ec99905_8828_1_1819 e)

private theorem ec99905_8828_1_1832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_352 e) ec99905_8828_1_624 → @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_318 e) (ec99905_8828_1_352 e) ec99905_8828_1_863 ec99905_8828_1_624 (ec99905_8828_1_1824 e)

private theorem ec99905_8828_1_1833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_671 ec99905_8828_1_895) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1826 e (ec99905_8828_1_1171 e ec_h0)

private theorem ec99905_8828_1_1834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_715 ec99905_8828_1_482) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1226 e (ec99905_8828_1_1761 e)

private theorem ec99905_8828_1_1836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_874 ec99905_8828_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_874 ec99905_8828_1_1008 Bool.false Bool.false (ec99905_8828_1_1827 e)

private theorem ec99905_8828_1_1842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_974) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_974 Bool.false (nat_lit 65535999) (ec99905_8828_1_1833 e ec_h0)

private theorem ec99905_8828_1_1847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1624 e (ec99905_8828_1_1389 e)

private theorem ec99905_8828_1_1848 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_585 ec99905_8828_1_656) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1847 e (ec99905_8828_1_642 e)

private theorem ec99905_8828_1_1854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_850) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_850 Bool.false (nat_lit 65535999) (ec99905_8828_1_1848 e)

private theorem ec99905_8828_1_1871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_346 e) (ec99905_8828_1_316 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1386 e (ec99905_8828_1_1721 e)

private theorem ec99905_8828_1_1872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_661 ec99905_8828_1_880) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1871 e (ec99905_8828_1_838 e ec_h0)

private theorem ec99905_8828_1_1875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1569 e (ec99905_8828_1_1559 e)

private theorem ec99905_8828_1_1876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_621 ec99905_8828_1_601) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1875 e (ec99905_8828_1_209 e)

private theorem ec99905_8828_1_1877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_966) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_966 Bool.false (nat_lit 65535999) (ec99905_8828_1_1872 e ec_h0)

private theorem ec99905_8828_1_1878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_346 e) ec99905_8828_1_262) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1380 e (ec99905_8828_1_1749 e)

private theorem ec99905_8828_1_1880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8828_1_841) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_841 Bool.false (nat_lit 65535) (ec99905_8828_1_1876 e)

private theorem ec99905_8828_1_1882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1735 e (ec99905_8828_1_1422 e)

private theorem ec99905_8828_1_1883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_535 ec99905_8828_1_643) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1882 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_858 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_847 ec99905_8828_1_858) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_847 ec99905_8828_1_858 Bool.false Bool.false (ec99905_8828_1_1880 e)

private theorem ec99905_8828_1_1887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_8828_1_828) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_828 Bool.false (nat_lit 393215999) (ec99905_8828_1_1883 e ec_h0)

private theorem ec99905_8828_1_1891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_623 ec99905_8828_1_562) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1526 e (ec99905_8828_1_1659 e)

private theorem ec99905_8828_1_1892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1026 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_836 ec99905_8828_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_836 ec99905_8828_1_1026 Bool.false Bool.false (ec99905_8828_1_1887 e ec_h0)

private theorem ec99905_8828_1_1896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (ec99905_8828_1_460 ec99905_8828_1_237) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534) (ec99905_8828_1_460 ec99905_8828_1_237) (ec99905_8828_1_1878 e)

private theorem ec99905_8828_1_1897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_589 ec99905_8828_1_593) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1625 e (ec99905_8828_1_1580 e)

private theorem ec99905_8828_1_1898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (ec99905_8828_1_539 e) ec99905_8828_1_501 → @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1188 e (ec99905_8828_1_368 e) (ec99905_8828_1_539 e) ec99905_8828_1_823 ec99905_8828_1_501 (ec99905_8828_1_1891 e)

private theorem ec99905_8828_1_1915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1675 e (ec99905_8828_1_1660 e)

private theorem ec99905_8828_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_573 ec99905_8828_1_559) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1915 e ec99905_8828_1_19

private theorem ec99905_8828_1_1918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_800) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_800 Bool.false (nat_lit 65535999) (ec99905_8828_1_1916 e)

private theorem ec99905_8828_1_1922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1832 e (ec99905_8828_1_1514 e)

private theorem ec99905_8828_1_1925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_863 ec99905_8828_1_624) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1922 e (ec99905_8828_1_837 e ec_h0)

private theorem ec99905_8828_1_1926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_503 ec99905_8828_1_575) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1764 e (ec99905_8828_1_1627 e)

private theorem ec99905_8828_1_1927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_946 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_806 ec99905_8828_1_946) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_806 ec99905_8828_1_946 Bool.false Bool.false (ec99905_8828_1_1918 e)

private theorem ec99905_8828_1_1934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_954) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_954 Bool.false (nat_lit 65535999) (ec99905_8828_1_1925 e ec_h0)

private theorem ec99905_8828_1_1935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1712 e (ec99905_8828_1_1709 e)

private theorem ec99905_8828_1_1936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_897 ec99905_8828_1_899) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1755 e (ec99905_8828_1_1655 e)

private theorem ec99905_8828_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_542 ec99905_8828_1_526) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1935 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_970 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_956 ec99905_8828_1_970) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_956 ec99905_8828_1_970 Bool.false Bool.false (ec99905_8828_1_1934 e ec_h0)

private theorem ec99905_8828_1_1942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215999)) ec99905_8828_1_771) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_771 Bool.false (nat_lit 393215999) (ec99905_8828_1_1937 e)

private theorem ec99905_8828_1_1946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_997 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_783 ec99905_8828_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_783 ec99905_8828_1_997 Bool.false Bool.false (ec99905_8828_1_1942 e)

private theorem ec99905_8828_1_1950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1799 e (ec99905_8828_1_1678 e)

private theorem ec99905_8828_1_1951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_543 ec99905_8828_1_484) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1708 e (ec99905_8828_1_1783 e)

private theorem ec99905_8828_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1788 e (ec99905_8828_1_1747 e)

private theorem ec99905_8828_1_1954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_504 ec99905_8828_1_527) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1953 e ec99905_8828_1_161

private theorem ec99905_8828_1_1956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1662 e (ec99905_8828_1_1834 e)

private theorem ec99905_8828_1_1957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_567 ec99905_8828_1_852) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1956 e ec99905_8828_1_160

private theorem ec99905_8828_1_1958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1763 e (ec99905_8828_1_1782 e)

private theorem ec99905_8828_1_1959 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_530 ec99905_8828_1_490) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1958 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_8828_1_1960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 767999)) ec99905_8828_1_753) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_753 Bool.false (nat_lit 767999) (ec99905_8828_1_1954 e)

private theorem ec99905_8828_1_1962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_944) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_944 Bool.false (nat_lit 65535999) (ec99905_8828_1_1957 e)

private theorem ec99905_8828_1_1963 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 9157119)) ec99905_8828_1_745) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1187 e ec99905_8828_1_745 Bool.true (nat_lit 9157119) (ec99905_8828_1_1959 e)

private theorem ec99905_8828_1_1964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1009 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_763 ec99905_8828_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_763 ec99905_8828_1_1009 Bool.false Bool.false (ec99905_8828_1_1960 e)

private theorem ec99905_8828_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_487 ec99905_8828_1_543) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1950 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 393215998)) ec99905_8828_1_754) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_754 Bool.true (nat_lit 393215998) (ec99905_8828_1_1971 e ec_h0)

private theorem ec99905_8828_1_1975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_886 ec99905_8828_1_975) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1754 e ec_h0 (ec99905_8828_1_1842 e ec_h0)

private theorem ec99905_8828_1_1977 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1896 e (ec99905_8828_1_1578 e)

private theorem ec99905_8828_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (Nat.add (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Nat.mul (Nat.succ (nat_lit 65535999)) (Nat.add (ec99905_8828_1_460 ec99905_8828_1_237) (Nat.add ec99905_8828_1_663 ec99905_8828_1_534))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1977 e (nat_lit 65535999)

private theorem ec99905_8828_1_1979 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29014219596964123914093895680) ec99905_8828_1_451 (ec99905_8828_1_1166 e)) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_497 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1978 e ((by decide +kernel))

private theorem ec99905_8828_1_1981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_860 ec99905_8828_1_861) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1829 e (ec99905_8828_1_1828 e)

private theorem ec99905_8828_1_1986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_579 ec99905_8828_1_824) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1646 e (ec99905_8828_1_1897 e)

private theorem ec99905_8828_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1898 e (ec99905_8828_1_1752 e)

private theorem ec99905_8828_1_1992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_823 ec99905_8828_1_501) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1991 e (ec99905_8828_1_987 e ec_h0)

private theorem ec99905_8828_1_1993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.mul (Nat.succ (nat_lit 65535999)) ec99905_8828_1_915) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1187 e ec99905_8828_1_915 Bool.false (nat_lit 65535999) (ec99905_8828_1_1992 e ec_h0)

private theorem ec99905_8828_1_1995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1591 e (ec99905_8828_1_1951 e)

private theorem ec99905_8828_1_1996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_613 ec99905_8828_1_751) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1995 e (ec99905_8828_1_369 e)

private theorem ec99905_8828_1_1998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_847 ec99905_8828_1_858) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1886 e (ec99905_8828_1_1854 e)

private theorem ec99905_8828_1_1999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_892 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_909 ec99905_8828_1_892) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_909 ec99905_8828_1_892 Bool.true Bool.true (ec99905_8828_1_1996 e)

private theorem ec99905_8828_1_2005 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_989 ec99905_8828_1_999) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1466 e (ec99905_8828_1_1981 e)

private theorem ec99905_8828_1_2008 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_874 ec99905_8828_1_1008) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1836 e (ec99905_8828_1_1936 e)

private theorem ec99905_8828_1_2009 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1056 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1045 ec99905_8828_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1045 ec99905_8828_1_1056 Bool.false Bool.false (ec99905_8828_1_2008 e)

private theorem ec99905_8828_1_2010 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_510 ec99905_8828_1_758) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1823 e (ec99905_8828_1_1963 e)

private theorem ec99905_8828_1_2011 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_956 ec99905_8828_1_970) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1941 e ec_h0 (ec99905_8828_1_1877 e ec_h0)

private theorem ec99905_8828_1_2018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_836 ec99905_8828_1_1026) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1892 e ec_h0 (ec99905_8828_1_1975 e ec_h0)

private theorem ec99905_8828_1_2021 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_806 ec99905_8828_1_946) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1927 e (ec99905_8828_1_1962 e)

private theorem ec99905_8828_1_2022 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_985 ec99905_8828_1_1040) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1639 e ec_h0 (ec99905_8828_1_2011 e ec_h0)

private theorem ec99905_8828_1_2023 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1063 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1074 ec99905_8828_1_1063) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1074 ec99905_8828_1_1063 Bool.false Bool.true (ec99905_8828_1_2022 e ec_h0)

private theorem ec99905_8828_1_2029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_783 ec99905_8828_1_997) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1946 e (ec99905_8828_1_1998 e)

private theorem ec99905_8828_1_2038 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1045 ec99905_8828_1_1056) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2009 e (ec99905_8828_1_2005 e)

private theorem ec99905_8828_1_2039 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_763 ec99905_8828_1_1009) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1964 e (ec99905_8828_1_2021 e)

private theorem ec99905_8828_1_2040 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_909 ec99905_8828_1_892) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1999 e (ec99905_8828_1_2010 e)

private theorem ec99905_8828_1_2041 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1025 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1011 ec99905_8828_1_1025) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1011 ec99905_8828_1_1025 Bool.true Bool.false (ec99905_8828_1_2040 e)

private theorem ec99905_8828_1_2042 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1035 ec99905_8828_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1035 ec99905_8828_1_1049 Bool.false Bool.false (ec99905_8828_1_2039 e)

private theorem ec99905_8828_1_2048 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1035 ec99905_8828_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2042 e (ec99905_8828_1_2018 e ec_h0)

private theorem ec99905_8828_1_2050 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1169 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1097 ec99905_8828_1_1169) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1097 ec99905_8828_1_1169 Bool.false Bool.true (ec99905_8828_1_2048 e ec_h0)

private theorem ec99905_8828_1_2053 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1011 ec99905_8828_1_1025) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2041 e (ec99905_8828_1_2029 e)

private theorem ec99905_8828_1_2054 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1077 ec99905_8828_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1077 ec99905_8828_1_1119 Bool.true Bool.false (ec99905_8828_1_2053 e)

private theorem ec99905_8828_1_2057 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1077 ec99905_8828_1_1119) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2054 e (ec99905_8828_1_2038 e)

private theorem ec99905_8828_1_2058 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) ec99905_8828_1_1199 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1174 e) (Nat.add ec99905_8828_1_1196 ec99905_8828_1_1199) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1182 e ec99905_8828_1_1196 ec99905_8828_1_1199 Bool.true Bool.true (ec99905_8828_1_2057 e)

private theorem ec99905_8828_1_2059 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_516 e) (ec99905_8828_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec99905_8828_1_873 e) (ec99905_8828_1_516 e) h

private theorem ec99905_8828_1_2060 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_524 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_873 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec99905_8828_1_524 e) (ec99905_8828_1_873 e) (ec99905_8828_1_2059 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_307 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (nat_lit 0) ec99905_8828_1_115 (ec99905_8828_1_730 e) (ec99905_8828_1_993 e) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_816 e Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_335 e) (nat_lit 0) ec99905_8828_1_81 (ec99905_8828_1_729 e) (ec99905_8828_1_1028 e) (ec99905_8828_1_749 e ec_h0)) (ec99905_8828_1_1145 e)))

private theorem ec99905_8828_1_2061 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_873 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (ec99905_8828_1_873 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 44) ec99905_8828_1_51 (ec99905_8828_1_712 e) ec99905_8828_1_307 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_524 e) (nat_lit 0) ec99905_8828_1_115 (ec99905_8828_1_730 e) (ec99905_8828_1_993 e) (nat_lit 9) ((by decide +kernel)) Bool.false (ec99905_8828_1_816 e Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_728 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_335 e) (nat_lit 0) ec99905_8828_1_81 (ec99905_8828_1_729 e) (ec99905_8828_1_1028 e) ((ec99905_8828_1_312 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_8828_1_72 e) ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 5))).1 (ec99905_8828_1_244 e ec_h0))) (ec99905_8828_1_1145 e))) (ec99905_8828_1_2059 e h)

private theorem ec99905_8828_1_2062 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_314 e) (ec99905_8828_1_804 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_314 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_804 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ (ec99905_8828_1_869 e).2.2.2.2.2.1 (ec99905_8828_1_2061 e ec_h0 h)

private theorem ec99905_8828_1_2063 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_8828_1_812 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec99905_8828_1_873 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec99905_8828_1_869 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_8828_1_296 e)).1) (ec99905_8828_1_2061 e ec_h0 h))

private theorem ec99905_8828_1_2064_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_344 e) (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e (ec99905_8828_1_344 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_8828_1_812 e (ec99905_8828_1_344 e)) (ec99905_8828_1_814 e) (ec99905_8828_1_497 e) (ec99905_8828_1_55 (nat_lit 3) (ec99905_8828_1_804 e) (ec99905_8828_1_337 e) (ec99905_8828_1_2063 e ec_h0 h)) (ec99905_8828_1_1979 e (ec99905_8828_1_2058 e (ec99905_8828_1_2050 e ec_h0 (ec99905_8828_1_2023 e ec_h0 (ec99905_8828_1_1182 e ec99905_8828_1_1021 ec99905_8828_1_961 Bool.false Bool.true (ec99905_8828_1_1182 e ec99905_8828_1_941 ec99905_8828_1_929 Bool.false Bool.false (ec99905_8828_1_1187 e ec99905_8828_1_937 Bool.false (nat_lit 65535999) (ec99905_8828_1_1986 e (ec99905_8828_1_2062 e ec_h0 h))) (ec99905_8828_1_1993 e ec_h0)) (ec99905_8828_1_1182 e ec99905_8828_1_792 ec99905_8828_1_765 Bool.true Bool.true (ec99905_8828_1_1187 e ec99905_8828_1_780 Bool.true (nat_lit 65535999) (ec99905_8828_1_1926 e (ec99905_8828_1_2060 e ec_h0 h))) (ec99905_8828_1_1974 e ec_h0))))))))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2064_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2064_s841_oai
