-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2065_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:06:52.328413+00:00
-- url     : https://prove2.me/submissions/b64845b3-ad22-41ee-adc6-8e4d3e15ded3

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

private theorem ec99905_8828_1_194 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_13 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (ec99905_8828_1_13 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841 (ec99905_8828_1_41 e ec_h0)

private theorem ec99905_8828_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8828_1_61 (ec99905_8828_1_13 e) (ec99905_8828_1_41 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_196 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_72 e) → @LE.le Real Real.instLE (ec99905_8828_1_72 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_72 e) ec99905_8828_1_44) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_111 e ec99905_8828_1_44 ((by decide +kernel))).2

private theorem ec99905_8828_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_66 e) → @LE.le Real Real.instLE (ec99905_8828_1_66 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_8828_1_66 e) ec99905_8828_1_48 ((by decide +kernel))).2

private theorem ec99905_8828_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_8828_1_66 e) ec99905_8828_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_8828_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_66 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_197 e).2.1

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

private theorem ec99905_8828_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_247 e) → @LE.le Real Real.instLE (ec99905_8828_1_247 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_8828_1_13 e) → @LE.le Real Real.instLE (ec99905_8828_1_13 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_247 e) (ec99905_8828_1_13 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_247 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_13 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_8828_1_302 e).2.2.2.2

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

private theorem ec99905_8828_1_1150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1151 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1152 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21760664679276348858913607680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21760664679276348858913607680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21760664679276348858913607680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_432 (ec99905_8828_1_1147 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)

private theorem ec99905_8828_1_1155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1158 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1159 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1161 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1162 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1163 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1164 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1165 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_1153 e)

private theorem ec99905_8828_1_1168 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_61 ec99905_8828_1_452 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_61) (Nat.mul n ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_61 ec99905_8828_1_452

private theorem ec99905_8828_1_1171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_8828_1_72 e) (ec99905_8828_1_257 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_8828_1_257 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_8828_1_324 e).2.2.2.2.2.2.2.2.2.2.1 ((ec99905_8828_1_324 e).1 (ec99905_8828_1_512 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 804) ec99905_8828_1_46 (ec99905_8828_1_372 e) (Nat.add ec99905_8828_1_178 ec99905_8828_1_215) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_257 e) (nat_lit 0) (ec99905_8828_1_64 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_414 e)) (ec99905_8828_1_415 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_414 e) ec99905_8828_1_178 ec99905_8828_1_215 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_414 e) ec99905_8828_1_149 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_8828_1_414 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_8828_1_99 e) (nat_lit 0) ec99905_8828_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_414 e)) (ec99905_8828_1_417 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e)) (ec99905_8828_1_565 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_414 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 200) (ec99905_8828_1_99 e)) (ec99905_8828_1_257 e) ec99905_8828_1_141 ec99905_8828_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_8828_1_414 e) (ec99905_8828_1_99 e) ec99905_8828_1_126 (nat_lit 200) (ec99905_8828_1_415 e ec99905_8828_1_17 (ec99905_8828_1_99 e) (ec99905_8828_1_304 e) (ec99905_8828_1_416 e))) (ec99905_8828_1_417 e (nat_lit 1) (ec99905_8828_1_257 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec99905_8828_1_795 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_8828_1_257 e) (ec99905_8828_1_99 e) Bool.false (nat_lit 200) (nat_lit 0) (ec99905_8828_1_289 e))))))

private theorem ec99905_8828_1_1172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_238 ec99905_8828_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_238) (Nat.mul n ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_238 ec99905_8828_1_518

private theorem ec99905_8828_1_1173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_37 ec99905_8828_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_8828_1_37) (Nat.mul n ec99905_8828_1_699) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_37 ec99905_8828_1_699

private theorem ec99905_8828_1_1202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_419 (ec99905_8828_1_1144 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e)

private theorem ec99905_8828_1_1206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_411) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)

private theorem ec99905_8828_1_1207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_411 (ec99905_8828_1_1139 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)

private theorem ec99905_8828_1_1214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_391 (ec99905_8828_1_1136 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e)

private theorem ec99905_8828_1_1216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_38 ec99905_8828_1_467 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_700 ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e ec99905_8828_1_69 ec99905_8828_1_38 ec99905_8828_1_700 ec99905_8828_1_467 (ec99905_8828_1_1173 e (nat_lit 1) (ec99905_8828_1_1206 e))

private theorem ec99905_8828_1_1217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_31 ec99905_8828_1_703 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_701 ec99905_8828_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e ec99905_8828_1_68 ec99905_8828_1_31 ec99905_8828_1_701 ec99905_8828_1_703 (ec99905_8828_1_1173 e (nat_lit 3) (ec99905_8828_1_1206 e))

private theorem ec99905_8828_1_1225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_328 (ec99905_8828_1_286 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4002640) ec99905_8828_1_124 (ec99905_8828_1_641 e) (Nat.add ec99905_8828_1_450 ec99905_8828_1_436) ec99905_8828_1_328 (ec99905_8828_1_286 e) (Nat.add ec99905_8828_1_170 ec99905_8828_1_200) (ec99905_8828_1_136 ec99905_8828_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_8828_1_678 e) ec99905_8828_1_110 ec99905_8828_1_256 ec99905_8828_1_170 ec99905_8828_1_200 (ec99905_8828_1_682 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (ec99905_8828_1_688 e ec99905_8828_1_238 ec99905_8828_1_186 (nat_lit 64) (ec99905_8828_1_682 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e)))) (ec99905_8828_1_685 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_8828_1_691 e ec99905_8828_1_450 ec99905_8828_1_436 Bool.true Bool.true (ec99905_8828_1_691 e ec99905_8828_1_213 ec99905_8828_1_343 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_184 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_171 (nat_lit 0) (ec99905_8828_1_685 e ec99905_8828_1_28 ec99905_8828_1_110 ec99905_8828_1_155 (ec99905_8828_1_1017 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_8828_1_678 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_8828_1_692 e ec99905_8828_1_323 Bool.true (nat_lit 63) (ec99905_8828_1_690 e ec99905_8828_1_253 ec99905_8828_1_90 ec99905_8828_1_205 ec99905_8828_1_177 (ec99905_8828_1_687 e ec99905_8828_1_238 ec99905_8828_1_182 (nat_lit 10) (ec99905_8828_1_685 e ec99905_8828_1_52 ec99905_8828_1_238 ec99905_8828_1_270 (ec99905_8828_1_972 e))) (ec99905_8828_1_688 e ec99905_8828_1_61 ec99905_8828_1_142 (nat_lit 7) (ec99905_8828_1_1055 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_8828_1_57 ec99905_8828_1_356 (Nat.add ec99905_8828_1_148 ec99905_8828_1_120) ec99905_8828_1_253 ec99905_8828_1_90 (Nat.mul (nat_lit 10) ec99905_8828_1_117) (Nat.mul (nat_lit 7) ec99905_8828_1_88) (ec99905_8828_1_396 ec99905_8828_1_238 ec99905_8828_1_117 (nat_lit 10) (ec99905_8828_1_388 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_395 ec99905_8828_1_61 ec99905_8828_1_88 (nat_lit 7) (ec99905_8828_1_385 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_8828_1_387 ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_148 ec99905_8828_1_120 (ec99905_8828_1_395 ec99905_8828_1_238 ec99905_8828_1_121 (nat_lit 100) (ec99905_8828_1_385 ec99905_8828_1_27 ec99905_8828_1_238 ec99905_8828_1_138 ec99905_8828_1_386)) (ec99905_8828_1_396 ec99905_8828_1_61 ec99905_8828_1_87 (nat_lit 70) (ec99905_8828_1_388 (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_8828_1_755)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_8828_1_691 e ec99905_8828_1_342 ec99905_8828_1_193 Bool.false Bool.true (ec99905_8828_1_692 e ec99905_8828_1_317 Bool.false (nat_lit 9) (ec99905_8828_1_689 e ec99905_8828_1_107 (ec99905_8828_1_286 e) ec99905_8828_1_169 ec99905_8828_1_203 (ec99905_8828_1_687 e ec99905_8828_1_61 ec99905_8828_1_157 (nat_lit 100000) (ec99905_8828_1_685 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec99905_8828_1_1043 e))) (ec99905_8828_1_682 e ec99905_8828_1_85 (ec99905_8828_1_286 e) ec99905_8828_1_446 (ec99905_8828_1_679 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_8828_1_75 (ec99905_8828_1_476 e) (Nat.add ec99905_8828_1_301 ec99905_8828_1_299) ec99905_8828_1_107 (ec99905_8828_1_286 e) (Nat.mul (nat_lit 100000) ec99905_8828_1_116) (ec99905_8828_1_97 ec99905_8828_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_8828_1_552 e) ec99905_8828_1_61 ec99905_8828_1_116 (nat_lit 100000) (ec99905_8828_1_547 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_549 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_8828_1_552 e) ec99905_8828_1_301 ec99905_8828_1_299 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_8828_1_552 e) ec99905_8828_1_287 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_8828_1_552 e) ec99905_8828_1_105 (ec99905_8828_1_93 e) ec99905_8828_1_146 ec99905_8828_1_167 (ec99905_8828_1_554 e ec99905_8828_1_61 ec99905_8828_1_113 (nat_lit 100) (ec99905_8828_1_549 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_8828_1_978 e))) (ec99905_8828_1_547 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e)) (ec99905_8828_1_114 ec99905_8828_1_245 (ec99905_8828_1_93 e) (ec99905_8828_1_114 ec99905_8828_1_222 ec99905_8828_1_245 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_222 ec99905_8828_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_8828_1_222 ec99905_8828_1_61 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_8828_1_245 ec99905_8828_1_222 ec99905_8828_1_228.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_8828_1_232 (ec99905_8828_1_66 e) (ec99905_8828_1_30 e ec_h0) ec99905_8828_1_233)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_8828_1_552 e) (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_183 ec99905_8828_1_150 (ec99905_8828_1_554 e (ec99905_8828_1_93 e) ec99905_8828_1_173 (nat_lit 1000) (ec99905_8828_1_549 e ec99905_8828_1_56 (ec99905_8828_1_93 e) (ec99905_8828_1_370 e) (ec99905_8828_1_540 e))) (ec99905_8828_1_547 e ec99905_8828_1_22 (ec99905_8828_1_286 e) ec99905_8828_1_151 (ec99905_8828_1_891 e)) (ec99905_8828_1_209 e)))))) (ec99905_8828_1_692 e ec99905_8828_1_172 Bool.true (nat_lit 999551) (ec99905_8828_1_690 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_8828_1_678 e)) (ec99905_8828_1_1055 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec99905_8828_1_1231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_8828_1_252 e) ec99905_8828_1_101) (ec99905_8828_1_286 e) ec99905_8828_1_328 (ec99905_8828_1_55 (nat_lit 64) (ec99905_8828_1_252 e) ec99905_8828_1_61 ((ec99905_8828_1_197 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_232 (ec99905_8828_1_66 e) ec99905_8828_1_233 (ec99905_8828_1_30 e ec_h0)))) (ec99905_8828_1_1225 e ec_h0)

private theorem ec99905_8828_1_1232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_8828_1_252 e) ec99905_8828_1_101 (ec99905_8828_1_1231 e ec_h0)

private theorem ec99905_8828_1_1234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_153 ec99905_8828_1_908 → @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_34 ec99905_8828_1_153 ec99905_8828_1_684 ec99905_8828_1_908 (ec99905_8828_1_1150 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e))

private theorem ec99905_8828_1_1241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_383 (ec99905_8828_1_1117 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_135 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_383) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_383 (ec99905_8828_1_135 e) (ec99905_8828_1_1117 e) (ec99905_8828_1_1214 e)

private theorem ec99905_8828_1_1252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_93 e) ec99905_8828_1_616 → @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) ec99905_8828_1_675 ec99905_8828_1_616 (ec99905_8828_1_1243 e)

private theorem ec99905_8828_1_1253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_34 ec99905_8828_1_677 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_673 ec99905_8828_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_135 e) ec99905_8828_1_34 ec99905_8828_1_673 ec99905_8828_1_677 (ec99905_8828_1_1242 e)

private theorem ec99905_8828_1_1260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_68 ec99905_8828_1_31) (Nat.add ec99905_8828_1_701 ec99905_8828_1_703) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1217 e (ec99905_8828_1_1152 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e))

private theorem ec99905_8828_1_1261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_275 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_375) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_375 (ec99905_8828_1_1099 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_375 (ec99905_8828_1_275 e) (ec99905_8828_1_1099 e) (ec99905_8828_1_1241 e)

private theorem ec99905_8828_1_1281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_181 e) ec99905_8828_1_900 → @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) ec99905_8828_1_670 ec99905_8828_1_900 (ec99905_8828_1_1261 e)

private theorem ec99905_8828_1_1287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_361 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_363 (ec99905_8828_1_1094 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_361 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_363) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_363 (ec99905_8828_1_361 e) (ec99905_8828_1_1094 e) (ec99905_8828_1_1263 e)

private theorem ec99905_8828_1_1304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_340 e) ec99905_8828_1_883 → @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) ec99905_8828_1_660 ec99905_8828_1_883 (ec99905_8828_1_1287 e)

private theorem ec99905_8828_1_1310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_347 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_347 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_355) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_355 (ec99905_8828_1_1088 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_355 (ec99905_8828_1_347 e) (ec99905_8828_1_1088 e) (ec99905_8828_1_1288 e)

private theorem ec99905_8828_1_1333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_361 e) ec99905_8828_1_659 → @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) ec99905_8828_1_651 ec99905_8828_1_659 (ec99905_8828_1_1310 e)

private theorem ec99905_8828_1_1334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_109 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_109 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_350) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_350 (ec99905_8828_1_1083 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_350 (ec99905_8828_1_109 e) (ec99905_8828_1_1083 e) (ec99905_8828_1_1312 e)

private theorem ec99905_8828_1_1351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_135 e) ec99905_8828_1_34) (Nat.add ec99905_8828_1_673 ec99905_8828_1_677) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1253 e (ec99905_8828_1_1152 e ec99905_8828_1_391 ec99905_8828_1_34 (ec99905_8828_1_1136 e) (ec99905_8828_1_1207 e))

private theorem ec99905_8828_1_1352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec99905_8828_1_109 e))) (Nat.mul (nat_lit 10) ec99905_8828_1_646) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_109 e) ec99905_8828_1_646 (nat_lit 10) (ec99905_8828_1_1334 e)

private theorem ec99905_8828_1_1353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_275 e) ec99905_8828_1_669 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_645 ec99905_8828_1_669) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_109 e) (ec99905_8828_1_275 e) ec99905_8828_1_645 ec99905_8828_1_669 (ec99905_8828_1_1335 e)

private theorem ec99905_8828_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_338 (ec99905_8828_1_1082 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_47 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_338) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_338 (ec99905_8828_1_47 e) (ec99905_8828_1_1082 e) (ec99905_8828_1_1336 e)

private theorem ec99905_8828_1_1375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_277 e) ec99905_8828_1_632 → @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_130 e) (ec99905_8828_1_277 e) ec99905_8828_1_654 ec99905_8828_1_632 (ec99905_8828_1_1352 e)

private theorem ec99905_8828_1_1381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_34 ec99905_8828_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1234 e (ec99905_8828_1_1260 e)

private theorem ec99905_8828_1_1382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_684 ec99905_8828_1_908) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1381 e ec99905_8828_1_159

private theorem ec99905_8828_1_1395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_319 (ec99905_8828_1_1075 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_277 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_277 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_319) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_319 (ec99905_8828_1_277 e) (ec99905_8828_1_1075 e) (ec99905_8828_1_1368 e)

private theorem ec99905_8828_1_1402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_984) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_984 Bool.false (nat_lit 32767999) (ec99905_8828_1_1382 e)

private theorem ec99905_8828_1_1413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_47 e)) ec99905_8828_1_636 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_631 ec99905_8828_1_636) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1155 e (ec99905_8828_1_277 e) (ec99905_8828_1_47 e) ec99905_8828_1_631 ec99905_8828_1_636 (ec99905_8828_1_1396 e)

private theorem ec99905_8828_1_1431 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_352 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_311) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1432 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_311 (ec99905_8828_1_1070 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_311) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_311 (ec99905_8828_1_352 e) (ec99905_8828_1_1070 e) (ec99905_8828_1_1395 e)

private theorem ec99905_8828_1_1436 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_996 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_986 ec99905_8828_1_996) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_986 ec99905_8828_1_996 Bool.false Bool.false (ec99905_8828_1_1402 e)

private theorem ec99905_8828_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) ec99905_8828_1_557 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_626 ec99905_8828_1_557) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1155 e (ec99905_8828_1_352 e) ec99905_8828_1_35 ec99905_8828_1_626 ec99905_8828_1_557 (ec99905_8828_1_1433 e)

private theorem ec99905_8828_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_298 (ec99905_8828_1_1068 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1457 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_93 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1458 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_93 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_298) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_298 (ec99905_8828_1_93 e) (ec99905_8828_1_1068 e) (ec99905_8828_1_1432 e)

private theorem ec99905_8828_1_1475 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_8828_1_93 e))) (Nat.mul (nat_lit 1000) ec99905_8828_1_612) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_93 e) ec99905_8828_1_612 (nat_lit 1000) (ec99905_8828_1_1458 e)

private theorem ec99905_8828_1_1479 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_251 ec99905_8828_1_533 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_93 e) ec99905_8828_1_251) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_93 e) ec99905_8828_1_251 ec99905_8828_1_616 ec99905_8828_1_533 (ec99905_8828_1_1457 e)

private theorem ec99905_8828_1_1480 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_286 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1481 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_282 (ec99905_8828_1_1059 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_286 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_282) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_282 (ec99905_8828_1_286 e) (ec99905_8828_1_1059 e) (ec99905_8828_1_1456 e)

private theorem ec99905_8828_1_1498 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_286 e) ec99905_8828_1_598 → @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_134 e) (ec99905_8828_1_286 e) ec99905_8828_1_627 ec99905_8828_1_598 (ec99905_8828_1_1475 e)

private theorem ec99905_8828_1_1499 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_8828_1_286 e))) (Nat.mul (nat_lit 65536) ec99905_8828_1_604) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e (ec99905_8828_1_286 e) ec99905_8828_1_604 (nat_lit 65536) (ec99905_8828_1_1480 e)

private theorem ec99905_8828_1_1508 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_814 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_249 (ec99905_8828_1_1036 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_249) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_249 (ec99905_8828_1_814 e) (ec99905_8828_1_1036 e) (ec99905_8828_1_1481 e)

private theorem ec99905_8828_1_1519 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_327 e) ec99905_8828_1_746 → @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) ec99905_8828_1_610 ec99905_8828_1_746 (ec99905_8828_1_1499 e)

private theorem ec99905_8828_1_1523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_241 (ec99905_8828_1_1024 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1524 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_329 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_241) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1525 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_329 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_241) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_241 (ec99905_8828_1_329 e) (ec99905_8828_1_1024 e) (ec99905_8828_1_1509 e)

private theorem ec99905_8828_1_1540 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_109 e) (ec99905_8828_1_275 e)) (Nat.add ec99905_8828_1_645 ec99905_8828_1_669) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1353 e (ec99905_8828_1_1262 e)

private theorem ec99905_8828_1_1541 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_347 e) (ec99905_8828_1_361 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1333 e (ec99905_8828_1_1289 e)

private theorem ec99905_8828_1_1542 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_347 e) ec99905_8828_1_658 → @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) ec99905_8828_1_586 ec99905_8828_1_658 (ec99905_8828_1_1524 e)

private theorem ec99905_8828_1_1547 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_814 e) ec99905_8828_1_594 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_584 ec99905_8828_1_594) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_329 e) (ec99905_8828_1_814 e) ec99905_8828_1_584 ec99905_8828_1_594 (ec99905_8828_1_1525 e)

private theorem ec99905_8828_1_1549 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_223 (ec99905_8828_1_962 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1550 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_877 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_223) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1551 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_877 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_223) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_223 (ec99905_8828_1_877 e) (ec99905_8828_1_962 e) (ec99905_8828_1_1523 e)

private theorem ec99905_8828_1_1553 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_651 ec99905_8828_1_659) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1541 e (ec99905_8828_1_1080 e)

private theorem ec99905_8828_1_1554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_275 e) (ec99905_8828_1_181 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1281 e (ec99905_8828_1_1351 e)

private theorem ec99905_8828_1_1556 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_670 ec99905_8828_1_900) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1554 e (ec99905_8828_1_789 e ec_h0)

private theorem ec99905_8828_1_1562 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1563 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_207 (ec99905_8828_1_948 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1564 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_207) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_207 ec99905_8828_1_39 (ec99905_8828_1_948 e) (ec99905_8828_1_1549 e)

private theorem ec99905_8828_1_1567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_870 e) ec99905_8828_1_827 → @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_578 ec99905_8828_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) ec99905_8828_1_578 ec99905_8828_1_827 (ec99905_8828_1_1550 e)

private theorem ec99905_8828_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_884) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_884 Bool.false (nat_lit 32767999) (ec99905_8828_1_1553 e)

private theorem ec99905_8828_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_976) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_976 Bool.false (nat_lit 32767999) (ec99905_8828_1_1556 e ec_h0)

private theorem ec99905_8828_1_1577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_39)) ec99905_8828_1_568 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec99905_8828_1_1153 e) ec99905_8828_1_39 ec99905_8828_1_568 (ec99905_8828_1_1562 e)

private theorem ec99905_8828_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1582 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_180 (ec99905_8828_1_932 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1583 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_180) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_180 ec99905_8828_1_35 (ec99905_8828_1_932 e) (ec99905_8828_1_1563 e)

private theorem ec99905_8828_1_1584 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_144 ec99905_8828_1_839 → @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_39 ec99905_8828_1_144 ec99905_8828_1_571 ec99905_8828_1_839 (ec99905_8828_1_1564 e)

private theorem ec99905_8828_1_1593 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_979 ec99905_8828_1_957) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_979 ec99905_8828_1_957 Bool.false Bool.false (ec99905_8828_1_1574 e ec_h0)

private theorem ec99905_8828_1_1594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_35 ec99905_8828_1_563 → @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e ec99905_8828_1_49 ec99905_8828_1_35 ec99905_8828_1_568 ec99905_8828_1_563 (ec99905_8828_1_1577 e)

private theorem ec99905_8828_1_1597 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_252 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1598 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_163 (ec99905_8828_1_882 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1599 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_252 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_163) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_163 (ec99905_8828_1_252 e) (ec99905_8828_1_882 e) (ec99905_8828_1_1582 e)

private theorem ec99905_8828_1_1613 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_135 e) (ec99905_8828_1_93 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1252 e (ec99905_8828_1_1457 e)

private theorem ec99905_8828_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_675 ec99905_8828_1_616) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1613 e (ec99905_8828_1_686 e ec_h0)

private theorem ec99905_8828_1_1616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_92 ec99905_8828_1_471 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_548 ec99905_8828_1_471) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1156 e (ec99905_8828_1_252 e) ec99905_8828_1_92 ec99905_8828_1_548 ec99905_8828_1_471 (ec99905_8828_1_1597 e)

private theorem ec99905_8828_1_1617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_290 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_290 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_139) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_139 (ec99905_8828_1_810 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_139 (ec99905_8828_1_290 e) (ec99905_8828_1_810 e) (ec99905_8828_1_1598 e)

private theorem ec99905_8828_1_1620 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_290 e) ec99905_8828_1_528 → @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_252 e) (ec99905_8828_1_290 e) ec99905_8828_1_545 ec99905_8828_1_528 (ec99905_8828_1_1599 e)

private theorem ec99905_8828_1_1633 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_871) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_871 Bool.false (nat_lit 32767999) (ec99905_8828_1_1614 e ec_h0)

private theorem ec99905_8828_1_1635 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_238 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_123 (ec99905_8828_1_719 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1637 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_238) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_123) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_123 ec99905_8828_1_238 (ec99905_8828_1_719 e) (ec99905_8828_1_1619 e)

private theorem ec99905_8828_1_1638 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_109 e) ec99905_8828_1_645 → @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) ec99905_8828_1_529 ec99905_8828_1_645 (ec99905_8828_1_1617 e)

private theorem ec99905_8828_1_1647 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_743 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_878 ec99905_8828_1_743) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_878 ec99905_8828_1_743 Bool.false Bool.true (ec99905_8828_1_1633 e ec_h0)

private theorem ec99905_8828_1_1648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec99905_8828_1_238) (Nat.mul (nat_lit 5) ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1172 e (nat_lit 5) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1649 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec99905_8828_1_238) (Nat.mul (nat_lit 595) ec99905_8828_1_518) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1172 e (nat_lit 595) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1650 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec99905_8828_1_238)) (Nat.mul (nat_lit 100) ec99905_8828_1_520) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_238 ec99905_8828_1_520 (nat_lit 100) (ec99905_8828_1_1637 e)

private theorem ec99905_8828_1_1651 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_76 ec99905_8828_1_351 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_539 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (ec99905_8828_1_539 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_76) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_76 (ec99905_8828_1_539 e) ec99905_8828_1_351 (ec99905_8828_1_1636 e)

private theorem ec99905_8828_1_1665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_60 ec99905_8828_1_230 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_60 ec99905_8828_1_110 ec99905_8828_1_230 (ec99905_8828_1_1651 e)

private theorem ec99905_8828_1_1668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_103 ec99905_8828_1_470 → @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e ec99905_8828_1_259 ec99905_8828_1_103 ec99905_8828_1_525 ec99905_8828_1_470 (ec99905_8828_1_1650 e)

private theorem ec99905_8828_1_1671 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_877 e) ec99905_8828_1_582 → @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_498 ec99905_8828_1_582) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) ec99905_8828_1_498 ec99905_8828_1_582 (ec99905_8828_1_1652 e)

private theorem ec99905_8828_1_1679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) ec99905_8828_1_20 ec99905_8828_1_147 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1151 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1680 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 ec99905_8828_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1681 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_38 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 ec99905_8828_1_20) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e ec99905_8828_1_20 ec99905_8828_1_38 ec99905_8828_1_147 (ec99905_8828_1_1665 e)

private theorem ec99905_8828_1_1682 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_47 e) ec99905_8828_1_638 → @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e ec99905_8828_1_110 (ec99905_8828_1_47 e) ec99905_8828_1_481 ec99905_8828_1_638 (ec99905_8828_1_1666 e)

private theorem ec99905_8828_1_1684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_277 e) (ec99905_8828_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1375 e (ec99905_8828_1_1397 e)

private theorem ec99905_8828_1_1685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_654 ec99905_8828_1_632) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1684 e (ec99905_8828_1_211 e)

private theorem ec99905_8828_1_1692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_277 e) (ec99905_8828_1_47 e))) (Nat.add ec99905_8828_1_631 ec99905_8828_1_636) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1413 e (ec99905_8828_1_1370 e)

private theorem ec99905_8828_1_1701 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_8828_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_8828_1_432 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1150 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680)) (ec99905_8828_1_1679 e)

private theorem ec99905_8828_1_1702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) ec99905_8828_1_61 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_8828_1_432 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1152 e (nat_lit 1) ec99905_8828_1_61 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21760664679276348858913607680)) (ec99905_8828_1_1679 e)

private theorem ec99905_8828_1_1704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_110 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_110 (nat_lit 0) ec99905_8828_1_488 (ec99905_8828_1_1162 e) (ec99905_8828_1_1667 e)

private theorem ec99905_8828_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_488) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1704 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_8828_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec99905_8828_1_38) (Nat.mul (nat_lit 2) ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1165 e ec99905_8828_1_38 ec99905_8828_1_467 (nat_lit 2) (ec99905_8828_1_1681 e)

private theorem ec99905_8828_1_1707 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec99905_8828_1_38)) (Nat.mul (nat_lit 256) ec99905_8828_1_466) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_38 ec99905_8828_1_466 (nat_lit 256) (ec99905_8828_1_1680 e)

private theorem ec99905_8828_1_1719 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_868) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_868 Bool.false (nat_lit 32767999) (ec99905_8828_1_1685 e)

private theorem ec99905_8828_1_1724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec99905_8828_1_61) (Nat.mul (nat_lit 1048576) ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1168 e (nat_lit 1048576) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_8828_1_61)) (Nat.mul (nat_lit 18446744073709551616) ec99905_8828_1_449) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1159 e ec99905_8828_1_61 ec99905_8828_1_449 (nat_lit 18446744073709551616) (ec99905_8828_1_1701 e)

private theorem ec99905_8828_1_1726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec99905_8828_1_61) (Nat.mul (nat_lit 70) ec99905_8828_1_452) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1168 e (nat_lit 70) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_352 e) ec99905_8828_1_622 → @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_318 e) (ec99905_8828_1_352 e) ec99905_8828_1_864 ec99905_8828_1_622 (ec99905_8828_1_1692 e)

private theorem ec99905_8828_1_1728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_509) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_509 Bool.false (nat_lit 32767999) (ec99905_8828_1_1705 e)

private theorem ec99905_8828_1_1730 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) ec99905_8828_1_261 ec99905_8828_1_538 → @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1160 e ec99905_8828_1_62 ec99905_8828_1_261 ec99905_8828_1_489 ec99905_8828_1_538 (ec99905_8828_1_1707 e)

private theorem ec99905_8828_1_1740 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_890 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_875 ec99905_8828_1_890) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_875 ec99905_8828_1_890 Bool.false Bool.false (ec99905_8828_1_1719 e)

private theorem ec99905_8828_1_1742 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_37 ec99905_8828_1_238 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_697 ec99905_8828_1_518) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_37 ec99905_8828_1_238 ec99905_8828_1_697 ec99905_8828_1_518 (ec99905_8828_1_1150 e ec99905_8828_1_411 ec99905_8828_1_37 (ec99905_8828_1_1139 e) (ec99905_8828_1_1202 e)) (ec99905_8828_1_1635 e)

private theorem ec99905_8828_1_1743 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_697 ec99905_8828_1_518) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1742 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec99905_8828_1_1744 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_8828_1_61 (nat_lit 0) ec99905_8828_1_452 (ec99905_8828_1_1162 e) (ec99905_8828_1_1702 e)

private theorem ec99905_8828_1_1745 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add (nat_lit 0) ec99905_8828_1_452) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1744 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_8828_1_1746 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_252 e) ec99905_8828_1_548 → @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1157 e ec99905_8828_1_101 (ec99905_8828_1_252 e) ec99905_8828_1_469 ec99905_8828_1_548 (ec99905_8828_1_1725 e)

private theorem ec99905_8828_1_1756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 131071999)) ec99905_8828_1_844) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_844 Bool.false (nat_lit 131071999) (ec99905_8828_1_1743 e)

private theorem ec99905_8828_1_1757 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 5440166169819087212100817407)) ec99905_8828_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_473 Bool.true (nat_lit 5440166169819087212100817407) (ec99905_8828_1_1745 e)

private theorem ec99905_8828_1_1758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_361 e) (ec99905_8828_1_340 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1304 e (ec99905_8828_1_1540 e)

private theorem ec99905_8828_1_1765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_329 e) (ec99905_8828_1_347 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1542 e (ec99905_8828_1_1311 e)

private theorem ec99905_8828_1_1766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_586 ec99905_8828_1_658) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1765 e (ec99905_8828_1_642 e)

private theorem ec99905_8828_1_1767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_31 ec99905_8828_1_65 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_704 ec99905_8828_1_483) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1164 e ec99905_8828_1_31 ec99905_8828_1_65 ec99905_8828_1_704 ec99905_8828_1_483 (ec99905_8828_1_1150 e ec99905_8828_1_419 ec99905_8828_1_31 (ec99905_8828_1_1144 e) (ec99905_8828_1_1154 e)) (ec99905_8828_1_1706 e)

private theorem ec99905_8828_1_1768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_704 ec99905_8828_1_483) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1767 e ec99905_8828_1_102

private theorem ec99905_8828_1_1769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_494 ec99905_8828_1_523) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_494 ec99905_8828_1_523 Bool.true Bool.false (ec99905_8828_1_1757 e)

private theorem ec99905_8828_1_1770 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_848 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_854 ec99905_8828_1_848) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_854 ec99905_8828_1_848 Bool.false Bool.false (ec99905_8828_1_1756 e)

private theorem ec99905_8828_1_1771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_660 ec99905_8828_1_883) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1758 e (ec99905_8828_1_1171 e ec_h0)

private theorem ec99905_8828_1_1776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_851) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_851 Bool.false (nat_lit 32767999) (ec99905_8828_1_1766 e)

private theorem ec99905_8828_1_1777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_842) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_842 Bool.false (nat_lit 32767999) (ec99905_8828_1_1768 e)

private theorem ec99905_8828_1_1779 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_969) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_969 Bool.false (nat_lit 32767999) (ec99905_8828_1_1771 e ec_h0)

private theorem ec99905_8828_1_1789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec99905_8828_1_69 ec99905_8828_1_38) (Nat.add ec99905_8828_1_700 ec99905_8828_1_467) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1216 e (ec99905_8828_1_1681 e)

private theorem ec99905_8828_1_1791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1004 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_859 ec99905_8828_1_1004) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_859 ec99905_8828_1_1004 Bool.false Bool.false (ec99905_8828_1_1776 e)

private theorem ec99905_8828_1_1800 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1044 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_971 ec99905_8828_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_971 ec99905_8828_1_1044 Bool.false Bool.false (ec99905_8828_1_1779 e ec_h0)

private theorem ec99905_8828_1_1830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_286 e) (ec99905_8828_1_134 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1498 e (ec99905_8828_1_1482 e)

private theorem ec99905_8828_1_1831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_627 ec99905_8828_1_598) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1830 e (ec99905_8828_1_209 e)

private theorem ec99905_8828_1_1835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 65535)) ec99905_8828_1_843) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_843 Bool.false (nat_lit 65535) (ec99905_8828_1_1831 e)

private theorem ec99905_8828_1_1837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_8828_1_290 e) (ec99905_8828_1_109 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1638 e (ec99905_8828_1_1335 e)

private theorem ec99905_8828_1_1841 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_529 ec99905_8828_1_645) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1837 e (ec99905_8828_1_511 e ec_h0)

private theorem ec99905_8828_1_1843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec99905_8828_1_829) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_829 Bool.false (nat_lit 294911999) (ec99905_8828_1_1841 e ec_h0)

private theorem ec99905_8828_1_1849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1000 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_834 ec99905_8828_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_834 ec99905_8828_1_1000 Bool.false Bool.true (ec99905_8828_1_1843 e ec_h0)

private theorem ec99905_8828_1_1852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_352 e) ec99905_8828_1_35)) (Nat.add ec99905_8828_1_626 ec99905_8828_1_557) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1450 e (ec99905_8828_1_1583 e)

private theorem ec99905_8828_1_1856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_329 e) (ec99905_8828_1_814 e)) (Nat.add ec99905_8828_1_584 ec99905_8828_1_594) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1547 e (ec99905_8828_1_1508 e)

private theorem ec99905_8828_1_1858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (ec99905_8828_1_539 e) ec99905_8828_1_508 → @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1163 e (ec99905_8828_1_368 e) (ec99905_8828_1_539 e) ec99905_8828_1_826 ec99905_8828_1_508 (ec99905_8828_1_1852 e)

private theorem ec99905_8828_1_1862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_110 (ec99905_8828_1_47 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1682 e (ec99905_8828_1_1369 e)

private theorem ec99905_8828_1_1863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_481 ec99905_8828_1_638) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1862 e (ec99905_8828_1_195 e ec_h0)

private theorem ec99905_8828_1_1867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_818) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_818 Bool.false (nat_lit 32767999) (ec99905_8828_1_1863 e ec_h0)

private theorem ec99905_8828_1_1870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_905 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_821 ec99905_8828_1_905) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_821 ec99905_8828_1_905 Bool.false Bool.true (ec99905_8828_1_1867 e ec_h0)

private theorem ec99905_8828_1_1874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_93 e) ec99905_8828_1_251) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1479 e (ec99905_8828_1_1648 e)

private theorem ec99905_8828_1_1881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_352 e) (ec99905_8828_1_318 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1727 e (ec99905_8828_1_1431 e)

private theorem ec99905_8828_1_1884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_864 ec99905_8828_1_622) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1881 e (ec99905_8828_1_837 e ec_h0)

private theorem ec99905_8828_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_955) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_955 Bool.false (nat_lit 32767999) (ec99905_8828_1_1884 e ec_h0)

private theorem ec99905_8828_1_1889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_35 ec99905_8828_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1594 e (ec99905_8828_1_1581 e)

private theorem ec99905_8828_1_1890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_568 ec99905_8828_1_563) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1889 e ec99905_8828_1_19

private theorem ec99905_8828_1_1893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_8828_1_814 e)) (ec99905_8828_1_444 ec99905_8828_1_249) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533) (ec99905_8828_1_444 ec99905_8828_1_249) (ec99905_8828_1_1874 e)

private theorem ec99905_8828_1_1894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_799) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_799 Bool.false (nat_lit 32767999) (ec99905_8828_1_1890 e)

private theorem ec99905_8828_1_1899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_805 ec99905_8828_1_943) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_805 ec99905_8828_1_943 Bool.false Bool.false (ec99905_8828_1_1894 e)

private theorem ec99905_8828_1_1900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_539 e) (ec99905_8828_1_877 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_498 ec99905_8828_1_582) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1671 e (ec99905_8828_1_1551 e)

private theorem ec99905_8828_1_1901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_290 e) (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1620 e (ec99905_8828_1_1618 e)

private theorem ec99905_8828_1_1902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_545 ec99905_8828_1_528) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1901 e (ec99905_8828_1_272 e)

private theorem ec99905_8828_1_1903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911999)) ec99905_8828_1_772) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_772 Bool.false (nat_lit 294911999) (ec99905_8828_1_1902 e)

private theorem ec99905_8828_1_1905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_849 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_784 ec99905_8828_1_849) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_784 ec99905_8828_1_849 Bool.false Bool.false (ec99905_8828_1_1903 e)

private theorem ec99905_8828_1_1907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_875 ec99905_8828_1_890) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1740 e (ec99905_8828_1_1568 e)

private theorem ec99905_8828_1_1911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_8828_1_1153 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_8828_1_252 e) ec99905_8828_1_92) (Nat.add ec99905_8828_1_548 ec99905_8828_1_471) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1616 e (ec99905_8828_1_1724 e)

private theorem ec99905_8828_1_1912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_101 (ec99905_8828_1_252 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1746 e (ec99905_8828_1_1597 e)

private theorem ec99905_8828_1_1920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec99905_8828_1_62 ec99905_8828_1_261 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1730 e (ec99905_8828_1_1649 e)

private theorem ec99905_8828_1_1921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_489 ec99905_8828_1_538) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1920 e ec99905_8828_1_161

private theorem ec99905_8828_1_1923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec99905_8828_1_39 ec99905_8828_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1584 e (ec99905_8828_1_1789 e)

private theorem ec99905_8828_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_571 ec99905_8828_1_839) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1923 e ec99905_8828_1_160

private theorem ec99905_8828_1_1929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_8828_1_259 ec99905_8828_1_103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1668 e (ec99905_8828_1_1726 e)

private theorem ec99905_8828_1_1930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_525 ec99905_8828_1_470) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1929 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2

private theorem ec99905_8828_1_1931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 383999)) ec99905_8828_1_741) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_741 Bool.false (nat_lit 383999) (ec99905_8828_1_1921 e)

private theorem ec99905_8828_1_1933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_942) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_942 Bool.false (nat_lit 32767999) (ec99905_8828_1_1924 e)

private theorem ec99905_8828_1_1938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 5233919)) ec99905_8828_1_737) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1161 e ec99905_8828_1_737 Bool.true (nat_lit 5233919) (ec99905_8828_1_1930 e)

private theorem ec99905_8828_1_1939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_759 ec99905_8828_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_759 ec99905_8828_1_1007 Bool.false Bool.false (ec99905_8828_1_1931 e)

private theorem ec99905_8828_1_1944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_980 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_748 ec99905_8828_1_980) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_748 ec99905_8828_1_980 Bool.true Bool.false (ec99905_8828_1_1938 e)

private theorem ec99905_8828_1_1947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_469 ec99905_8828_1_548) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1912 e (ec99905_8828_1_1232 e ec_h0)

private theorem ec99905_8828_1_1948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 294911998)) ec99905_8828_1_744) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_744 Bool.true (nat_lit 294911998) (ec99905_8828_1_1947 e ec_h0)

private theorem ec99905_8828_1_1949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_494 ec99905_8828_1_523) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1769 e (ec99905_8828_1_1728 e)

private theorem ec99905_8828_1_1952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_877 e) (ec99905_8828_1_870 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_578 ec99905_8828_1_827) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1567 e (ec99905_8828_1_1856 e)

private theorem ec99905_8828_1_1961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_854 ec99905_8828_1_848) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1770 e (ec99905_8828_1_1777 e)

private theorem ec99905_8828_1_1965 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ n) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1893 e (ec99905_8828_1_1510 e)

private theorem ec99905_8828_1_1966 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (Nat.add (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Nat.mul (Nat.succ (nat_lit 32767999)) (Nat.add (ec99905_8828_1_444 ec99905_8828_1_249) (Nat.add ec99905_8828_1_616 ec99905_8828_1_533))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1965 e (nat_lit 32767999)

private theorem ec99905_8828_1_1967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21760664679276348858913607680) ec99905_8828_1_432 (ec99905_8828_1_1147 e)) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) Bool.true → @LT.lt Real Real.instLT (ec99905_8828_1_330 e) (ec99905_8828_1_814 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1966 e ((by decide +kernel))

private theorem ec99905_8828_1_1968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_8828_1_539 e) (ec99905_8828_1_368 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1858 e (ec99905_8828_1_1653 e)

private theorem ec99905_8828_1_1969 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_826 ec99905_8828_1_508) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1968 e (ec99905_8828_1_987 e ec_h0)

private theorem ec99905_8828_1_1972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.mul (Nat.succ (nat_lit 32767999)) ec99905_8828_1_914) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1161 e ec99905_8828_1_914 Bool.false (nat_lit 32767999) (ec99905_8828_1_1969 e ec_h0)

private theorem ec99905_8828_1_1976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_979 ec99905_8828_1_957) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1593 e ec_h0 (ec99905_8828_1_1888 e ec_h0)

private theorem ec99905_8828_1_1984 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec99905_8828_1_291 e) (ec99905_8828_1_327 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1519 e (ec99905_8828_1_1911 e)

private theorem ec99905_8828_1_1985 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_610 ec99905_8828_1_746) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1984 e (ec99905_8828_1_369 e)

private theorem ec99905_8828_1_1994 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_986 ec99905_8828_1_996) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1436 e (ec99905_8828_1_1961 e)

private theorem ec99905_8828_1_1997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_859 ec99905_8828_1_1004) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1791 e (ec99905_8828_1_1907 e)

private theorem ec99905_8828_1_2000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1051 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1039 ec99905_8828_1_1051) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1039 ec99905_8828_1_1051 Bool.false Bool.false (ec99905_8828_1_1997 e)

private theorem ec99905_8828_1_2001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_878 ec99905_8828_1_743) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1647 e ec_h0 (ec99905_8828_1_1949 e)

private theorem ec99905_8828_1_2002 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_784 ec99905_8828_1_849) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1905 e (ec99905_8828_1_1835 e)

private theorem ec99905_8828_1_2003 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1016 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_983 ec99905_8828_1_1016) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_983 ec99905_8828_1_1016 Bool.true Bool.true (ec99905_8828_1_2001 e ec_h0)

private theorem ec99905_8828_1_2013 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_971 ec99905_8828_1_1044) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1800 e ec_h0 (ec99905_8828_1_1976 e ec_h0)

private theorem ec99905_8828_1_2015 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1061 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1073 ec99905_8828_1_1061) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1073 ec99905_8828_1_1061 Bool.false Bool.true (ec99905_8828_1_2013 e ec_h0)

private theorem ec99905_8828_1_2016 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_805 ec99905_8828_1_943) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1899 e (ec99905_8828_1_1933 e)

private theorem ec99905_8828_1_2020 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_821 ec99905_8828_1_905) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1870 e ec_h0 (ec99905_8828_1_1985 e)

private theorem ec99905_8828_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_748 ec99905_8828_1_980) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1944 e (ec99905_8828_1_2002 e)

private theorem ec99905_8828_1_2031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_834 ec99905_8828_1_1000) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1849 e ec_h0 (ec99905_8828_1_2020 e ec_h0)

private theorem ec99905_8828_1_2033 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_759 ec99905_8828_1_1007) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1939 e (ec99905_8828_1_2016 e)

private theorem ec99905_8828_1_2035 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1034 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1033 ec99905_8828_1_1034) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1033 ec99905_8828_1_1034 Bool.false Bool.true (ec99905_8828_1_2033 e)

private theorem ec99905_8828_1_2036 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1039 ec99905_8828_1_1051) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_8828_1_2000 e (ec99905_8828_1_1994 e)

private theorem ec99905_8828_1_2044 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_983 ec99905_8828_1_1016) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2003 e ec_h0 (ec99905_8828_1_2030 e)

private theorem ec99905_8828_1_2046 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1066 ec99905_8828_1_1115) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1066 ec99905_8828_1_1115 Bool.true Bool.false (ec99905_8828_1_2044 e ec_h0)

private theorem ec99905_8828_1_2051 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1033 ec99905_8828_1_1034) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2035 e (ec99905_8828_1_2031 e ec_h0)

private theorem ec99905_8828_1_2052 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1167 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1090 ec99905_8828_1_1167) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1090 ec99905_8828_1_1167 Bool.true Bool.true (ec99905_8828_1_2051 e ec_h0)

private theorem ec99905_8828_1_2055 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1066 ec99905_8828_1_1115) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_2046 e ec_h0 (ec99905_8828_1_2036 e)

private theorem ec99905_8828_1_2056 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) ec99905_8828_1_1198 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_8828_1_1153 e) (Nat.add ec99905_8828_1_1195 ec99905_8828_1_1198) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_8828_1_1158 e ec99905_8828_1_1195 ec99905_8828_1_1198 Bool.true Bool.true (ec99905_8828_1_2055 e ec_h0)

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

private theorem ec99905_8828_1_2065_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e)) → @LT.lt Real Real.instLT (ec99905_8828_1_112 e) (ec99905_8828_1_804 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec99905_8828_1_873 e) (ec99905_8828_1_516 e))) ↦ ec99905_8828_1_808 e (ec99905_8828_1_112 e) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (ec99905_8828_1_812 e (ec99905_8828_1_112 e)) (ec99905_8828_1_814 e) (ec99905_8828_1_330 e) (ec99905_8828_1_55 (nat_lit 5) (ec99905_8828_1_804 e) (ec99905_8828_1_66 e) (ec99905_8828_1_2063 e ec_h0 h)) (ec99905_8828_1_1967 e (ec99905_8828_1_2056 e ec_h0 (ec99905_8828_1_2052 e ec_h0 (ec99905_8828_1_2015 e ec_h0 (ec99905_8828_1_1158 e ec99905_8828_1_1022 ec99905_8828_1_959 Bool.false Bool.true (ec99905_8828_1_1158 e ec99905_8828_1_940 ec99905_8828_1_928 Bool.false Bool.false (ec99905_8828_1_1161 e ec99905_8828_1_938 Bool.false (nat_lit 32767999) (ec99905_8828_1_1952 e (ec99905_8828_1_2062 e ec_h0 h))) (ec99905_8828_1_1972 e ec_h0)) (ec99905_8828_1_1158 e ec99905_8828_1_790 ec99905_8828_1_760 Bool.true Bool.true (ec99905_8828_1_1161 e ec99905_8828_1_776 Bool.true (nat_lit 32767999) (ec99905_8828_1_1900 e (ec99905_8828_1_2060 e ec_h0 h))) (ec99905_8828_1_1948 e ec_h0))))))))

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2065_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_8828_1_2065_s841_oai
