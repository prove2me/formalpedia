-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9323_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:25:18.798112+00:00
-- url     : https://prove2.me/submissions/7f84f340-e676-4221-a100-2c5028595717

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_60.hex_52.Def_OAIQ847CP056

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

private theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

theorem one_rule : (0 : ℝ) < 1 := by norm_num
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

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

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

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

private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

theorem K2 (b : Bool) : K b 2 1 = L b 2 := by simp [K]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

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

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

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

theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private theorem ec60404_4710_1_83 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 2)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_360 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_824 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_359 R) R Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec60404_4710_1_359 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_961) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 4) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_961 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec60404_4710_1_1216 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_1160 D R)

private theorem ec60404_4710_1_1408 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 0) (ec60404_4710_1_824 R)

private theorem ec60404_4710_1_3192 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_3187 j D R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3205 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_3187 j D R) → @LE.le Real Real.instLE y (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3207 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_3187 j D R) → @LE.le Real Real.instLE x (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3211 :
    ∀ (j D : Nat) (R x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_3187 j D R) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_3187 j D R)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_3187 j D R)) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_3187 j D R) (nat_lit 1048576)

private theorem ec60404_4710_1_3220 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_3187 j D R)

private theorem ec60404_4710_1_3520 :
    ∀ (D : Nat) (R : Real), @Eq Real (ec60404_4710_1_1160 D R) (ec60404_4710_1_802 D R) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_134 D) (ec60404_4710_1_877 R) (ec60404_4710_1_3 R) (ec60404_4710_1_1160 D R) (ec60404_4710_1_802 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_1160 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec60404_4710_1_134 D) (nat_lit 2) R (ec60404_4710_1_714 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_714 D R))) (ec60404_4710_1_1408 R)

private theorem ec60404_4710_1_4385 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_1646 R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3207 j D R (ec60404_4710_1_1646 R) (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3192 j D R)

private theorem ec60404_4710_1_4387 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3205 j D R (ec60404_4710_1_1646 R) (ec60404_4710_1_2538 j D R) (ec60404_4710_1_3192 j D R)

private theorem ec60404_4710_1_4553 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_1412 R) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3205 j D R ec60404_4710_1_378 (ec60404_4710_1_1412 R) (ec60404_4710_1_4385 j D R)

private theorem ec60404_4710_1_4636 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1160 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_3211 j D R (ec60404_4710_1_1160 D R) (ec60404_4710_1_3207 j D R (ec60404_4710_1_1223 D R) (ec60404_4710_1_1906 j D R) (ec60404_4710_1_4387 j D R))).1

private theorem ec60404_4710_1_4672 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_711 R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_3211 j D R (ec60404_4710_1_711 R) (ec60404_4710_1_3205 j D R ec60404_4710_1_1028 (ec60404_4710_1_803 R) (ec60404_4710_1_4553 j D R))).1

private theorem ec60404_4710_1_4870 :
    ∀ (D : Nat) (R : Real) (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_1216 D R

private theorem ec60404_4710_1_4893 :
    ∀ (D : Nat) (R : Real), @Eq Real (ec60404_4710_1_1160 D R) (ec60404_4710_1_802 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_3520 D R

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4902 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_3187 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3220 j D R

private theorem ec60404_4710_1_4903 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1160 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4636 j D R

private theorem ec60404_4710_1_4907 :
    ∀ (z : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (@LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_4710_1_111 z)

private theorem ec60404_4710_1_4917 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_711 R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4672 j D R

private theorem ec60404_4710_1_4935 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4907 z).1

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4986 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_4993 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4967 j D R z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4967 j D R z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4967 j D R z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4967 j D R z) (nat_lit 1048576)

private theorem ec60404_4710_1_4996 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_4999 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4967 j D R z)

private theorem ec60404_4710_1_5090 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_3243 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_3243 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R) z (ec60404_4710_1_4895 j D R z genericMarker).2.1)

private theorem ec60404_4710_1_5109 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4902 j D R (nat_lit 3) (ec60404_4710_1_111 z) (ec60404_4710_1_5090 j D R z genericMarker)

private theorem ec60404_4710_1_5123 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z)) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_4993 j D R z (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_4930 j D R) (ec60404_4710_1_4932 z) (ec60404_4710_1_4986 j D R z))).1

private theorem ec60404_4710_1_5202 :
    ∀ (D : Nat) (R : Real), @Eq Real (ec60404_4710_1_1160 D R) (ec60404_4710_1_802 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_4893 D R

private theorem ec60404_4710_1_5217 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.2.1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5221 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1160 D R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4903 j D R

private theorem ec60404_4710_1_5223 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_711 R)) (ec60404_4710_1_3187 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4917 j D R

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5234 :
    ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero T :=
  fun (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) ↦ ec60404_4710_1_360 T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hT

private theorem ec60404_4710_1_5266 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4996 j D R z

private theorem ec60404_4710_1_5280 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z)) (ec60404_4710_1_4967 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5123 j D R z

private theorem ec60404_4710_1_5291 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_4999 j D R z

private theorem ec60404_4710_1_5303 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_3187 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5109 j D R z genericMarker

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5388 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5344 m)

private theorem ec60404_4710_1_5408 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).2

private theorem ec60404_4710_1_5435 :
    ∀ (z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5375 z m))) (ec60404_4710_1_5375 z m) :=
  fun (z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5375 z m)).2

private theorem ec60404_4710_1_5436 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_1160 D R) → @LE.le Real Real.instLE (ec60404_4710_1_1160 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_4870 D R (ec60404_4710_1_5296 j m)).2

private theorem ec60404_4710_1_5465 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_1160 D R) (ec60404_4710_1_5296 j m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5296 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_1160 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5436 j D R m).2.1

private theorem ec60404_4710_1_5468 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5290 m) ec60404_4710_1_1045) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5290 m) ec60404_4710_1_1045 Bool.false (nat_lit 1) (nat_lit 4) ec60404_4710_1_1139

private theorem ec60404_4710_1_5632 :
    ∀ (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false T) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5434 z m)) :=
  fun (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false T (ec60404_4710_1_5434 z m) hT' (ec60404_4710_1_5234 T hT)

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5728 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5002 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5002 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z) m (ec60404_4710_1_5227 j D R z m genericMarker).2.1)

private theorem ec60404_4710_1_5743 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec60404_4710_1_5290 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5360 m) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 3) (ec60404_4710_1_5468 m)

private theorem ec60404_4710_1_5800 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5266 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5728 j D R z m genericMarker)

private theorem ec60404_4710_1_5873 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4967 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5266 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5800 j D R z m genericMarker)

private theorem ec60404_4710_1_6013 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4967 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5291 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5266 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5873 j D R z m genericMarker))

private theorem ec60404_4710_1_6573 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6574 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6576 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6577 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)

private theorem ec60404_4710_1_6579 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6580 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6582 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6583 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6584 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6585 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6586 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6587 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6588 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6589 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6590 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6575 j D R z m T)

private theorem ec60404_4710_1_6591 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) ec60404_4710_1_2762 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001)) (Nat.mul n ec60404_4710_1_2762) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T ec60404_4710_1_1001 ec60404_4710_1_2762

private theorem ec60404_4710_1_6592 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_232 ec60404_4710_1_2674 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_2674) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6587 j D R z m T ec60404_4710_1_232 ec60404_4710_1_2674

private theorem ec60404_4710_1_6738 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2612 (ec60404_4710_1_6565 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2612 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6565 j D R z m T) (ec60404_4710_1_6576 j D R z m T)

private theorem ec60404_4710_1_6795 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2570 (ec60404_4710_1_6539 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2570 (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_6539 j D R z m T) (ec60404_4710_1_6738 j D R z m T)

private theorem ec60404_4710_1_6845 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2549 (ec60404_4710_1_6534 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2549 (ec60404_4710_1_5224 m) (ec60404_4710_1_6534 j D R z m T) (ec60404_4710_1_6795 j D R z m T)

private theorem ec60404_4710_1_6889 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2521 (ec60404_4710_1_6531 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2521 (ec60404_4710_1_5232 m) (ec60404_4710_1_6531 j D R z m T) (ec60404_4710_1_6845 j D R z m T)

private theorem ec60404_4710_1_6927 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2485 (ec60404_4710_1_6524 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2485 (ec60404_4710_1_5502 m) (ec60404_4710_1_6524 j D R z m T) (ec60404_4710_1_6889 j D R z m T)

private theorem ec60404_4710_1_6970 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2435 (ec60404_4710_1_6517 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2435 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6517 j D R z m T) (ec60404_4710_1_6927 j D R z m T)

private theorem ec60404_4710_1_6971 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5478 j D R m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_2435) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2435 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6517 j D R z m T) (ec60404_4710_1_6927 j D R z m T)

private theorem ec60404_4710_1_6992 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2391 (ec60404_4710_1_6514 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2391 (ec60404_4710_1_5178 D R) (ec60404_4710_1_6514 j D R z m T) (ec60404_4710_1_6970 j D R z m T)

private theorem ec60404_4710_1_7007 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2351 (ec60404_4710_1_6505 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2351 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6505 j D R z m T) (ec60404_4710_1_6992 j D R z m T)

private theorem ec60404_4710_1_7017 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2314 (ec60404_4710_1_6501 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2314 (ec60404_4710_1_137 R) (ec60404_4710_1_6501 j D R z m T) (ec60404_4710_1_7007 j D R z m T)

private theorem ec60404_4710_1_7030 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2278 (ec60404_4710_1_6498 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2278 (ec60404_4710_1_1015 j) (ec60404_4710_1_6498 j D R z m T) (ec60404_4710_1_7017 j D R z m T)

private theorem ec60404_4710_1_7042 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2221 (ec60404_4710_1_6489 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2221 (ec60404_4710_1_5666 j D R m T) (ec60404_4710_1_6489 j D R z m T) (ec60404_4710_1_7030 j D R z m T)

private theorem ec60404_4710_1_7052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2200 (ec60404_4710_1_6484 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2200 (ec60404_4710_1_5357 z m) (ec60404_4710_1_6484 j D R z m T) (ec60404_4710_1_7042 j D R z m T)

private theorem ec60404_4710_1_7058 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2156 (ec60404_4710_1_6475 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2156 (ec60404_4710_1_5515 j D R m) (ec60404_4710_1_6475 j D R z m T) (ec60404_4710_1_7052 j D R z m T)

private theorem ec60404_4710_1_7099 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_711 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_2115) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2115 (ec60404_4710_1_711 R) (ec60404_4710_1_6473 j D R z m T) (ec60404_4710_1_7058 j D R z m T)

private theorem ec60404_4710_1_7101 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2115 (ec60404_4710_1_6473 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2115 (ec60404_4710_1_711 R) (ec60404_4710_1_6473 j D R z m T) (ec60404_4710_1_7058 j D R z m T)

private theorem ec60404_4710_1_7138 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_711 R))) (Nat.mul (nat_lit 1048576) ec60404_4710_1_3456) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_711 R) ec60404_4710_1_3456 (nat_lit 1048576) (ec60404_4710_1_7099 j D R z m T)

private theorem ec60404_4710_1_7168 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2080 (ec60404_4710_1_6451 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2080 (ec60404_4710_1_5281 z m) (ec60404_4710_1_6451 j D R z m T) (ec60404_4710_1_7101 j D R z m T)

private theorem ec60404_4710_1_7183 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5229 j D R) ec60404_4710_1_2949 → @LE.le Real Real.instLE (ec60404_4710_1_808 R) (ec60404_4710_1_5229 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3481 ec60404_4710_1_2949) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_808 R) (ec60404_4710_1_5229 j D R) ec60404_4710_1_3481 ec60404_4710_1_2949 (ec60404_4710_1_7138 j D R z m T)

private theorem ec60404_4710_1_7227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_2023) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2023 (ec60404_4710_1_5328 m) (ec60404_4710_1_6426 j D R z m T) (ec60404_4710_1_7168 j D R z m T)

private theorem ec60404_4710_1_7229 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_2023 (ec60404_4710_1_6426 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_2023 (ec60404_4710_1_5328 m) (ec60404_4710_1_6426 j D R z m T) (ec60404_4710_1_7168 j D R z m T)

private theorem ec60404_4710_1_7237 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3586 ec60404_4710_1_3611) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3586 ec60404_4710_1_3611 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2351 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6505 j D R z m T) (ec60404_4710_1_6992 j D R z m T)) (ec60404_4710_1_6971 j D R z m T)

private theorem ec60404_4710_1_7238 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3586 ec60404_4710_1_3611) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7237 j D R z m T (ec60404_4710_1_5465 j D R m)

private theorem ec60404_4710_1_7268 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5290 m) ec60404_4710_1_3296 → @Eq Real (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3417 ec60404_4710_1_3296) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5328 m) (ec60404_4710_1_5290 m) ec60404_4710_1_3417 ec60404_4710_1_3296 (ec60404_4710_1_7227 j D R z m T)

private theorem ec60404_4710_1_7272 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4317) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4317 Bool.false (nat_lit 52428799) (ec60404_4710_1_7238 j D R z m T)

private theorem ec60404_4710_1_7284 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1977 (ec60404_4710_1_6419 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1977 (ec60404_4710_1_5593 j D R m) (ec60404_4710_1_6419 j D R z m T) (ec60404_4710_1_7229 j D R z m T)

private theorem ec60404_4710_1_7299 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4348 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4321 ec60404_4710_1_4348) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4321 ec60404_4710_1_4348 Bool.false Bool.false (ec60404_4710_1_7272 j D R z m T)

private theorem ec60404_4710_1_7318 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5214 T)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1935) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1935 (ec60404_4710_1_5214 T) (ec60404_4710_1_6414 j D R z m T) (ec60404_4710_1_7284 j D R z m T)

private theorem ec60404_4710_1_7320 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1935 (ec60404_4710_1_6414 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1935 (ec60404_4710_1_5214 T) (ec60404_4710_1_6414 j D R z m T) (ec60404_4710_1_7284 j D R z m T)

private theorem ec60404_4710_1_7349 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5475 z m) ec60404_4710_1_3203 → @LE.le Real Real.instLE (ec60404_4710_1_5214 T) (ec60404_4710_1_5475 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3378 ec60404_4710_1_3203) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_5214 T) (ec60404_4710_1_5475 z m) ec60404_4710_1_3378 ec60404_4710_1_3203 (ec60404_4710_1_7318 j D R z m T)

private theorem ec60404_4710_1_7366 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1890) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1890 (ec60404_4710_1_5360 m) (ec60404_4710_1_6409 j D R z m T) (ec60404_4710_1_7320 j D R z m T)

private theorem ec60404_4710_1_7367 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5360 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1890) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1890 (ec60404_4710_1_5360 m) (ec60404_4710_1_6409 j D R z m T) (ec60404_4710_1_7320 j D R z m T)

private theorem ec60404_4710_1_7368 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1890 (ec60404_4710_1_6409 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1890 (ec60404_4710_1_5360 m) (ec60404_4710_1_6409 j D R z m T) (ec60404_4710_1_7320 j D R z m T)

private theorem ec60404_4710_1_7400 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec60404_4710_1_5360 m)) (Nat.mul (nat_lit 4) ec60404_4710_1_3361) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6587 j D R z m T (ec60404_4710_1_5360 m) ec60404_4710_1_3361 (nat_lit 4) (ec60404_4710_1_7367 j D R z m T)

private theorem ec60404_4710_1_7403 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5461 m) ec60404_4710_1_3339 → @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3354 ec60404_4710_1_3339) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5360 m) (ec60404_4710_1_5461 m) ec60404_4710_1_3354 ec60404_4710_1_3339 (ec60404_4710_1_7366 j D R z m T)

private theorem ec60404_4710_1_7417 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5461 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1792) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1792 (ec60404_4710_1_5461 m) (ec60404_4710_1_6369 j D R z m T) (ec60404_4710_1_7368 j D R z m T)

private theorem ec60404_4710_1_7418 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1792 (ec60404_4710_1_6369 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1792 (ec60404_4710_1_5461 m) (ec60404_4710_1_6369 j D R z m T) (ec60404_4710_1_7368 j D R z m T)

private theorem ec60404_4710_1_7451 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1767 (ec60404_4710_1_6338 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1767 (ec60404_4710_1_4936 z) (ec60404_4710_1_6338 j D R z m T) (ec60404_4710_1_7418 j D R z m T)

private theorem ec60404_4710_1_7453 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_4936 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1767) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1767 (ec60404_4710_1_4936 z) (ec60404_4710_1_6338 j D R z m T) (ec60404_4710_1_7418 j D R z m T)

private theorem ec60404_4710_1_7488 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1702 (ec60404_4710_1_6303 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1702 (ec60404_4710_1_5290 m) (ec60404_4710_1_6303 j D R z m T) (ec60404_4710_1_7451 j D R z m T)

private theorem ec60404_4710_1_7489 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5290 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1702) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1702 (ec60404_4710_1_5290 m) (ec60404_4710_1_6303 j D R z m T) (ec60404_4710_1_7451 j D R z m T)

private theorem ec60404_4710_1_7490 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5290 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1702) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1702 (ec60404_4710_1_5290 m) (ec60404_4710_1_6303 j D R z m T) (ec60404_4710_1_7451 j D R z m T)

private theorem ec60404_4710_1_7516 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5425 m) ec60404_4710_1_3381 → @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3301 ec60404_4710_1_3381) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5290 m) (ec60404_4710_1_5425 m) ec60404_4710_1_3301 ec60404_4710_1_3381 (ec60404_4710_1_7489 j D R z m T)

private theorem ec60404_4710_1_7534 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1677 (ec60404_4710_1_6243 j D R z m T) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1677 (ec60404_4710_1_5613 j D R m T) (ec60404_4710_1_6243 j D R z m T) (ec60404_4710_1_7488 j D R z m T)

private theorem ec60404_4710_1_7578 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1591 (ec60404_4710_1_6200 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1591 (ec60404_4710_1_5645 j D R m T) (ec60404_4710_1_6200 j D R z m) (ec60404_4710_1_7534 j D R z m T)

private theorem ec60404_4710_1_7608 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1538 (ec60404_4710_1_6145 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1538 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6145 j D R z m) (ec60404_4710_1_7578 j D R z m T)

private theorem ec60404_4710_1_7609 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5403 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1538) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1538 (ec60404_4710_1_5403 z m) (ec60404_4710_1_6145 j D R z m) (ec60404_4710_1_7578 j D R z m T)

private theorem ec60404_4710_1_7646 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1495 (ec60404_4710_1_6086 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1495 (ec60404_4710_1_5475 z m) (ec60404_4710_1_6086 j D R z m) (ec60404_4710_1_7608 j D R z m T)

private theorem ec60404_4710_1_7647 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5475 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1495) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1495 (ec60404_4710_1_5475 z m) (ec60404_4710_1_6086 j D R z m) (ec60404_4710_1_7608 j D R z m T)

private theorem ec60404_4710_1_7648 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5475 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1495) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1495 (ec60404_4710_1_5475 z m) (ec60404_4710_1_6086 j D R z m) (ec60404_4710_1_7608 j D R z m T)

private theorem ec60404_4710_1_7671 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5403 z m) ec60404_4710_1_3224 → @Eq Real (ec60404_4710_1_5475 z m) (ec60404_4710_1_5403 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3189 ec60404_4710_1_3224) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_5475 z m) (ec60404_4710_1_5403 z m) ec60404_4710_1_3189 ec60404_4710_1_3224 (ec60404_4710_1_7648 j D R z m T)

private theorem ec60404_4710_1_7677 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5382 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1457) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1457 (ec60404_4710_1_5382 m) (ec60404_4710_1_6051 j D R z m) (ec60404_4710_1_7646 j D R z m T)

private theorem ec60404_4710_1_7678 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1457 (ec60404_4710_1_6051 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1457 (ec60404_4710_1_5382 m) (ec60404_4710_1_6051 j D R z m) (ec60404_4710_1_7646 j D R z m T)

private theorem ec60404_4710_1_7695 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1389 (ec60404_4710_1_6025 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1389 (ec60404_4710_1_5321 m) (ec60404_4710_1_6025 j D R z m) (ec60404_4710_1_7678 j D R z m T)

private theorem ec60404_4710_1_7729 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1337 (ec60404_4710_1_5989 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1337 (ec60404_4710_1_5231 m) (ec60404_4710_1_5989 j D R z m) (ec60404_4710_1_7695 j D R z m T)

private theorem ec60404_4710_1_7762 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5272 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1261) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1261 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5958 j D R z m) (ec60404_4710_1_7729 j D R z m T)

private theorem ec60404_4710_1_7763 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1261 (ec60404_4710_1_5958 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1261 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5958 j D R z m) (ec60404_4710_1_7729 j D R z m T)

private theorem ec60404_4710_1_7764 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5272 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1261) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1261 (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5958 j D R z m) (ec60404_4710_1_7729 j D R z m T)

private theorem ec60404_4710_1_7785 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4321 ec60404_4710_1_4348) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7299 j D R z m T (ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4338 Bool.false (nat_lit 23944442675199) (ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) ec60404_4710_1_3663 ec60404_4710_1_3640 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2549 (ec60404_4710_1_5224 m) (ec60404_4710_1_6534 j D R z m T) (ec60404_4710_1_6795 j D R z m T)) (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2521 (ec60404_4710_1_5232 m) (ec60404_4710_1_6531 j D R z m T) (ec60404_4710_1_6845 j D R z m T)) (ec60404_4710_1_5217 m)))

private theorem ec60404_4710_1_7787 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5382 m) ec60404_4710_1_3167 → @LT.lt Real Real.instLT (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3106 ec60404_4710_1_3167) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_3106 ec60404_4710_1_3167 (ec60404_4710_1_7762 j D R z m T)

private theorem ec60404_4710_1_7797 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1236 (ec60404_4710_1_5935 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1236 (ec60404_4710_1_4948 z) (ec60404_4710_1_5935 j D R z m) (ec60404_4710_1_7763 j D R z m T)

private theorem ec60404_4710_1_7817 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4614 ec60404_4710_1_4644) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4614 ec60404_4710_1_4644 Bool.false Bool.false (ec60404_4710_1_7785 j D R z m T)

private theorem ec60404_4710_1_7826 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1167) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1167 (ec60404_4710_1_4928 z) (ec60404_4710_1_5898 j D R z m) (ec60404_4710_1_7797 j D R z m T)

private theorem ec60404_4710_1_7827 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1167 (ec60404_4710_1_5898 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1167 (ec60404_4710_1_4928 z) (ec60404_4710_1_5898 j D R z m) (ec60404_4710_1_7797 j D R z m T)

private theorem ec60404_4710_1_7828 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1167) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1167 (ec60404_4710_1_4928 z) (ec60404_4710_1_5898 j D R z m) (ec60404_4710_1_7797 j D R z m T)

private theorem ec60404_4710_1_7855 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_4928 z))) ec60404_4710_1_3040 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6585 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_3040 (ec60404_4710_1_7826 j D R z m T)

private theorem ec60404_4710_1_7856 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec60404_4710_1_4928 z))) (Nat.mul (nat_lit 65536) ec60404_4710_1_3049) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_4928 z) ec60404_4710_1_3049 (nat_lit 65536) (ec60404_4710_1_7828 j D R z m T)

private theorem ec60404_4710_1_7860 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5215 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1115) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1115 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5870 j D R z m) (ec60404_4710_1_7827 j D R z m T)

private theorem ec60404_4710_1_7861 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1115 (ec60404_4710_1_5870 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1115 (ec60404_4710_1_5215 D R) (ec60404_4710_1_5870 j D R z m) (ec60404_4710_1_7827 j D R z m T)

private theorem ec60404_4710_1_7885 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_4936 z) ec60404_4710_1_3318 → @Eq Real (ec60404_4710_1_4936 z) (ec60404_4710_1_4943 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3040 ec60404_4710_1_3318) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_4943 z) (ec60404_4710_1_4936 z) ec60404_4710_1_3040 ec60404_4710_1_3318 (ec60404_4710_1_7855 j D R z m T)

private theorem ec60404_4710_1_7886 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_4924 z) ec60404_4710_1_3868 → @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3074 ec60404_4710_1_3868) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_3074 ec60404_4710_1_3868 (ec60404_4710_1_7856 j D R z m T)

private theorem ec60404_4710_1_7891 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec60404_4710_1_5215 D R))) (Nat.mul (nat_lit 2) ec60404_4710_1_2998) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5215 D R) ec60404_4710_1_2998 (nat_lit 2) (ec60404_4710_1_7860 j D R z m T)

private theorem ec60404_4710_1_7893 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1083) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1083 (ec60404_4710_1_111 z) (ec60404_4710_1_5828 j D R m) (ec60404_4710_1_7861 j D R z m T)

private theorem ec60404_4710_1_7894 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1083 (ec60404_4710_1_5828 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1083 (ec60404_4710_1_111 z) (ec60404_4710_1_5828 j D R m) (ec60404_4710_1_7861 j D R z m T)

private theorem ec60404_4710_1_7895 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_111 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1083) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1083 (ec60404_4710_1_111 z) (ec60404_4710_1_5828 j D R m) (ec60404_4710_1_7861 j D R z m T)

private theorem ec60404_4710_1_7912 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5178 D R) ec60404_4710_1_3607 → @Eq Real (ec60404_4710_1_5178 D R) (ec60404_4710_1_5183 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3027 ec60404_4710_1_3607) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5183 D R) (ec60404_4710_1_5178 D R) ec60404_4710_1_3027 ec60404_4710_1_3607 (ec60404_4710_1_7891 j D R z m T)

private theorem ec60404_4710_1_7916 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_111 z))) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2974) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_111 z) ec60404_4710_1_2974 (nat_lit 1048576) (ec60404_4710_1_7895 j D R z m T)

private theorem ec60404_4710_1_7917 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_379 ec60404_4710_1_2716 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2978 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6583 j D R z m T (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_2978 ec60404_4710_1_2716 (ec60404_4710_1_7893 j D R z m T)

private theorem ec60404_4710_1_7923 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5229 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_1035) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_1035 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5777 j D R m) (ec60404_4710_1_7894 j D R z m T)

private theorem ec60404_4710_1_7924 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_1035 (ec60404_4710_1_5777 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_1035 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5777 j D R m) (ec60404_4710_1_7894 j D R z m T)

private theorem ec60404_4710_1_7925 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (ec60404_4710_1_5229 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_1035) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_1035 (ec60404_4710_1_5229 j D R) (ec60404_4710_1_5777 j D R m) (ec60404_4710_1_7894 j D R z m T)

private theorem ec60404_4710_1_7944 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5272 j D R z) ec60404_4710_1_3101 → @LE.le Real Real.instLE (ec60404_4710_1_4906 z) (ec60404_4710_1_5272 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3011 ec60404_4710_1_3101) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_4906 z) (ec60404_4710_1_5272 j D R z) ec60404_4710_1_3011 ec60404_4710_1_3101 (ec60404_4710_1_7916 j D R z m T)

private theorem ec60404_4710_1_7946 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_111 z) ec60404_4710_1_2978 → @LT.lt Real Real.instLT (ec60404_4710_1_5229 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2937 ec60404_4710_1_2978) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T (ec60404_4710_1_5229 j D R) (ec60404_4710_1_111 z) ec60404_4710_1_2937 ec60404_4710_1_2978 (ec60404_4710_1_7923 j D R z m T)

private theorem ec60404_4710_1_7949 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_982 (ec60404_4710_1_5675 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_982 (ec60404_4710_1_5347 m) (ec60404_4710_1_5675 j D R m) (ec60404_4710_1_7924 j D R z m T)

private theorem ec60404_4710_1_7973 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_922 (ec60404_4710_1_5575 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_922 (ec60404_4710_1_940 j) (ec60404_4710_1_5575 j D R m) (ec60404_4710_1_7949 j D R z m T)

private theorem ec60404_4710_1_8008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_825 (ec60404_4710_1_5200 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_825 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5200 D R) (ec60404_4710_1_7973 j D R z m T)

private theorem ec60404_4710_1_8010 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5416 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_825) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_825 (ec60404_4710_1_5416 j m) (ec60404_4710_1_5200 D R) (ec60404_4710_1_7973 j D R z m T)

private theorem ec60404_4710_1_8036 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) R (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_775) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_775 R (ec60404_4710_1_5174 D R) (ec60404_4710_1_8008 j D R z m T)

private theorem ec60404_4710_1_8037 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_775 (ec60404_4710_1_5174 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_775 R (ec60404_4710_1_5174 D R) (ec60404_4710_1_8008 j D R z m T)

private theorem ec60404_4710_1_8047 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (ec60404_4710_1_5426 j m) ec60404_4710_1_3680 → @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2872 ec60404_4710_1_3680) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) ec60404_4710_1_2872 ec60404_4710_1_3680 (ec60404_4710_1_8010 j D R z m T)

private theorem ec60404_4710_1_8079 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_666 (ec60404_4710_1_5192 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_666 ec60404_4710_1_135 (ec60404_4710_1_5192 D R) (ec60404_4710_1_8037 j D R z m T)

private theorem ec60404_4710_1_8080 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_666) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_666 ec60404_4710_1_135 (ec60404_4710_1_5192 D R) (ec60404_4710_1_8037 j D R z m T)

private theorem ec60404_4710_1_8116 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_448 (ec60404_4710_1_5185 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_448 ec60404_4710_1_130 (ec60404_4710_1_5185 D R) (ec60404_4710_1_8079 j D R z m T)

private theorem ec60404_4710_1_8117 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_448) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_448 ec60404_4710_1_130 (ec60404_4710_1_5185 D R) (ec60404_4710_1_8079 j D R z m T)

private theorem ec60404_4710_1_8118 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_130 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_448) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_448 ec60404_4710_1_130 (ec60404_4710_1_5185 D R) (ec60404_4710_1_8079 j D R z m T)

private theorem ec60404_4710_1_8153 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2872 ec60404_4710_1_3680) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8047 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2612 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6565 j D R z m T) (ec60404_4710_1_6576 j D R z m T))

private theorem ec60404_4710_1_8154 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_130)) ec60404_4710_1_2805 :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6585 j D R z m T ec60404_4710_1_130 ec60404_4710_1_2805 (ec60404_4710_1_8118 j D R z m T)

private theorem ec60404_4710_1_8155 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_1001) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2626 ec60404_4710_1_327) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6577 j D R z m T ec60404_4710_1_327 ec60404_4710_1_1001 (ec60404_4710_1_5212 D R) (ec60404_4710_1_8116 j D R z m T)

private theorem ec60404_4710_1_8156 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_327) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_327 ec60404_4710_1_1001 (ec60404_4710_1_5212 D R) (ec60404_4710_1_8116 j D R z m T)

private theorem ec60404_4710_1_8157 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_327 (ec60404_4710_1_5212 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_327 ec60404_4710_1_1001 (ec60404_4710_1_5212 D R) (ec60404_4710_1_8116 j D R z m T)

private theorem ec60404_4710_1_8158 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_1001 ec60404_4710_1_2757 → @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2793 ec60404_4710_1_2757) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T ec60404_4710_1_130 ec60404_4710_1_1001 ec60404_4710_1_2793 ec60404_4710_1_2757 (ec60404_4710_1_8117 j D R z m T)

private theorem ec60404_4710_1_8159 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2872 ec60404_4710_1_3680) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8153 j D R z m T (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_8174 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_135 ec60404_4710_1_2811 → @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2805 ec60404_4710_1_2811) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T ec60404_4710_1_157 ec60404_4710_1_135 ec60404_4710_1_2805 ec60404_4710_1_2811 (ec60404_4710_1_8154 j D R z m T)

private theorem ec60404_4710_1_8177 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec60404_4710_1_1001)) (Nat.mul (nat_lit 100) ec60404_4710_1_2762) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6591 j D R z m T (nat_lit 100) (ec60404_4710_1_8155 j D R z m T)

private theorem ec60404_4710_1_8179 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T) ec60404_4710_1_181 (ec60404_4710_1_5203 D R) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6574 j D R z m T ec60404_4710_1_181 ec60404_4710_1_364 (ec60404_4710_1_5203 D R) (ec60404_4710_1_8157 j D R z m T)

private theorem ec60404_4710_1_8180 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_181) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_181 ec60404_4710_1_364 (ec60404_4710_1_5203 D R) (ec60404_4710_1_8157 j D R z m T)

private theorem ec60404_4710_1_8186 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 23944442675199)) ec60404_4710_1_4150) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4150 Bool.false (nat_lit 23944442675199) (ec60404_4710_1_8159 j D R z m T)

private theorem ec60404_4710_1_8204 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_395 ec60404_4710_1_2743 → @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2797 ec60404_4710_1_2743) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_2797 ec60404_4710_1_2743 (ec60404_4710_1_8177 j D R z m T)

private theorem ec60404_4710_1_8205 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573355494191607730342511608467286268922366779224288545986497331500) ec60404_4710_1_2626 (ec60404_4710_1_6570 j D R z m T)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2626 ec60404_4710_1_37) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6573 j D R z m T ec60404_4710_1_37 ec60404_4710_1_232 (ec60404_4710_1_5176 D R) (ec60404_4710_1_8179 j D R z m T)

private theorem ec60404_4710_1_8210 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4514 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4162 ec60404_4710_1_4514) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4162 ec60404_4710_1_4514 Bool.false Bool.false (ec60404_4710_1_8186 j D R z m T)

private theorem ec60404_4710_1_8235 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add (nat_lit 0) ec60404_4710_1_2721) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6586 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_2721 (ec60404_4710_1_6589 j D R z m T) (ec60404_4710_1_8180 j D R z m T)

private theorem ec60404_4710_1_8236 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add (nat_lit 0) ec60404_4710_1_2721) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8235 j D R z m T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_8237 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec60404_4710_1_232) (Nat.mul (nat_lit 70) ec60404_4710_1_2674) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6592 j D R z m T (nat_lit 70) (ec60404_4710_1_8205 j D R z m T)

private theorem ec60404_4710_1_8239 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_2674) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6592 j D R z m T (nat_lit 1048576) (ec60404_4710_1_8205 j D R z m T)

private theorem ec60404_4710_1_8265 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add (nat_lit 0) ec60404_4710_1_2674) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6584 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_2674 (ec60404_4710_1_6589 j D R z m T) (ec60404_4710_1_8205 j D R z m T)

private theorem ec60404_4710_1_8266 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add (nat_lit 0) ec60404_4710_1_2674) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8265 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec60404_4710_1_8267 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 47888832921599)) ec60404_4710_1_2768) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_2768 Bool.false (nat_lit 47888832921599) (ec60404_4710_1_8236 j D R z m T)

private theorem ec60404_4710_1_8282 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 143338873547901932453528816086758298975755070060904237907354583039)) ec60404_4710_1_2725) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_2725 Bool.true (nat_lit 143338873547901932453528816086758298975755070060904237907354583039) (ec60404_4710_1_8266 j D R z m T)

private theorem ec60404_4710_1_8283 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4480 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2808 ec60404_4710_1_4480) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_2808 ec60404_4710_1_4480 Bool.false Bool.true (ec60404_4710_1_8267 j D R z m T)

private theorem ec60404_4710_1_8302 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5178 D R) (ec60404_4710_1_5183 D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3027 ec60404_4710_1_3607) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7912 j D R z m T (ec60404_4710_1_6573 j D R z m T ec60404_4710_1_2391 (ec60404_4710_1_5178 D R) (ec60404_4710_1_6514 j D R z m T) (ec60404_4710_1_6970 j D R z m T))

private theorem ec60404_4710_1_8303 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3027 ec60404_4710_1_3607) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8302 j D R z m T (ec60404_4710_1_5202 D R)

private theorem ec60404_4710_1_8322 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3417 ec60404_4710_1_3296) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7268 j D R z m T (ec60404_4710_1_7490 j D R z m T)

private theorem ec60404_4710_1_8323 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3417 ec60404_4710_1_3296) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8322 j D R z m T (ec60404_4710_1_5219 m)

private theorem ec60404_4710_1_8333 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_4710_1_4151) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4151 Bool.false (nat_lit 26214399) (ec60404_4710_1_8303 j D R z m T)

private theorem ec60404_4710_1_8347 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 13055999)) ec60404_4710_1_4161) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4161 Bool.false (nat_lit 13055999) (ec60404_4710_1_8323 j D R z m T)

private theorem ec60404_4710_1_8359 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5199 D R) (ec60404_4710_1_5229 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3621 ec60404_4710_1_2949) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6580 j D R z m T (ec60404_4710_1_5199 D R) (ec60404_4710_1_5229 j D R) ec60404_4710_1_3621 ec60404_4710_1_2949 (ec60404_4710_1_6579 j D R z m T (ec60404_4710_1_5178 D R) ec60404_4710_1_3602 (nat_lit 1048576) (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2391 (ec60404_4710_1_5178 D R) (ec60404_4710_1_6514 j D R z m T) (ec60404_4710_1_6970 j D R z m T))) (ec60404_4710_1_7925 j D R z m T)

private theorem ec60404_4710_1_8360 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3621 ec60404_4710_1_2949) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8359 j D R z m T (ec60404_4710_1_5221 j D R)

private theorem ec60404_4710_1_8363 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3354 ec60404_4710_1_3339) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7403 j D R z m T (ec60404_4710_1_7417 j D R z m T)

private theorem ec60404_4710_1_8364 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3354 ec60404_4710_1_3339) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8363 j D R z m T (ec60404_4710_1_5408 m)

private theorem ec60404_4710_1_8375 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_4132) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4132 Bool.false (nat_lit 24) (ec60404_4710_1_8360 j D R z m T)

private theorem ec60404_4710_1_8384 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4148) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4148 Bool.false (nat_lit 52428799) (ec60404_4710_1_8364 j D R z m T)

private theorem ec60404_4710_1_8396 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4172 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4164 ec60404_4710_1_4172) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4164 ec60404_4710_1_4172 Bool.false Bool.false (ec60404_4710_1_8384 j D R z m T)

private theorem ec60404_4710_1_8423 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3301 ec60404_4710_1_3381) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7516 j D R z m T (ec60404_4710_1_7400 j D R z m T)

private theorem ec60404_4710_1_8425 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3301 ec60404_4710_1_3381) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8423 j D R z m T (ec60404_4710_1_5743 m)

private theorem ec60404_4710_1_8441 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 13055999)) ec60404_4710_1_4141) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4141 Bool.false (nat_lit 13055999) (ec60404_4710_1_8425 j D R z m T)

private theorem ec60404_4710_1_8455 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4089 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4158 ec60404_4710_1_4089) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4158 ec60404_4710_1_4089 Bool.false Bool.false (ec60404_4710_1_8441 j D R z m T)

private theorem ec60404_4710_1_8465 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_137 R) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3574 ec60404_4710_1_2845) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6582 j D R z m T (ec60404_4710_1_137 R) R ec60404_4710_1_3574 ec60404_4710_1_2845 (ec60404_4710_1_6577 j D R z m T ec60404_4710_1_2314 (ec60404_4710_1_137 R) (ec60404_4710_1_6501 j D R z m T) (ec60404_4710_1_7007 j D R z m T)) (ec60404_4710_1_8036 j D R z m T)

private theorem ec60404_4710_1_8467 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3574 ec60404_4710_1_2845) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8465 j D R z m T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false R).2

private theorem ec60404_4710_1_8470 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_5214 T) (ec60404_4710_1_5475 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3378 ec60404_4710_1_3203) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7349 j D R z m T (ec60404_4710_1_7647 j D R z m T)

private theorem ec60404_4710_1_8471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3378 ec60404_4710_1_3203) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_8470 j D R z m T (ec60404_4710_1_5632 z m T hT hT')

private theorem ec60404_4710_1_8478 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4076) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4076 Bool.false (nat_lit 52428799) (ec60404_4710_1_8467 j D R z m T)

private theorem ec60404_4710_1_8487 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4112) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4112 Bool.false (nat_lit 52428799) (ec60404_4710_1_8471 j D R z m T hT hT')

private theorem ec60404_4710_1_8496 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4313 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4123 ec60404_4710_1_4313) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4123 ec60404_4710_1_4313 Bool.false Bool.true (ec60404_4710_1_8487 j D R z m T hT hT')

private theorem ec60404_4710_1_8528 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_808 R) (ec60404_4710_1_5229 j D R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3481 ec60404_4710_1_2949) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7183 j D R z m T (ec60404_4710_1_7925 j D R z m T)

private theorem ec60404_4710_1_8529 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3481 ec60404_4710_1_2949) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8528 j D R z m T (ec60404_4710_1_5223 j D R)

private theorem ec60404_4710_1_8539 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 49)) ec60404_4710_1_4077) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4077 Bool.false (nat_lit 49) (ec60404_4710_1_8529 j D R z m T)

private theorem ec60404_4710_1_8546 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4146 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4087 ec60404_4710_1_4146) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4087 ec60404_4710_1_4146 Bool.false Bool.false (ec60404_4710_1_8539 j D R z m T)

private theorem ec60404_4710_1_8575 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_5475 z m) (ec60404_4710_1_5403 z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3189 ec60404_4710_1_3224) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7671 j D R z m T (ec60404_4710_1_7609 j D R z m T)

private theorem ec60404_4710_1_8576 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3189 ec60404_4710_1_3224) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8575 j D R z m T (ec60404_4710_1_5435 z m)

private theorem ec60404_4710_1_8583 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_4056) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4056 Bool.false (nat_lit 52428799) (ec60404_4710_1_8576 j D R z m T)

private theorem ec60404_4710_1_8592 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4064 ec60404_4710_1_4562) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4064 ec60404_4710_1_4562 Bool.false Bool.false (ec60404_4710_1_8583 j D R z m T)

private theorem ec60404_4710_1_8595 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real (ec60404_4710_1_4936 z) (ec60404_4710_1_4943 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3040 ec60404_4710_1_3318) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7885 j D R z m T (ec60404_4710_1_7453 j D R z m T)

private theorem ec60404_4710_1_8596 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3040 ec60404_4710_1_3318) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8595 j D R z m T (ec60404_4710_1_4935 z)

private theorem ec60404_4710_1_8605 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 401721086761448243199)) ec60404_4710_1_4035) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4035 Bool.false (nat_lit 401721086761448243199) (ec60404_4710_1_8596 j D R z m T)

private theorem ec60404_4710_1_8614 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4551 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4050 ec60404_4710_1_4551) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4050 ec60404_4710_1_4551 Bool.false Bool.false (ec60404_4710_1_8605 j D R z m T)

private theorem ec60404_4710_1_8629 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5272 j D R z) (ec60404_4710_1_5382 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3106 ec60404_4710_1_3167) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7787 j D R z m T (ec60404_4710_1_7677 j D R z m T)

private theorem ec60404_4710_1_8630 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3106 ec60404_4710_1_3167) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8629 j D R z m T (ec60404_4710_1_6013 j D R z m genericMarker)

private theorem ec60404_4710_1_8644 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 1725378929753998758140654387199)) ec60404_4710_1_4010) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4010 Bool.true (nat_lit 1725378929753998758140654387199) (ec60404_4710_1_8630 j D R z m genericMarker T)

private theorem ec60404_4710_1_8696 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LE.le Real Real.instLE (ec60404_4710_1_4906 z) (ec60404_4710_1_5272 j D R z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3011 ec60404_4710_1_3101) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7944 j D R z m T (ec60404_4710_1_7764 j D R z m T)

private theorem ec60404_4710_1_8697 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3011 ec60404_4710_1_3101) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8696 j D R z m T (ec60404_4710_1_5280 j D R z)

private theorem ec60404_4710_1_8705 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 1725378929753998758140654387199)) ec60404_4710_1_3966) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3966 Bool.false (nat_lit 1725378929753998758140654387199) (ec60404_4710_1_8697 j D R z m T)

private theorem ec60404_4710_1_8714 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4583 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3973 ec60404_4710_1_4583) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_3973 ec60404_4710_1_4583 Bool.false Bool.true (ec60404_4710_1_8705 j D R z m T)

private theorem ec60404_4710_1_8734 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5229 j D R) (ec60404_4710_1_111 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2937 ec60404_4710_1_2978) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7946 j D R z m T (ec60404_4710_1_7893 j D R z m T)

private theorem ec60404_4710_1_8735 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2937 ec60404_4710_1_2978) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_8734 j D R z m T (ec60404_4710_1_5303 j D R z genericMarker)

private theorem ec60404_4710_1_8742 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 74)) ec60404_4710_1_3931) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3931 Bool.true (nat_lit 74) (ec60404_4710_1_8735 j D R z genericMarker m T)

private theorem ec60404_4710_1_8754 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_2778 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3943 ec60404_4710_1_2778) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_3943 ec60404_4710_1_2778 Bool.true Bool.true (ec60404_4710_1_8742 j D R z genericMarker m T)

private theorem ec60404_4710_1_8828 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6575 j D R z m T) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2978 ec60404_4710_1_2716) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7917 j D R z m T (ec60404_4710_1_8239 j D R z m T)

private theorem ec60404_4710_1_8846 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real ec60404_4710_1_135 ec60404_4710_1_157 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2805 ec60404_4710_1_2811) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8174 j D R z m T (ec60404_4710_1_8080 j D R z m T)

private theorem ec60404_4710_1_8847 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2805 ec60404_4710_1_2811) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8846 j D R z m T ec60404_4710_1_83

private theorem ec60404_4710_1_8853 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_3834) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3834 Bool.false (nat_lit 52428799) (ec60404_4710_1_8847 j D R z m T)

private theorem ec60404_4710_1_8854 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @Eq Real ec60404_4710_1_130 ec60404_4710_1_1001 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2793 ec60404_4710_1_2757) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8158 j D R z m T (ec60404_4710_1_8156 j D R z m T)

private theorem ec60404_4710_1_8855 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2793 ec60404_4710_1_2757) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8854 j D R z m T (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec60404_4710_1_8859 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4550 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3849 ec60404_4710_1_4550) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_3849 ec60404_4710_1_4550 Bool.false Bool.false (ec60404_4710_1_8853 j D R z m T)

private theorem ec60404_4710_1_8860 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 52428799)) ec60404_4710_1_3818) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3818 Bool.false (nat_lit 52428799) (ec60404_4710_1_8855 j D R z m T)

private theorem ec60404_4710_1_8864 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4163 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3830 ec60404_4710_1_4163) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_3830 ec60404_4710_1_4163 Bool.false Bool.false (ec60404_4710_1_8860 j D R z m T)

private theorem ec60404_4710_1_8880 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2797 ec60404_4710_1_2743) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8204 j D R z m T (ec60404_4710_1_8237 j D R z m T)

private theorem ec60404_4710_1_8881 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2797 ec60404_4710_1_2743) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8880 j D R z m T OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_8884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 524287)) ec60404_4710_1_3802) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_3802 Bool.true (nat_lit 524287) (ec60404_4710_1_8881 j D R z m T)

private theorem ec60404_4710_1_8887 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4021 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3821 ec60404_4710_1_4021) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_3821 ec60404_4710_1_4021 Bool.true Bool.true (ec60404_4710_1_8884 j D R z m T)

private theorem ec60404_4710_1_8932 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4164 ec60404_4710_1_4172) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8396 j D R z m T (ec60404_4710_1_8347 j D R z m T)

private theorem ec60404_4710_1_8986 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4158 ec60404_4710_1_4089) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8455 j D R z m T (ec60404_4710_1_8478 j D R z m T)

private theorem ec60404_4710_1_8991 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4087 ec60404_4710_1_4146) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8546 j D R z m T (ec60404_4710_1_8375 j D R z m T)

private theorem ec60404_4710_1_9038 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3074 ec60404_4710_1_3868) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7886 j D R z m T (ec60404_4710_1_8828 j D R z m T)

private theorem ec60404_4710_1_9039 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3074 ec60404_4710_1_3868) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9038 j D R z m T (ec60404_4710_1_4966 z)

private theorem ec60404_4710_1_9041 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.mul (Nat.succ (nat_lit 1809190936645729001816094814712627124)) ec60404_4710_1_4305) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6590 j D R z m T ec60404_4710_1_4305 Bool.true (nat_lit 1809190936645729001816094814712627124) (ec60404_4710_1_9039 j D R z m T)

private theorem ec60404_4710_1_9055 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3943 ec60404_4710_1_2778) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_8754 j D R z genericMarker m T (ec60404_4710_1_8282 j D R z m T)

private theorem ec60404_4710_1_9057 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4548 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4294 ec60404_4710_1_4548) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4294 ec60404_4710_1_4548 Bool.true Bool.true (ec60404_4710_1_9055 j D R z genericMarker m T)

private theorem ec60404_4710_1_9097 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3830 ec60404_4710_1_4163) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8864 j D R z m T (ec60404_4710_1_8333 j D R z m T)

private theorem ec60404_4710_1_9145 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3821 ec60404_4710_1_4021) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8887 j D R z m T (ec60404_4710_1_8644 j D R z m genericMarker T)

private theorem ec60404_4710_1_9150 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4064 ec60404_4710_1_4562) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8592 j D R z m T (ec60404_4710_1_8932 j D R z m T)

private theorem ec60404_4710_1_9151 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4654 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4667 ec60404_4710_1_4654) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4667 ec60404_4710_1_4654 Bool.false Bool.false (ec60404_4710_1_9150 j D R z m T)

private theorem ec60404_4710_1_9155 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4050 ec60404_4710_1_4551) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8614 j D R z m T (ec60404_4710_1_8986 j D R z m T)

private theorem ec60404_4710_1_9157 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4123 ec60404_4710_1_4313) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_8496 j D R z m T hT hT' (ec60404_4710_1_9041 j D R z m T)

private theorem ec60404_4710_1_9160 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4162 ec60404_4710_1_4514) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8210 j D R z m T (ec60404_4710_1_9097 j D R z m T)

private theorem ec60404_4710_1_9168 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3849 ec60404_4710_1_4550) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_8859 j D R z m T (ec60404_4710_1_8991 j D R z m T)

private theorem ec60404_4710_1_9169 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4670 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4637 ec60404_4710_1_4670) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4637 ec60404_4710_1_4670 Bool.false Bool.true (ec60404_4710_1_9168 j D R z m T)

private theorem ec60404_4710_1_9178 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_2808 ec60404_4710_1_4480) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_8283 j D R z m T (ec60404_4710_1_9145 j D R z m genericMarker T)

private theorem ec60404_4710_1_9192 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4614 ec60404_4710_1_4644) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_7817 j D R z m T (ec60404_4710_1_9160 j D R z m T)

private theorem ec60404_4710_1_9193 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4755 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4745 ec60404_4710_1_4755) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4745 ec60404_4710_1_4755 Bool.false Bool.true (ec60404_4710_1_9192 j D R z m T)

private theorem ec60404_4710_1_9219 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_3973 ec60404_4710_1_4583) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_8714 j D R z m T (ec60404_4710_1_9157 j D R z m T hT hT')

private theorem ec60404_4710_1_9255 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4294 ec60404_4710_1_4548) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9057 j D R z genericMarker m T (ec60404_4710_1_9178 j D R z m genericMarker_1 T)

private theorem ec60404_4710_1_9256 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4760 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4677 ec60404_4710_1_4760) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4677 ec60404_4710_1_4760 Bool.true Bool.false (ec60404_4710_1_9255 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_9258 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4667 ec60404_4710_1_4654) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) ↦ ec60404_4710_1_9151 j D R z m T (ec60404_4710_1_9155 j D R z m T)

private theorem ec60404_4710_1_9283 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4637 ec60404_4710_1_4670) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_9169 j D R z m T (ec60404_4710_1_9219 j D R z m T hT hT')

private theorem ec60404_4710_1_9309 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4745 ec60404_4710_1_4755) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_9193 j D R z m T (ec60404_4710_1_9283 j D R z m T hT hT')

private theorem ec60404_4710_1_9310 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4677 ec60404_4710_1_4760) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_9256 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_9258 j D R z m T)

private theorem ec60404_4710_1_9311 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4802 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4794 ec60404_4710_1_4802) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4794 ec60404_4710_1_4802 Bool.true Bool.true (ec60404_4710_1_9310 j D R z genericMarker m genericMarker_1 T)

private theorem ec60404_4710_1_9322 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4794 ec60404_4710_1_4802) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_9311 j D R z genericMarker m genericMarker_1 T (ec60404_4710_1_9309 j D R z m T hT hT')

private theorem ec60404_4710_1_9323_q847_oai :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) ec60404_4710_1_4830 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6575 j D R z m T) (Nat.add ec60404_4710_1_4823 ec60404_4710_1_4830) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) ↦ ec60404_4710_1_6588 j D R z m T ec60404_4710_1_4823 ec60404_4710_1_4830 Bool.true Bool.true (ec60404_4710_1_9322 j D R z genericMarker m genericMarker_1 T hT hT')

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9323_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9323_q847_oai
