-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9296_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:22:23.292223+00:00
-- url     : https://prove2.me/submissions/2a052a54-070f-4216-ac93-90b2d646f05d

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

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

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

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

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

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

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

theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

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

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n ⋆ₗ L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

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

theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem reflex (a : ℝ) : a ≤ a := le_refl _
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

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
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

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

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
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

section

section
variable (P : Prop) (a b : ℝ)

theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

end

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

private theorem ec60404_4710_1_132 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_156 :
    ∀ (j : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) b → @Eq Real x y → @Eq Real a b :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_158 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_132 (nat_lit 0)

private theorem ec60404_4710_1_165 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_133 j) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_169 :
    ∀ (j : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_133 j) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) c :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_207 :
    ∀ (j : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_223 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_158 (nat_lit 1)

private theorem ec60404_4710_1_227 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_4710_1_158 (nat_lit 64)

private theorem ec60404_4710_1_228 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) y) :=
  ec60404_4710_1_158 (nat_lit 5)

private theorem ec60404_4710_1_235 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_133 j) → @LE.le Real Real.instLE (ec60404_4710_1_133 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_133 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_133 j)

private theorem ec60404_4710_1_238 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_4710_1_143 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_4710_1_143) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_4710_1_143

private theorem ec60404_4710_1_239 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_4710_1_220 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_4710_1_220

private theorem ec60404_4710_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_4710_1_220 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_220

private theorem ec60404_4710_1_256 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) y) :=
  ec60404_4710_1_158 (nat_lit 8)

private theorem ec60404_4710_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_323 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s ec60404_4710_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_328 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_4710_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_332 :
    @Eq Real ec60404_4710_1_232 ec60404_4710_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec60404_4710_1_232

private theorem ec60404_4710_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_353 :
    ∀ (j : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) j ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast j) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add j ec60404_4710_1_197

private theorem ec60404_4710_1_360 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232

private theorem ec60404_4710_1_397 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast j)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast j)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_239 j hj

private theorem ec60404_4710_1_400 :
    ∀ (y : Real), @LE.le Real Real.instLE ec60404_4710_1_232 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_232 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec60404_4710_1_232

private theorem ec60404_4710_1_408 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s ec60404_4710_1_259 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_412 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_415 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s ec60404_4710_1_343 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_421 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_422 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_259 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_431 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_4710_1_273 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_432 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_433 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_452 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_4710_1_343 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_468 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_343 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_472 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_490 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_492 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_259) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_259

private theorem ec60404_4710_1_494 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_4710_1_393

private theorem ec60404_4710_1_498 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_343) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_343

private theorem ec60404_4710_1_504 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_510 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_4710_1_365 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_4710_1_365) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_4710_1_365

private theorem ec60404_4710_1_520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s ec60404_4710_1_273 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_539 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 → @LE.le Real Real.instLE ec60404_4710_1_364 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364

private theorem ec60404_4710_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_556 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s ec60404_4710_1_474 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_561 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_584 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_593 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s ec60404_4710_1_449 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_594 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec60404_4710_1_466 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_598 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_611 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s ec60404_4710_1_466 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_613 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_643 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_654 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_4710_1_449 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_659 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_663 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec60404_4710_1_474) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec60404_4710_1_474 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec60404_4710_1_474

private theorem ec60404_4710_1_668 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec60404_4710_1_466) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec60404_4710_1_466

private theorem ec60404_4710_1_675 :
    ∀ (j : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_232 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) ec60404_4710_1_232) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_133 j) c) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_133 j) ec60404_4710_1_232

private theorem ec60404_4710_1_691 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_360 R OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hr

private theorem ec60404_4710_1_697 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_700 :
    @LE.le Real Real.instLE ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_715 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_4710_1_136 (nat_lit 1) (nat_lit 0) ec60404_4710_1_232

private theorem ec60404_4710_1_773 :
    ∀ (j : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_133 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_365)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_133 j) ec60404_4710_1_365

private theorem ec60404_4710_1_804 :
    ∀ (j n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast n)) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec60404_4710_1_730 j)

private theorem ec60404_4710_1_824 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_4710_1_359 R) R Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec60404_4710_1_359 R Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_863 :
    ∀ (c : Real), @LE.le Real Real.instLE ec60404_4710_1_382 ec60404_4710_1_232 → @LE.le Real Real.instLE ec60404_4710_1_232 c → @LE.le Real Real.instLE ec60404_4710_1_382 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_382 ec60404_4710_1_232

private theorem ec60404_4710_1_934 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_880 j) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_936 :
    ∀ (j : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_880 j)

private theorem ec60404_4710_1_997 :
    ∀ (j : Nat), @Eq Real (ec60404_4710_1_960 j) (ec60404_4710_1_960 j) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_960 j)

private theorem ec60404_4710_1_1040 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_4710_1_133 j) ec60404_4710_1_365) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_510 (ec60404_4710_1_133 j) (ec60404_4710_1_397 j hj).1

private theorem ec60404_4710_1_1046 :
    ∀ (D : Nat) (R : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_134 D) → @LE.le Real Real.instLE (ec60404_4710_1_134 D) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_877 R) → @LE.le Real Real.instLE (ec60404_4710_1_877 R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)))))))))))))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)

private theorem ec60404_4710_1_1105 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_382) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_382 ec60404_4710_1_232 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_197)

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1350 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_349 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1351 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  fun (R : Real) ↦ ec60404_4710_1_352 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1356 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_148 (ec60404_4710_1_1170 R) :=
  fun (R : Real) ↦ ec60404_4710_1_276 (ec60404_4710_1_1170 R)

private theorem ec60404_4710_1_1404 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_539 (ec60404_4710_1_55 R) ec60404_4710_1_697 (ec60404_4710_1_400 R hr OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_1408 :
    ∀ (R : Real), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) R)) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 0) (ec60404_4710_1_824 R)

private theorem ec60404_4710_1_1477 :
    @LE.le Real Real.instLE ec60404_4710_1_382 ec60404_4710_1_232 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1480 :
    @LE.le Real Real.instLE ec60404_4710_1_232 ec60404_4710_1_382 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_382 ec60404_4710_1_232 ec60404_4710_1_1105

private theorem ec60404_4710_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_148 ec60404_4710_1_1402 :=
  ec60404_4710_1_276 ec60404_4710_1_1402

private theorem ec60404_4710_1_1555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  ec60404_4710_1_352 ec60404_4710_1_1402

private theorem ec60404_4710_1_1557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  ec60404_4710_1_349 ec60404_4710_1_1402

private theorem ec60404_4710_1_1598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1600 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_259 (ec60404_4710_1_1369 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1607 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_214 ec60404_4710_1_1464 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1612 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1613 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1369 j)

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1635 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1614

private theorem ec60404_4710_1_1649 :
    ∀ (j : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1604 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1604 j) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1604 j) (Nat.add k l) Bool.false :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1604 j)

private theorem ec60404_4710_1_1672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1614

private theorem ec60404_4710_1_1815 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) d t :=
  fun (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1822 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1823 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1826 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_259 (ec60404_4710_1_1549 R) :=
  fun (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_1549 R)

private theorem ec60404_4710_1_1843 :
    ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec60404_4710_1_877 R) R Bool.false (nat_lit 2) (nat_lit 1) (ec60404_4710_1_824 R) (@Eq.refl Bool Bool.true)).1 (ec60404_4710_1_691 R hr)

private theorem ec60404_4710_1_1853 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1804 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1858 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1804 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1804 R)

private theorem ec60404_4710_1_1903 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1904 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_259 (ec60404_4710_1_1678 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1913 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1915 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1678 j)

private theorem ec60404_4710_1_1927 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1916 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1932 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1916 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1916 j)

private theorem ec60404_4710_1_1954 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 :=
  ec60404_4710_1_360 ec60404_4710_1_382 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec60404_4710_1_1480

private theorem ec60404_4710_1_1962 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1966 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) d t :=
  fun (j : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1968 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1971 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_259 (ec60404_4710_1_1737 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_1972 :
    ∀ (j d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1988 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_259 (ec60404_4710_1_1735 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_1735 j)

private theorem ec60404_4710_1_1989 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2007 :
    ∀ (D d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) d t :=
  fun (D : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_1737 D)

private theorem ec60404_4710_1_2012 :
    ∀ (D k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1987 D) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2013 :
    ∀ (j k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_1980 j) (Nat.add k l) (Bool.or s t) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2014 :
    ∀ (D : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1987 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1987 D)

private theorem ec60404_4710_1_2015 :
    ∀ (j : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_1980 j) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1980 j)

private theorem ec60404_4710_1_2047 :
    @LE.le Real Real.instLE ec60404_4710_1_403 ec60404_4710_1_980 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_980 ec60404_4710_1_403 ec60404_4710_1_1276

private theorem ec60404_4710_1_2433 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_472 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2448 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_492 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2456 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_408 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2458 :
    ∀ (D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) d t :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_421 (ec60404_4710_1_2262 D R)

private theorem ec60404_4710_1_2463 :
    ∀ (D : Nat) (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) (Nat.add k l) (Bool.or s t) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_2423 D R)

private theorem ec60404_4710_1_2465 :
    ∀ (D : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_2423 D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_2423 D R)

private theorem ec60404_4710_1_2666 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_250 R) :=
  fun (R : Real) ↦ ec60404_4710_1_336 (ec60404_4710_1_1170 R) ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)

private theorem ec60404_4710_1_2931 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE x (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2933 :
    ∀ (j D : Nat) (R x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_4710_1_2915 j D R) → @LE.le Real Real.instLE y (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2934 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2915 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2940 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2942 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2951 :
    ∀ (j D : Nat) (R x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_2915 j D R)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_2915 j D R)) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_2915 j D R) (nat_lit 1048576)

private theorem ec60404_4710_1_2955 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_2989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_648 :=
  ec60404_4710_1_336 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548

private theorem ec60404_4710_1_3055 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_494 (ec60404_4710_1_2915 j D R)

private theorem ec60404_4710_1_3066 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_148 ec60404_4710_1_1104 :=
  fun (j : Nat) ↦ ec60404_4710_1_1607 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)

private theorem ec60404_4710_1_3093 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_637 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3249 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_323 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3253 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_281 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3256 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_274 (ec60404_4710_1_3143 j D R)

private theorem ec60404_4710_1_3329 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_148 (ec60404_4710_1_1279 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1815 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)

private theorem ec60404_4710_1_3411 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_148 (ec60404_4710_1_1250 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)

private theorem ec60404_4710_1_3514 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_148 (ec60404_4710_1_1459 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)

private theorem ec60404_4710_1_3516 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_148 (ec60404_4710_1_1043 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)

private theorem ec60404_4710_1_3538 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) d t :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_433 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3543 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_432 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3544 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_520 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3545 :
    ∀ (j D : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_504 (ec60404_4710_1_3436 j D R)

private theorem ec60404_4710_1_3555 :
    ∀ (j D : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_3542 j D R) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3565 :
    ∀ (j D : Nat) (R x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_3542 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3542 j D R)

private theorem ec60404_4710_1_3718 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1369 j) ec60404_4710_1_79 ec60404_4710_1_648 :=
  fun (j : Nat) ↦ ec60404_4710_1_1607 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)

private theorem ec60404_4710_1_3903 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1549 R) ec60404_4710_1_79 (ec60404_4710_1_1073 R) :=
  fun (R : Real) ↦ ec60404_4710_1_1815 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)

private theorem ec60404_4710_1_3921 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_148 (ec60404_4710_1_1354 D R) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2458 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)

private theorem ec60404_4710_1_3946 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1678 j) ec60404_4710_1_79 (ec60404_4710_1_1013 j) :=
  fun (j : Nat) ↦ ec60404_4710_1_1913 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)

private theorem ec60404_4710_1_3959 :
    ∀ (j : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1735 j) ec60404_4710_1_79 ec60404_4710_1_776 :=
  fun (j : Nat) ↦ ec60404_4710_1_1966 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)

private theorem ec60404_4710_1_4004 :
    ∀ (D : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_1737 D) ec60404_4710_1_79 (ec60404_4710_1_1103 D) :=
  fun (D : Nat) ↦ ec60404_4710_1_2007 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)

private theorem ec60404_4710_1_4298 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2933 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4299 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_1249 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2931 j D R ec60404_4710_1_1249 (ec60404_4710_1_2462 j D R) (ec60404_4710_1_2934 j D R)

private theorem ec60404_4710_1_4310 :
    ∀ (D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_2262 D R) ec60404_4710_1_79 (ec60404_4710_1_634 D) :=
  fun (D : Nat) (R : Real) ↦ ec60404_4710_1_2458 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)

private theorem ec60404_4710_1_4391 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 ec60404_4710_1_587 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_263 (ec60404_4710_1_3143 j D R) ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)

private theorem ec60404_4710_1_4497 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_221 ec60404_4710_1_1368 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)

private theorem ec60404_4710_1_4530 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (ec60404_4710_1_2025 D R) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2933 j D R (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R) (ec60404_4710_1_4298 j D R)

private theorem ec60404_4710_1_4597 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_2951 j D R (ec60404_4710_1_940 j) (ec60404_4710_1_2931 j D R (ec60404_4710_1_992 j) (ec60404_4710_1_2025 D R) (ec60404_4710_1_4298 j D R))).1

private theorem ec60404_4710_1_4606 :
    ∀ (j D : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 (ec60404_4710_1_3436 j D R) ec60404_4710_1_36 ec60404_4710_1_544 :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3538 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)

private theorem ec60404_4710_1_4658 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ (ec60404_4710_1_2951 j D R (ec60404_4710_1_1290 D R) (ec60404_4710_1_2931 j D R (ec60404_4710_1_1309 D R) ec60404_4710_1_1155 (ec60404_4710_1_4530 j D R))).1

private theorem ec60404_4710_1_4703 :
    @LT.lt Real Real.instLT ec60404_4710_1_1091 ec60404_4710_1_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (Nat.add ec60404_4710_1_570 ec60404_4710_1_429) ec60404_4710_1_1091 ec60404_4710_1_357 (Nat.mul (nat_lit 10) ec60404_4710_1_465) (Nat.mul (nat_lit 7) ec60404_4710_1_347) (ec60404_4710_1_1635 ec60404_4710_1_1001 ec60404_4710_1_465 (nat_lit 10) (ec60404_4710_1_1598 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1672 ec60404_4710_1_232 ec60404_4710_1_347 (nat_lit 7) (ec60404_4710_1_1611 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1614 ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_570 ec60404_4710_1_429 (ec60404_4710_1_1672 ec60404_4710_1_1001 ec60404_4710_1_486 (nat_lit 100) (ec60404_4710_1_1611 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1635 ec60404_4710_1_232 ec60404_4710_1_279 (nat_lit 70) (ec60404_4710_1_1598 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_4710 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 :=
  ec60404_4710_1_315 ec60404_4710_1_1402 ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1551) (ec60404_4710_1_1555 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1551 ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1551 ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1551) (ec60404_4710_1_1557 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1551 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1551 ec60404_4710_1_232 ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1555 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989)) (ec60404_4710_1_1557 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) ec60404_4710_1_1276))

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4725 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_4718

private theorem ec60404_4710_1_4731 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 ec60404_4710_1_130 ec60404_4710_1_4718 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_130 ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec60404_4710_1_4756 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_412 (ec60404_4710_1_1369 j) (ec60404_4710_1_806 ec60404_4710_1_1378) ec60404_4710_1_232 (ec60404_4710_1_133 j) ec60404_4710_1_424 ec60404_4710_1_718 (ec60404_4710_1_1613 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3718 j)) (ec60404_4710_1_1612 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1604 j) ec60404_4710_1_734 ec60404_4710_1_1378 Bool.false Bool.false (ec60404_4710_1_1649 j OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1604 j)) (ec60404_4710_1_1613 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)) ec60404_4710_1_1329) (ec60404_4710_1_1649 j (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec60404_4710_1_365 ec60404_4710_1_232) (ec60404_4710_1_133 j) ec60404_4710_1_1014 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1604 j) ec60404_4710_1_365 ec60404_4710_1_232 ec60404_4710_1_619 ec60404_4710_1_500 (ec60404_4710_1_1612 j ec60404_4710_1_79 ec60404_4710_1_365 ec60404_4710_1_648 (ec60404_4710_1_3066 j)) (ec60404_4710_1_1612 j (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3718 j))) (ec60404_4710_1_1613 j ec60404_4710_1_148 (ec60404_4710_1_133 j) ec60404_4710_1_1104 (ec60404_4710_1_1600 j)) (ec60404_4710_1_397 j hj).2))

private theorem ec60404_4710_1_4785 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1735 j) (ec60404_4710_1_712 ec60404_4710_1_1814) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1980 j)) (ec60404_4710_1_1972 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2013 j ec60404_4710_1_566 ec60404_4710_1_1814 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j)) ec60404_4710_1_1329) (ec60404_4710_1_2013 j ec60404_4710_1_855 ec60404_4710_1_1381 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1980 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_988 j) (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_2015 j) (ec60404_4710_1_1968 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (ec60404_4710_1_1040 j hj)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1980 j) (ec60404_4710_1_988 j) (ec60404_4710_1_807 j) ec60404_4710_1_718 ec60404_4710_1_1006 (ec60404_4710_1_1972 j ec60404_4710_1_148 (ec60404_4710_1_988 j) (ec60404_4710_1_1043 j) (ec60404_4710_1_1988 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1980 j) (ec60404_4710_1_133 j) ec60404_4710_1_501 ec60404_4710_1_551 ec60404_4710_1_500 (ec60404_4710_1_1968 j ec60404_4710_1_79 (ec60404_4710_1_133 j) ec60404_4710_1_776 (ec60404_4710_1_3516 j)) (ec60404_4710_1_1972 j (nat_lit 1) ec60404_4710_1_365 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3959 j))) (ec60404_4710_1_773 j))))

private theorem ec60404_4710_1_4787 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_422 (ec60404_4710_1_1737 D) (ec60404_4710_1_806 ec60404_4710_1_1730) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_134 D) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1987 D)) (ec60404_4710_1_1962 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_2012 D ec60404_4710_1_734 ec60404_4710_1_1730 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D)) ec60404_4710_1_1329) (ec60404_4710_1_2012 D ec60404_4710_1_566 ec60404_4710_1_1370 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1987 D) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_968 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2014 D) (ec60404_4710_1_1989 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (ec60404_4710_1_510 (ec60404_4710_1_134 D) (ec60404_4710_1_239 D hd).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_1987 D) (ec60404_4710_1_968 D) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_134 D) ec60404_4710_1_501) ec60404_4710_1_500 ec60404_4710_1_1143 (ec60404_4710_1_1962 D (nat_lit 1) (ec60404_4710_1_968 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4004 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_1987 D) (ec60404_4710_1_134 D) ec60404_4710_1_501 ec60404_4710_1_772 ec60404_4710_1_619 (ec60404_4710_1_1989 D ec60404_4710_1_148 (ec60404_4710_1_134 D) (ec60404_4710_1_1459 D) (ec60404_4710_1_1971 D)) (ec60404_4710_1_1962 D ec60404_4710_1_79 ec60404_4710_1_365 (ec60404_4710_1_1103 D) (ec60404_4710_1_3514 D))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_4710_1_134 D) ec60404_4710_1_365))))

private theorem ec60404_4710_1_4788 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules D).2 (ec60404_4710_1_4787 D hd)

private theorem ec60404_4710_1_4790 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) ↦ ec60404_4710_1_539 (ec60404_4710_1_244 D) ec60404_4710_1_697 (ec60404_4710_1_400 (ec60404_4710_1_134 D) (ec60404_4710_1_4788 D hd) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_4805 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R)) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).1 (ec60404_4710_1_4787 D hd) (ec60404_4710_1_315 (ec60404_4710_1_1170 R) ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_877 R) (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1357 R)) (ec60404_4710_1_1351 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_1357 R) ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_1357 R) ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1357 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_1357 R)) (ec60404_4710_1_1350 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R)) (ec60404_4710_1_691 R hr))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1357 R) (ec60404_4710_1_3 R) (ec60404_4710_1_877 R) ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_1357 R) R ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1351 R (nat_lit 1) R (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_2666 R))) (ec60404_4710_1_1350 R ec60404_4710_1_79 (ec60404_4710_1_877 R) (ec60404_4710_1_250 R) (ec60404_4710_1_1356 R)) (ec60404_4710_1_1408 R))))

private theorem ec60404_4710_1_4806 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_134 D) (ec60404_4710_1_877 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_134 D)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_877 R))) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ (ec60404_4710_1_1046 D R).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_4805 D hd R hr)

private theorem ec60404_4710_1_4810 :
    ∀ (j D : Nat) (R : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_328 (ec60404_4710_1_3143 j D R) ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3253 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3255 j D R) ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3255 j D R) ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_3255 j D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_3255 j D R)) (ec60404_4710_1_3256 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_3255 j D R) ec60404_4710_1_379 (ec60404_4710_1_2915 j D R) ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_3255 j D R) ec60404_4710_1_232 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_3253 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_4391 j D R))) (ec60404_4710_1_3256 j D R ec60404_4710_1_100 (ec60404_4710_1_2915 j D R) ec60404_4710_1_587 (ec60404_4710_1_3249 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_232 (ec60404_4710_1_2931 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4813 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4810 j D R)

private theorem ec60404_4710_1_4820 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_422 (ec60404_4710_1_1678 j) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1916 j)) (ec60404_4710_1_1903 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1932 j ec60404_4710_1_734 ec60404_4710_1_1819 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_4785 j hj)) (ec60404_4710_1_1932 j ec60404_4710_1_855 ec60404_4710_1_1363 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1916 j) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1927 j) (ec60404_4710_1_1915 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 ec60404_4710_1_1954)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1916 j) (ec60404_4710_1_723 j) (ec60404_4710_1_880 j) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1916 j) (ec60404_4710_1_133 j) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1903 j ec60404_4710_1_79 (ec60404_4710_1_133 j) (ec60404_4710_1_1013 j) (ec60404_4710_1_3411 j)) (ec60404_4710_1_1903 j ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_1250 j) (ec60404_4710_1_1904 j))) (ec60404_4710_1_1915 j (nat_lit 1) (ec60404_4710_1_880 j) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3946 j)) (ec60404_4710_1_353 j))))

private theorem ec60404_4710_1_4826 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_431 (ec60404_4710_1_3436 j D R) ec60404_4710_1_1914 ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) ec60404_4710_1_616 ec60404_4710_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_3542 j D R) ec60404_4710_1_232 ec60404_4710_1_420 (nat_lit 2097152) (ec60404_4710_1_3545 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3543 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_3542 j D R) ec60404_4710_1_1158 ec60404_4710_1_1187 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_3542 j D R) ec60404_4710_1_1081 Bool.false (nat_lit 1048575) (ec60404_4710_1_3555 j D R ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_657 ec60404_4710_1_592 (ec60404_4710_1_3565 j D R ec60404_4710_1_232 ec60404_4710_1_414 (nat_lit 2) (ec60404_4710_1_3543 j D R (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_4710_1_4606 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R)) ec60404_4710_1_2047)) (ec60404_4710_1_3555 j D R ec60404_4710_1_1021 (ec60404_4710_1_2915 j D R) ec60404_4710_1_794 ec60404_4710_1_719 (ec60404_4710_1_3565 j D R ec60404_4710_1_980 ec60404_4710_1_569 (nat_lit 1048576) (ec60404_4710_1_3543 j D R ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 (ec60404_4710_1_4497 j D R))) (ec60404_4710_1_3545 j D R ec60404_4710_1_221 (ec60404_4710_1_2915 j D R) ec60404_4710_1_1368 (ec60404_4710_1_3544 j D R)) (ec60404_4710_1_2951 j D R ec60404_4710_1_980 (ec60404_4710_1_2933 j D R ec60404_4710_1_378 ec60404_4710_1_1028 (ec60404_4710_1_4299 j D R))).1))

private theorem ec60404_4710_1_4834 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_2423 D R) (Nat.add ec60404_4710_1_566 ec60404_4710_1_1777) (Bool.or Bool.false Bool.true) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_2463 D R ec60404_4710_1_566 ec60404_4710_1_1777 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_244 D) (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_4790 D hd)) (ec60404_4710_1_2463 D R ec60404_4710_1_734 ec60404_4710_1_1390 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_2423 D R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_2465 D R) (ec60404_4710_1_2433 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R)) (ec60404_4710_1_422 (ec60404_4710_1_1549 R) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_939 R) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_1804 R)) (ec60404_4710_1_1823 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_1853 R ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_55 R) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1404 R hr)) (ec60404_4710_1_1853 R ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_1804 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_130 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_1858 R) (ec60404_4710_1_1822 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R)) ec60404_4710_1_4731) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_1804 R) (ec60404_4710_1_376 R) (ec60404_4710_1_939 R) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_1804 R) (ec60404_4710_1_55 R) ec60404_4710_1_130 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_1823 R ec60404_4710_1_79 (ec60404_4710_1_55 R) (ec60404_4710_1_1073 R) (ec60404_4710_1_3329 R)) (ec60404_4710_1_1823 R ec60404_4710_1_148 ec60404_4710_1_130 (ec60404_4710_1_1279 R) (ec60404_4710_1_1826 R))) (ec60404_4710_1_1822 R (nat_lit 1) (ec60404_4710_1_939 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_3903 R)) (ec60404_4710_1_1843 R hr)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_2423 D R) (ec60404_4710_1_1107 D R) (ec60404_4710_1_1241 D R) ec60404_4710_1_1033 ec60404_4710_1_772 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_2423 D R) (ec60404_4710_1_244 D) (ec60404_4710_1_939 R) ec60404_4710_1_500 ec60404_4710_1_619 (ec60404_4710_1_2448 D R (nat_lit 1) (ec60404_4710_1_244 D) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_4310 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_79 (ec60404_4710_1_939 R) (ec60404_4710_1_634 D) (ec60404_4710_1_3921 D R))) (ec60404_4710_1_2433 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (ec60404_4710_1_4806 D hd R hr)))

private theorem ec60404_4710_1_4835 :
    ∀ (D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) :=
  fun (D : Nat) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) ↦ ec60404_4710_1_422 (ec60404_4710_1_2262 D R) ec60404_4710_1_2090 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_1241 D R) (nat_lit 0) ec60404_4710_1_718 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_2423 D R)) (ec60404_4710_1_2448 D R ec60404_4710_1_148 (ec60404_4710_1_1241 D R) (ec60404_4710_1_1354 D R) (ec60404_4710_1_2456 D R)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_4834 D hd R hr)

private theorem ec60404_4710_1_4871 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4820 j hj

private theorem ec60404_4710_1_4883 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4785 j hj

private theorem ec60404_4710_1_4890 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4756 j hj

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4899 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4658 j D R

private theorem ec60404_4710_1_4904 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n x → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) x :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2942 j D R

private theorem ec60404_4710_1_4905 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4813 j D R

private theorem ec60404_4710_1_4909 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_3055 j D R

private theorem ec60404_4710_1_4912 :
    ∀ (j D : Nat) (R c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_2915 j D R) → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2940 j D R

private theorem ec60404_4710_1_4927 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE ec60404_4710_1_393 (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4826 j D R

private theorem ec60404_4710_1_4929 :
    ∀ (j D : Nat) (R : Real) (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_2955 j D R

private theorem ec60404_4710_1_4931 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4597 j D R

private theorem ec60404_4710_1_4933 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4895 j D R z genericMarker).1

private theorem ec60404_4710_1_4957 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_4959 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4928 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4928 z)).2.1

private theorem ec60404_4710_1_4970 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False) → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4948 z) ec60404_4710_1_384

private theorem ec60404_4710_1_4971 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_4710_1_232) :=
  fun (z : Nat) ↦ ec60404_4710_1_227 (ec60404_4710_1_4948 z) ec60404_4710_1_232

private theorem ec60404_4710_1_4975 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z)

private theorem ec60404_4710_1_4982 :
    ∀ (z : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_4710_1_111 z) ec60404_4710_1_173 (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_4984 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 z) → @LE.le Real Real.instLE (ec60404_4710_1_111 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4982 z).2

private theorem ec60404_4710_1_4987 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4948 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4948 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4948 z)).2.1

private theorem ec60404_4710_1_4988 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_4710_1_173 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4984 z).2.1

private theorem ec60404_4710_1_5004 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (z : Nat) ↦ (ec60404_4710_1_4982 z).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_5009 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5013 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4990 j D R z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4990 j D R z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4990 j D R z) (nat_lit 1048576)

private theorem ec60404_4710_1_5014 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5015 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5016 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4990 j D R z)

private theorem ec60404_4710_1_5032 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_659 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5033 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) d t :=
  fun (z : Nat) ↦ ec60404_4710_1_547 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5034 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_449 (ec60404_4710_1_5029 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_593 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5035 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_643 (ec60404_4710_1_5029 z)

private theorem ec60404_4710_1_5038 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5041 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5042 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5045 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5046 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5030 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5030 z)

private theorem ec60404_4710_1_5054 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4896 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4896 z)).2.1 (ec60404_4710_1_5004 z)

private theorem ec60404_4710_1_5055 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_274 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5057 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → @LE.le Real Real.instLE (ec60404_4710_1_4980 z) ec60404_4710_1_1303) → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384) (ec60404_4710_1_4980 z) ec60404_4710_1_1303

private theorem ec60404_4710_1_5059 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_323 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5060 :
    ∀ (j D : Nat) (R : Real) (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_281 (ec60404_4710_1_5047 j D R z)

private theorem ec60404_4710_1_5061 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1189 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_4710_1_1189) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_1189 Bool.true (nat_lit 9)

private theorem ec60404_4710_1_5073 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1252 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_937 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_1252 ec60404_4710_1_937) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_1252 ec60404_4710_1_937 Bool.true Bool.true

private theorem ec60404_4710_1_5091 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @id (ec60404_4710_1_2962 j D R (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R) z (ec60404_4710_1_4933 j D R z genericMarker).2)

private theorem ec60404_4710_1_5103 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_111 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 3) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5104 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5106 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) d t :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5108 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 2) (ec60404_4710_1_111 z) (ec60404_4710_1_5091 j D R z genericMarker)

private theorem ec60404_4710_1_5110 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_546 (ec60404_4710_1_5102 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5111 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5077488442381442534041195600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5077488442381442534041195600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5077488442381442534041195600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_546 d) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)

private theorem ec60404_4710_1_5112 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5113 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5114 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5115 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5116 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5105 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5105 z)

private theorem ec60404_4710_1_5117 :
    ∀ (z n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) ec60404_4710_1_232 ec60404_4710_1_722 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_722) :=
  fun (z : Nat) ↦ ec60404_4710_1_5114 z ec60404_4710_1_232 ec60404_4710_1_722

private theorem ec60404_4710_1_5119 :
    ∀ (z : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (ec60404_4710_1_4928 z) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5105 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) y) (Nat.add k l) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5105 z) (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_5121 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4928 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 2) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5122 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_2915 j D R) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4929 j D R (nat_lit 1) (ec60404_4710_1_4928 z) (ec60404_4710_1_5108 j D R z genericMarker)

private theorem ec60404_4710_1_5125 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_298 (ec60404_4710_1_5026 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)

private theorem ec60404_4710_1_5128 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_111 z) ec60404_4710_1_173) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4984 z).1 (ec60404_4710_1_4912 j D R (ec60404_4710_1_111 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5103 j D R z genericMarker))

private theorem ec60404_4710_1_5129 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1

private theorem ec60404_4710_1_5130 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_5024 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_263 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)

private theorem ec60404_4710_1_5136 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_2915 j D R) (ec60404_4710_1_4980 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4904 j D R (nat_lit 0) (ec60404_4710_1_4980 z) (ec60404_4710_1_4929 j D R (nat_lit 0) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5139 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4912 j D R (ec60404_4710_1_4948 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_4904 j D R (nat_lit 1) (ec60404_4710_1_4948 z) (ec60404_4710_1_5122 j D R z genericMarker))

private theorem ec60404_4710_1_5141 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4959 z (ec60404_4710_1_4957 z (ec60404_4710_1_4912 j D R (ec60404_4710_1_4928 z) (ec60404_4710_1_4905 j D R) (ec60404_4710_1_5121 j D R z genericMarker)))

private theorem ec60404_4710_1_5143 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_188 (ec60404_4710_1_5020 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)

private theorem ec60404_4710_1_5147 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_478 (ec60404_4710_1_5048 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z)

private theorem ec60404_4710_1_5150 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z) ec60404_4710_1_117 (ec60404_4710_1_5003 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5033 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5151 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 ec60404_4710_1_117) :=
  fun (z : Nat) ↦ ec60404_4710_1_5032 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z)

private theorem ec60404_4710_1_5156 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 ec60404_4710_1_293) :=
  fun (z : Nat) ↦ ec60404_4710_1_5104 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z)

private theorem ec60404_4710_1_5157 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_293 (ec60404_4710_1_4997 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z)

private theorem ec60404_4710_1_5158 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_4710_1_809) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5042 z ec60404_4710_1_809 Bool.true (nat_lit 20971071) (ec60404_4710_1_5046 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_748 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5030 z)) (ec60404_4710_1_5151 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_4710_1_5159 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_215 ec60404_4710_1_1427 :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)

private theorem ec60404_4710_1_5160 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) ec60404_4710_1_58 ec60404_4710_1_683 :=
  fun (z : Nat) ↦ ec60404_4710_1_5106 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z)

private theorem ec60404_4710_1_5161 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_546 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_4710_1_5104 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5077488442381442534041195600)) (ec60404_4710_1_5160 z)

private theorem ec60404_4710_1_5163 :
    ∀ (z : Nat), @LT.lt Real Real.instLT ec60404_4710_1_393 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_859 ec60404_4710_1_645) Bool.true :=
  fun (z : Nat) ↦ ec60404_4710_1_5046 z ec60404_4710_1_393 (ec60404_4710_1_4980 z) ec60404_4710_1_859 ec60404_4710_1_645 (ec60404_4710_1_5038 z ec60404_4710_1_232 ec60404_4710_1_756 (nat_lit 2097152) (ec60404_4710_1_5035 z ec60404_4710_1_117 ec60404_4710_1_232 (ec60404_4710_1_5003 z) (ec60404_4710_1_5143 z))) (ec60404_4710_1_5032 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z))

private theorem ec60404_4710_1_5164 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_5029 z)) ec60404_4710_1_2886 Bool.true → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_654 (ec60404_4710_1_5029 z) ec60404_4710_1_2886 ec60404_4710_1_1303 (ec60404_4710_1_4980 z) ec60404_4710_1_1379 ec60404_4710_1_692 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5030 z) ec60404_4710_1_364 ec60404_4710_1_1069 ec60404_4710_1_812 ec60404_4710_1_986 (ec60404_4710_1_5032 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (ec60404_4710_1_5041 z ec60404_4710_1_1001 ec60404_4710_1_904 (nat_lit 64) (ec60404_4710_1_5032 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z)))) (ec60404_4710_1_5035 z (nat_lit 1) (ec60404_4710_1_4980 z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5150 z)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_5165 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) ec60404_4710_1_1748 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5030 z) (Nat.add ec60404_4710_1_2057 ec60404_4710_1_1748) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_4710_1_5045 z ec60404_4710_1_2057 ec60404_4710_1_1748 Bool.true Bool.true (ec60404_4710_1_5045 z ec60404_4710_1_994 ec60404_4710_1_1466 Bool.false Bool.true (ec60404_4710_1_5042 z ec60404_4710_1_930 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5030 z) ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_810 (nat_lit 0) (ec60404_4710_1_5035 z ec60404_4710_1_188 ec60404_4710_1_364 (ec60404_4710_1_5020 z) (ec60404_4710_1_5125 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5030 z)) ec60404_4710_1_700)) (ec60404_4710_1_5042 z ec60404_4710_1_1399 Bool.true (nat_lit 63) (ec60404_4710_1_5046 z ec60404_4710_1_1091 ec60404_4710_1_357 ec60404_4710_1_970 ec60404_4710_1_818 (ec60404_4710_1_5038 z ec60404_4710_1_1001 ec60404_4710_1_911 (nat_lit 10) (ec60404_4710_1_5035 z ec60404_4710_1_298 ec60404_4710_1_1001 (ec60404_4710_1_5026 z) (ec60404_4710_1_5034 z))) (ec60404_4710_1_5041 z ec60404_4710_1_232 ec60404_4710_1_748 (nat_lit 7) (ec60404_4710_1_5151 z)) ec60404_4710_1_4703)))

private theorem ec60404_4710_1_5167 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_328 (ec60404_4710_1_5047 j D R z) ec60404_4710_1_1355 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) (nat_lit 0) ec60404_4710_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5060 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5058 j D R z) ec60404_4710_1_801 ec60404_4710_1_974 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5058 j D R z) ec60404_4710_1_670 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5058 j D R z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4926 j D R) (nat_lit 0) ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5058 j D R z)) (ec60404_4710_1_5055 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z)) (ec60404_4710_1_4810 j D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5058 j D R z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4926 j D R)) (ec60404_4710_1_4990 j D R z) ec60404_4710_1_557 ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5058 j D R z) (ec60404_4710_1_4926 j D R) ec60404_4710_1_439 (nat_lit 1048576) (ec60404_4710_1_5060 j D R z ec60404_4710_1_100 (ec60404_4710_1_4926 j D R) (ec60404_4710_1_5024 j D R z) (ec60404_4710_1_5059 j D R z))) (ec60404_4710_1_5055 j D R z (nat_lit 1) (ec60404_4710_1_4990 j D R z) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5130 j D R z)) (ec60404_4710_1_5013 j D R z (ec60404_4710_1_4926 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_4918 j D R) (ec60404_4710_1_4953 z) (ec60404_4710_1_5009 j D R z))).1)))

private theorem ec60404_4710_1_5168 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_4970 z (ec60404_4710_1_5057 z (ec60404_4710_1_4971 z (ec60404_4710_1_5139 j D R z genericMarker)) (ec60404_4710_1_5164 z (ec60404_4710_1_5165 z (ec60404_4710_1_5073 z (ec60404_4710_1_5061 z (ec60404_4710_1_5163 z (ec60404_4710_1_4909 j D R (ec60404_4710_1_4980 z) (ec60404_4710_1_4927 j D R) (ec60404_4710_1_5136 j D R z genericMarker)))) (ec60404_4710_1_5158 z)))))

private theorem ec60404_4710_1_5170 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4896 z) (ec60404_4710_1_4919 z) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4896 z) (ec60404_4710_1_4919 z)) (ec60404_4710_1_4958 z) (ec60404_4710_1_4956 z) (ec60404_4710_1_256 (ec60404_4710_1_4896 z) (ec60404_4710_1_111 z) (ec60404_4710_1_5128 j D R z genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5077488442381442534041195600) ec60404_4710_1_546 (ec60404_4710_1_5102 z) (Nat.add ec60404_4710_1_1931 ec60404_4710_1_3366) (ec60404_4710_1_4956 z) (ec60404_4710_1_4958 z) (ec60404_4710_1_999 ec60404_4710_1_918) (ec60404_4710_1_702 ec60404_4710_1_215) (ec60404_4710_1_5119 z ec60404_4710_1_1079 ec60404_4710_1_952 ec60404_4710_1_918 (ec60404_4710_1_5156 z) (ec60404_4710_1_5114 z ec60404_4710_1_1001 ec60404_4710_1_858 (nat_lit 8) (ec60404_4710_1_5104 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z)))) (ec60404_4710_1_5111 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)) (nat_lit 24) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5112 z ec60404_4710_1_1931 ec60404_4710_1_3366 Bool.true Bool.true (ec60404_4710_1_5112 z ec60404_4710_1_1409 ec60404_4710_1_941 Bool.true Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_1320 Bool.true (nat_lit 1) (ec60404_4710_1_5113 z ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_931 ec60404_4710_1_845 (ec60404_4710_1_5115 z ec60404_4710_1_1001 ec60404_4710_1_829 (nat_lit 100) (ec60404_4710_1_5111 z ec60404_4710_1_58 ec60404_4710_1_1001 ec60404_4710_1_683 (ec60404_4710_1_5159 z))) (ec60404_4710_1_5117 z (nat_lit 70) (ec60404_4710_1_5161 z)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec60404_4710_1_5116 z ec60404_4710_1_875 Bool.true (nat_lit 1269372110595360632340479859) (ec60404_4710_1_5113 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_722 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5105 z)) (ec60404_4710_1_5161 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec60404_4710_1_5112 z ec60404_4710_1_1553 ec60404_4710_1_2816 Bool.false Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_1482 Bool.false (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5105 z) (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_1037 ec60404_4710_1_883 (ec60404_4710_1_5115 z (ec60404_4710_1_4928 z) ec60404_4710_1_977 (nat_lit 43) (ec60404_4710_1_5111 z ec60404_4710_1_293 (ec60404_4710_1_4928 z) (ec60404_4710_1_4997 z) (ec60404_4710_1_5147 z))) (ec60404_4710_1_5104 z ec60404_4710_1_215 (ec60404_4710_1_4958 z) ec60404_4710_1_1427 (ec60404_4710_1_5157 z)) (ec60404_4710_1_4988 z))) (ec60404_4710_1_5112 z ec60404_4710_1_2099 ec60404_4710_1_1509 Bool.true Bool.true (ec60404_4710_1_5116 z ec60404_4710_1_2042 Bool.true (nat_lit 1049) (ec60404_4710_1_5113 z (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_1066 ec60404_4710_1_1383 (ec60404_4710_1_5115 z (ec60404_4710_1_4948 z) ec60404_4710_1_1022 (nat_lit 65536) (ec60404_4710_1_5111 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z))) (ec60404_4710_1_5119 z ec60404_4710_1_379 ec60404_4710_1_952 ec60404_4710_1_839 (ec60404_4710_1_5156 z) (ec60404_4710_1_5117 z (nat_lit 1048576) (ec60404_4710_1_5161 z))) (ec60404_4710_1_5141 j D R z genericMarker))) (ec60404_4710_1_5116 z ec60404_4710_1_1433 Bool.true (nat_lit 68812799) (ec60404_4710_1_5113 z ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_830 ec60404_4710_1_1008 (ec60404_4710_1_5115 z ec60404_4710_1_232 ec60404_4710_1_793 (nat_lit 18446744073709551616) (ec60404_4710_1_5111 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5077488442381442534041195600)) (ec60404_4710_1_5160 z))) (ec60404_4710_1_5104 z ec60404_4710_1_478 (ec60404_4710_1_4948 z) (ec60404_4710_1_5048 z) (ec60404_4710_1_5110 z)) (ec60404_4710_1_5168 j D R z genericMarker))))))))

private theorem ec60404_4710_1_5173 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4883 j hj

private theorem ec60404_4710_1_5180 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5190 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LE.le Real Real.instLE ec60404_4710_1_232 (ec60404_4710_1_133 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4890 j hj

private theorem ec60404_4710_1_5191 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_880 j) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) ↦ ec60404_4710_1_4871 j hj

private theorem ec60404_4710_1_5218 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).1

private theorem ec60404_4710_1_5226 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_940 j)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4931 j D R

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5233 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5236 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec60404_4710_1_923 m) ec60404_4710_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@Nat.cast Real Real.instNatCast ec60404_4710_1_197)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec60404_4710_1_923 m) ec60404_4710_1_197

private theorem ec60404_4710_1_5241 :
    ∀ (j D : Nat) (R : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_1290 D R)) (ec60404_4710_1_2915 j D R) :=
  fun (j D : Nat) (R : Real) ↦ ec60404_4710_1_4899 j D R

private theorem ec60404_4710_1_5244 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.1 ec60404_4710_1_4710

private theorem ec60404_4710_1_5251 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5227 j D R z m genericMarker).1

private theorem ec60404_4710_1_5259 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5167 j D R z

private theorem ec60404_4710_1_5261 :
    ∀ (j D : Nat) (R : Real) (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4990 j D R z) → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5014 j D R z

private theorem ec60404_4710_1_5264 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) x :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5015 j D R z

private theorem ec60404_4710_1_5268 :
    ∀ (j D : Nat) (R : Real) (z : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_4710_1_4896 z)) (ec60404_4710_1_4990 j D R z) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5129 j D R z

private theorem ec60404_4710_1_5293 :
    ∀ (j D : Nat) (R : Real) (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (j D : Nat) (R : Real) (z : Nat) ↦ ec60404_4710_1_5016 j D R z

private theorem ec60404_4710_1_5297 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec60404_4710_1_5284 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5301 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_995 m)

private theorem ec60404_4710_1_5307 :
    ∀ (j m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec60404_4710_1_730 j) (ec60404_4710_1_5235 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_730 j)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_5235 m))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_804 j (ec60404_4710_1_5235 m)

private theorem ec60404_4710_1_5313 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5141 j D R z genericMarker

private theorem ec60404_4710_1_5315 :
    ∀ (m : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) y) b → @Eq Real x y → @Eq Real a b :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5316 :
    ∀ (j m : Nat), @Eq Real (ec60404_4710_1_5258 j m) (ec60404_4710_1_5258 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5258 j m)

private theorem ec60404_4710_1_5324 :
    ∀ (m : Nat), @Eq Real (ec60404_4710_1_5284 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5325 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5170 j D R z genericMarker

private theorem ec60404_4710_1_5326 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5168 j D R z genericMarker

private theorem ec60404_4710_1_5336 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m)

private theorem ec60404_4710_1_5341 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).1

private theorem ec60404_4710_1_5352 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5231 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5231 m)).2.1

private theorem ec60404_4710_1_5356 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_880 j) → @LE.le Real Real.instLE (ec60404_4710_1_880 j) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LE.le Real Real.instLE (ec60404_4710_1_5284 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_936 j (ec60404_4710_1_5284 m)

private theorem ec60404_4710_1_5367 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_5369 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5367 m).1

private theorem ec60404_4710_1_5377 :
    ∀ (m : Nat), @Eq Real (ec60404_4710_1_5351 m) (ec60404_4710_1_5351 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5351 m)

private theorem ec60404_4710_1_5384 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_4710_1_5350 m)) (ec60404_4710_1_5350 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_4710_1_5350 m)

private theorem ec60404_4710_1_5399 :
    ∀ (m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5350 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_4710_1_5350 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_5350 m)

private theorem ec60404_4710_1_5400 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m)

private theorem ec60404_4710_1_5409 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_5414 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5284 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5213 m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5284 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) (ec60404_4710_1_5213 m)) :=
  fun (m : Nat) ↦ ec60404_4710_1_223 (ec60404_4710_1_5284 m) (ec60404_4710_1_5213 m)

private theorem ec60404_4710_1_5421 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5321 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5321 m)).2.1

private theorem ec60404_4710_1_5432 :
    ∀ (j m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5466 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5284 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5356 j m).1 (ec60404_4710_1_5191 j hj)

private theorem ec60404_4710_1_5490 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5493 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5497 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_219 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5505 :
    ∀ (j D : Nat) (R : Real) (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LE.le Real Real.instLE (ec60404_4710_1_5175 D R) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R)))))))))))))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_5432 j m (ec60404_4710_1_5175 D R)

private theorem ec60404_4710_1_5507 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_219 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)

private theorem ec60404_4710_1_5509 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j m : Nat) ↦ (ec60404_4710_1_5356 j m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5510 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5175 D R) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).1

private theorem ec60404_4710_1_5516 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_466 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_602 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5518 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_613 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5531 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_668 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5540 :
    ∀ (j m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5492 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5492 j m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5492 j m) (Nat.add k l) Bool.true :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5492 j m)

private theorem ec60404_4710_1_5541 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_466 (ec60404_4710_1_5498 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_611 (ec60404_4710_1_5498 m)

private theorem ec60404_4710_1_5542 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5543 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5545 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5534 m)

private theorem ec60404_4710_1_5547 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_421 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5549 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_498 (ec60404_4710_1_5517 m)

private theorem ec60404_4710_1_5550 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5551 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_472 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5554 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_343 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_468 (ec60404_4710_1_5517 m)

private theorem ec60404_4710_1_5555 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) ec60404_4710_1_343 (ec60404_4710_1_5517 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_415 (ec60404_4710_1_5517 m)

private theorem ec60404_4710_1_5557 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) d t :=
  fun (m : Nat) ↦ ec60404_4710_1_490 (ec60404_4710_1_5517 m)

private theorem ec60404_4710_1_5562 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_259 (ec60404_4710_1_5520 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_408 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5563 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5512 j m)

private theorem ec60404_4710_1_5568 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_259 d) :=
  fun (m : Nat) ↦ ec60404_4710_1_492 (ec60404_4710_1_5520 m)

private theorem ec60404_4710_1_5570 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5558 j m)

private theorem ec60404_4710_1_5581 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5544 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5585 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5558 j m)

private theorem ec60404_4710_1_5592 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5544 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5544 m)

private theorem ec60404_4710_1_5595 :
    ∀ (m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5534 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5534 m) y l → @LE.le Real Real.instLE ec60404_4710_1_232 y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5534 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5534 m) ec60404_4710_1_232

private theorem ec60404_4710_1_5603 :
    ∀ (j m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5558 j m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5558 j m) (Nat.add k l) Bool.false :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5558 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_4710_1_5608 :
    ∀ (j m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m)

private theorem ec60404_4710_1_5636 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ (ec60404_4710_1_5505 j D R m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5638 :
    ∀ (j D : Nat) (R : Real) (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5328 m)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5328 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_5478 j D R m))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 5) (ec60404_4710_1_5478 j D R m)) :=
  fun (j D : Nat) (R : Real) (m : Nat) ↦ ec60404_4710_1_228 (ec60404_4710_1_5328 m) (ec60404_4710_1_5478 j D R m)

private theorem ec60404_4710_1_5643 :
    ∀ (j m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LT.lt Real Real.instLT (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5358 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5358 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5426 j m) → @LE.le Real Real.instLE (ec60404_4710_1_5426 j m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m)))))))))))))) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5432 j m (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_5646 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_995 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_5244 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5658 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_556 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5670 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) d t :=
  fun (j m : Nat) ↦ ec60404_4710_1_561 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5671 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_474 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_598 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5681 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_474 d) :=
  fun (j m : Nat) ↦ ec60404_4710_1_584 (ec60404_4710_1_5656 j m)

private theorem ec60404_4710_1_5690 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5674 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5674 j m)

private theorem ec60404_4710_1_5693 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5363 j m) (ec60404_4710_1_5358 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5696 :
    ∀ (j m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5363 j m)) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5358 j m) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5307 j m)

private theorem ec60404_4710_1_5703 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5180 m).2 (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_5731 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_5023 j D R z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z) m (ec60404_4710_1_5251 j D R z m genericMarker).2)

private theorem ec60404_4710_1_5757 :
    ∀ (m : Nat), @LE.le Real Real.instLE ec60404_4710_1_382 (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_863 (ec60404_4710_1_5213 m) ec60404_4710_1_1477 (ec60404_4710_1_5703 m)

private theorem ec60404_4710_1_5801 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_84 ec60404_4710_1_640 :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)

private theorem ec60404_4710_1_5804 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker)

private theorem ec60404_4710_1_5814 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_459 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5815 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_459 d) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5816 :
    ∀ (j m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) d t :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5817 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)

private theorem ec60404_4710_1_5819 :
    ∀ (j m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5811 j m) (Nat.add k l) (Bool.or s t) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5811 j m)

private theorem ec60404_4710_1_5844 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_350 (ec60404_4710_1_5474 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m)

private theorem ec60404_4710_1_5853 :
    ∀ (j m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) :=
  fun (j m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) (ec60404_4710_1_5696 j m)

private theorem ec60404_4710_1_5855 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_148 (ec60404_4710_1_5488 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5542 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)

private theorem ec60404_4710_1_5867 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_148 (ec60404_4710_1_5503 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)

private theorem ec60404_4710_1_5869 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) ec60404_4710_1_219 (ec60404_4710_1_5496 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5557 m ec60404_4710_1_219 ec60404_4710_1_382 (ec60404_4710_1_5496 m) (ec60404_4710_1_5555 m)

private theorem ec60404_4710_1_5874 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4990 j D R z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5293 j D R z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker)

private theorem ec60404_4710_1_5884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5261 j D R z (ec60404_4710_1_111 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 3) (ec60404_4710_1_111 m) (ec60404_4710_1_5731 j D R z m genericMarker))

private theorem ec60404_4710_1_5892 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5288 m)) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5903 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_219 (nat_lit 1)) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5497 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_5801 j m)

private theorem ec60404_4710_1_5964 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_343 (ec60404_4710_1_5438 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)

private theorem ec60404_4710_1_5977 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_177 (ec60404_4710_1_5359 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)

private theorem ec60404_4710_1_5994 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5512 j m) ec60404_4710_1_79 ec60404_4710_1_740 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5542 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)

private theorem ec60404_4710_1_6000 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5490 m (ec60404_4710_1_5341 m (ec60404_4710_1_5884 j D R z m genericMarker) (ec60404_4710_1_5244 m))

private theorem ec60404_4710_1_6001 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m)) (ec60404_4710_1_5213 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_343 ec60404_4710_1_84) :=
  fun (m : Nat) ↦ ec60404_4710_1_5549 m ec60404_4710_1_84 (ec60404_4710_1_5213 m) (ec60404_4710_1_5378 m) (ec60404_4710_1_5869 m)

private theorem ec60404_4710_1_6003 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_259 (ec60404_4710_1_5520 m) ec60404_4710_1_79 (ec60404_4710_1_5373 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5547 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)

private theorem ec60404_4710_1_6005 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_343 (ec60404_4710_1_5517 m) ec60404_4710_1_84 (ec60404_4710_1_5378 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_5557 m ec60404_4710_1_84 (ec60404_4710_1_5213 m) (ec60404_4710_1_5378 m) (ec60404_4710_1_5869 m)

private theorem ec60404_4710_1_6008 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_4990 j D R z) (ec60404_4710_1_5382 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5264 j D R z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_5293 j D R z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))

private theorem ec60404_4710_1_6020 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5352 m (ec60404_4710_1_5336 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5231 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 2) (ec60404_4710_1_5231 m) (ec60404_4710_1_5804 j D R z m genericMarker))))

private theorem ec60404_4710_1_6022 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5369 m (ec60404_4710_1_5884 j D R z m genericMarker) (ec60404_4710_1_5646 m)

private theorem ec60404_4710_1_6055 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m) ec60404_4710_1_89 ec60404_4710_1_609 :=
  fun (m : Nat) ↦ ec60404_4710_1_5531 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)

private theorem ec60404_4710_1_6073 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5421 m (ec60404_4710_1_5400 m (ec60404_4710_1_5261 j D R z (ec60404_4710_1_5321 m) (ec60404_4710_1_5259 j D R z) (ec60404_4710_1_5264 j D R z (nat_lit 1) (ec60404_4710_1_5321 m) (ec60404_4710_1_5874 j D R z m genericMarker))))

private theorem ec60404_4710_1_6076 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_219 (ec60404_4710_1_5362 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m)

private theorem ec60404_4710_1_6130 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec60404_4710_1_466 (ec60404_4710_1_5498 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_466 (nat_lit 1)) :=
  fun (m : Nat) ↦ ec60404_4710_1_5518 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_6055 m)

private theorem ec60404_4710_1_6131 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_318 (ec60404_4710_1_5701 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m)

private theorem ec60404_4710_1_6183 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec60404_4710_1_474 (ec60404_4710_1_5656 j m) ec60404_4710_1_84 ec60404_4710_1_640 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5670 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)

private theorem ec60404_4710_1_6293 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_216 (ec60404_4710_1_5473 j m) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)

private theorem ec60404_4710_1_6345 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52717846605786576730385022546224807355064152269064988262400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52717846605786576730385022546224807355064152269064988262400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1660 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)

private theorem ec60404_4710_1_6347 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52717846605786576730385022546224807355064152269064988262400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52717846605786576730385022546224807355064152269064988262400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)

private theorem ec60404_4710_1_6351 :
    ∀ (j D : Nat) (R : Real) (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52717846605786576730385022546224807355064152269064988262400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52717846605786576730385022546224807355064152269064988262400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52717846605786576730385022546224807355064152269064988262400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)

private theorem ec60404_4710_1_6353 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)

private theorem ec60404_4710_1_6356 :
    ∀ (j D : Nat) (R : Real) (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6359 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6360 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6361 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6362 :
    ∀ (j D : Nat) (R : Real) (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6366 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6367 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6368 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6377 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6349 j D R z m)

private theorem ec60404_4710_1_6379 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_232 ec60404_4710_1_1723 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1723) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6360 j D R z m ec60404_4710_1_232 ec60404_4710_1_1723

private theorem ec60404_4710_1_6381 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_1001 ec60404_4710_1_1886 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_1001) (Nat.mul n ec60404_4710_1_1886) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6360 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1886

private theorem ec60404_4710_1_6417 :
    ∀ (j m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) ec60404_4710_1_106 ec60404_4710_1_564 :=
  fun (j m : Nat) ↦ ec60404_4710_1_5816 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)

private theorem ec60404_4710_1_6474 :
    ∀ (j m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_459 (nat_lit 1)) :=
  fun (j m : Nat) ↦ ec60404_4710_1_5814 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec60404_4710_1_6417 j m)

private theorem ec60404_4710_1_6653 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6654 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6655 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 d) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6657 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1569273039322387588093571004596561740600893594530111238974600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) d t :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)

private theorem ec60404_4710_1_6659 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6660 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6661 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6663 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ n) k) s :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6666 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add k l) (Bool.or s t) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6667 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6656 j D R z m tiny)

private theorem ec60404_4710_1_6672 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5426 j m) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) y) (Nat.add k l) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6660 j D R z m tiny (ec60404_4710_1_5426 j m)

private theorem ec60404_4710_1_6673 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5478 j D R m)) ec60404_4710_1_3474 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec60404_4710_1_5478 j D R m))) (Nat.mul n ec60404_4710_1_3474) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_5478 j D R m) ec60404_4710_1_3474

private theorem ec60404_4710_1_6675 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1575 (ec60404_4710_1_6313 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1575 (ec60404_4710_1_5257 m) (ec60404_4710_1_6313 j D R z m) (ec60404_4710_1_6353 j D R z m)

private theorem ec60404_4710_1_6686 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_422 (ec60404_4710_1_5520 m) ec60404_4710_1_2165 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5284 m) (nat_lit 0) ec60404_4710_1_500 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5544 m)) (ec60404_4710_1_5568 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5581 m ec60404_4710_1_734 ec60404_4710_1_1819 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) (nat_lit 0) ec60404_4710_1_551 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5218 m)) (ec60404_4710_1_5581 m ec60404_4710_1_855 ec60404_4710_1_1363 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5544 m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_382 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5592 m) (ec60404_4710_1_5550 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m)) ec60404_4710_1_1954) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5544 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1147 ec60404_4710_1_424 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5544 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_619 ec60404_4710_1_718 (ec60404_4710_1_5568 m ec60404_4710_1_79 (ec60404_4710_1_5213 m) (ec60404_4710_1_5373 m) (ec60404_4710_1_5867 m)) (ec60404_4710_1_5568 m ec60404_4710_1_148 ec60404_4710_1_382 (ec60404_4710_1_5503 m) (ec60404_4710_1_5562 m))) (ec60404_4710_1_5550 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_6003 m)) (ec60404_4710_1_5236 m))))

private theorem ec60404_4710_1_6687 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m)) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5466 j hj m (ec60404_4710_1_6686 m)

private theorem ec60404_4710_1_6691 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_880 j)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5284 m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5509 j m (ec60404_4710_1_6687 j hj m)

private theorem ec60404_4710_1_6694 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5358 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ ec60404_4710_1_5608 j m (ec60404_4710_1_6687 j hj m) (ec60404_4710_1_5693 j m)

private theorem ec60404_4710_1_6695 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R)) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5510 j D R m (ec60404_4710_1_6694 j hj m) (ec60404_4710_1_4835 D hd R hr)

private theorem ec60404_4710_1_6699 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5175 D R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5175 D R))) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (m : Nat) ↦ ec60404_4710_1_5636 j D R m (ec60404_4710_1_6695 j D hj hd R hr m)

private theorem ec60404_4710_1_6717 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1543 (ec60404_4710_1_6286 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1543 (ec60404_4710_1_5395 m) (ec60404_4710_1_6286 j D R z m) (ec60404_4710_1_6675 j D R z m)

private theorem ec60404_4710_1_6735 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1494 (ec60404_4710_1_6241 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1494 (ec60404_4710_1_5382 m) (ec60404_4710_1_6241 j D R z m) (ec60404_4710_1_6717 j D R z m)

private theorem ec60404_4710_1_6760 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2477 (ec60404_4710_1_6647 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2477 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6647 j D R z m tiny) (ec60404_4710_1_6653 j D R z m tiny)

private theorem ec60404_4710_1_6761 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1440 (ec60404_4710_1_6228 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1440 (ec60404_4710_1_5321 m) (ec60404_4710_1_6228 j D R z m) (ec60404_4710_1_6735 j D R z m)

private theorem ec60404_4710_1_6783 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1400 (ec60404_4710_1_6207 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1400 (ec60404_4710_1_5347 m) (ec60404_4710_1_6207 j D R z m) (ec60404_4710_1_6761 j D R z m)

private theorem ec60404_4710_1_6802 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1315 (ec60404_4710_1_6178 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1315 (ec60404_4710_1_940 j) (ec60404_4710_1_6178 j D R z m) (ec60404_4710_1_6783 j D R z m)

private theorem ec60404_4710_1_6819 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1277 (ec60404_4710_1_6148 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1277 (ec60404_4710_1_5231 m) (ec60404_4710_1_6148 j D R z m) (ec60404_4710_1_6802 j D R z m)

private theorem ec60404_4710_1_6823 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2437 (ec60404_4710_1_6624 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2437 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6624 j D R z m tiny) (ec60404_4710_1_6760 j D R z m tiny)

private theorem ec60404_4710_1_6839 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1238 (ec60404_4710_1_6114 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1238 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6114 j D R z m) (ec60404_4710_1_6819 j D R z m)

private theorem ec60404_4710_1_6853 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1161 (ec60404_4710_1_6070 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1161 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6070 j D R z m) (ec60404_4710_1_6839 j D R z m)

private theorem ec60404_4710_1_6867 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1134 (ec60404_4710_1_6058 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1134 (ec60404_4710_1_4980 z) (ec60404_4710_1_6058 j D R z m) (ec60404_4710_1_6853 j D R z m)

private theorem ec60404_4710_1_6880 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2393 (ec60404_4710_1_6598 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2393 (ec60404_4710_1_5502 m) (ec60404_4710_1_6598 j D R z m tiny) (ec60404_4710_1_6823 j D R z m tiny)

private theorem ec60404_4710_1_6883 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1077 (ec60404_4710_1_6042 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1077 (ec60404_4710_1_4948 z) (ec60404_4710_1_6042 j D R z m) (ec60404_4710_1_6867 j D R z m)

private theorem ec60404_4710_1_6884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (ec60404_4710_1_4948 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660 ec60404_4710_1_1077) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6347 j D R z m ec60404_4710_1_1077 (ec60404_4710_1_4948 z) (ec60404_4710_1_6042 j D R z m) (ec60404_4710_1_6867 j D R z m)

private theorem ec60404_4710_1_6898 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_1026 (ec60404_4710_1_6026 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_1026 (ec60404_4710_1_4928 z) (ec60404_4710_1_6026 j D R z m) (ec60404_4710_1_6883 j D R z m)

private theorem ec60404_4710_1_6912 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (ec60404_4710_1_5237 j D R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660 ec60404_4710_1_955) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6347 j D R z m ec60404_4710_1_955 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5991 j D R z m) (ec60404_4710_1_6898 j D R z m)

private theorem ec60404_4710_1_6913 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_955 (ec60404_4710_1_5991 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_955 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5991 j D R z m) (ec60404_4710_1_6898 j D R z m)

private theorem ec60404_4710_1_6923 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_892 (ec60404_4710_1_5943 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_892 (ec60404_4710_1_5361 m) (ec60404_4710_1_5943 j D R z m) (ec60404_4710_1_6913 j D R z m)

private theorem ec60404_4710_1_6928 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2374 (ec60404_4710_1_6596 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2374 (ec60404_4710_1_5395 m) (ec60404_4710_1_6596 j D R z m tiny) (ec60404_4710_1_6880 j D R z m tiny)

private theorem ec60404_4710_1_6934 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_836 (ec60404_4710_1_5925 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_836 (ec60404_4710_1_4958 z) (ec60404_4710_1_5925 j D R z m) (ec60404_4710_1_6923 j D R z m)

private theorem ec60404_4710_1_6945 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_782 (ec60404_4710_1_5877 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_782 (ec60404_4710_1_5232 m) (ec60404_4710_1_5877 j D R z m) (ec60404_4710_1_6934 j D R z m)

private theorem ec60404_4710_1_6961 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_626 (ec60404_4710_1_5841 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_626 (ec60404_4710_1_4896 z) (ec60404_4710_1_5841 j D R m) (ec60404_4710_1_6945 j D R z m)

private theorem ec60404_4710_1_6973 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_514 (ec60404_4710_1_5752 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_514 (ec60404_4710_1_5426 j m) (ec60404_4710_1_5752 j D R m) (ec60404_4710_1_6961 j D R z m)

private theorem ec60404_4710_1_6976 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2338 (ec60404_4710_1_6593 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_6978 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5478 j D R m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_2338) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2338 (ec60404_4710_1_5478 j D R m) (ec60404_4710_1_6593 j D R z m tiny) (ec60404_4710_1_6928 j D R z m tiny)

private theorem ec60404_4710_1_6982 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) ec60404_4710_1_1001 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660 ec60404_4710_1_264) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6347 j D R z m ec60404_4710_1_264 ec60404_4710_1_1001 (ec60404_4710_1_5704 j D R m) (ec60404_4710_1_6973 j D R z m)

private theorem ec60404_4710_1_6983 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_264 (ec60404_4710_1_5704 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_264 ec60404_4710_1_1001 (ec60404_4710_1_5704 j D R m) (ec60404_4710_1_6973 j D R z m)

private theorem ec60404_4710_1_6986 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_201 (ec60404_4710_1_5623 j D R m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_201 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5623 j D R m) (ec60404_4710_1_6983 j D R z m)

private theorem ec60404_4710_1_6990 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) ec60404_4710_1_29 ec60404_4710_1_585 :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6351 j D R z m ec60404_4710_1_29 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_585 (ec60404_4710_1_6986 j D R z m)

private theorem ec60404_4710_1_6991 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5426 j m) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (ec60404_4710_1_5426 j m) (ec60404_4710_1_422 (ec60404_4710_1_5512 j m) (ec60404_4710_1_712 ec60404_4710_1_1860) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5416 j m) (nat_lit 0) ec60404_4710_1_619 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5558 j m)) (ec60404_4710_1_5563 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5585 j m ec60404_4710_1_566 ec60404_4710_1_1860 Bool.false Bool.true (ec60404_4710_1_5603 j m ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_424 (ec60404_4710_1_5570 j m) (ec60404_4710_1_5551 j m (nat_lit 1) ec60404_4710_1_364 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_5994 j m)) ec60404_4710_1_697) (ec60404_4710_1_5585 j m ec60404_4710_1_855 ec60404_4710_1_1415 Bool.false Bool.true (ec60404_4710_1_5603 j m ec60404_4710_1_1001 (nat_lit 0) ec60404_4710_1_772 (ec60404_4710_1_5570 j m) (ec60404_4710_1_5551 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)) ec60404_4710_1_4725) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5558 j m) ec60404_4710_1_1295 (ec60404_4710_1_5416 j m) ec60404_4710_1_1145 ec60404_4710_1_551 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5558 j m) ec60404_4710_1_364 ec60404_4710_1_1086 ec60404_4710_1_500 ec60404_4710_1_851 (ec60404_4710_1_5563 j m (nat_lit 1) ec60404_4710_1_364 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_4710_1_5994 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5558 j m) ec60404_4710_1_1001 ec60404_4710_1_718 (nat_lit 1) (ec60404_4710_1_5563 j m ec60404_4710_1_148 ec60404_4710_1_1001 (ec60404_4710_1_5488 j m) (ec60404_4710_1_5543 j m)))) (ec60404_4710_1_5551 j m ec60404_4710_1_79 (ec60404_4710_1_5416 j m) ec60404_4710_1_740 (ec60404_4710_1_5855 j m)) (ec60404_4710_1_715 (ec60404_4710_1_5363 j m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec60404_4710_1_219 (ec60404_4710_1_5419 j m) (Nat.add ec60404_4710_1_985 ec60404_4710_1_443) ec60404_4710_1_403 (ec60404_4710_1_5363 j m) (Nat.mul (nat_lit 2) ec60404_4710_1_339) (ec60404_4710_1_253 ec60404_4710_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5492 j m) ec60404_4710_1_232 ec60404_4710_1_339 (nat_lit 2) (ec60404_4710_1_5903 j m)) (ec60404_4710_1_5507 j m ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5492 j m) ec60404_4710_1_985 ec60404_4710_1_443 Bool.true Bool.true (ec60404_4710_1_5540 j m ec60404_4710_1_387 (ec60404_4710_1_5363 j m) ec60404_4710_1_419 ec60404_4710_1_509 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5492 j m) ec60404_4710_1_232 ec60404_4710_1_262 (nat_lit 3) (ec60404_4710_1_5507 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_5801 j m))) (ec60404_4710_1_5497 j m ec60404_4710_1_84 (ec60404_4710_1_5363 j m) ec60404_4710_1_640 (ec60404_4710_1_5493 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 24) ec60404_4710_1_459 (ec60404_4710_1_5792 j m) (Nat.add ec60404_4710_1_1192 ec60404_4710_1_2432) ec60404_4710_1_387 (ec60404_4710_1_5363 j m) (Nat.mul (nat_lit 3) ec60404_4710_1_607) (ec60404_4710_1_523 ec60404_4710_1_106) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5811 j m) ec60404_4710_1_232 ec60404_4710_1_607 (nat_lit 3) (ec60404_4710_1_5815 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec60404_4710_1_6417 j m))) (ec60404_4710_1_5814 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5819 j m ec60404_4710_1_1192 ec60404_4710_1_2432 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5811 j m) ec60404_4710_1_232 (ec60404_4710_1_5405 j m) ec60404_4710_1_639 ec60404_4710_1_860 (ec60404_4710_1_6474 j m) (ec60404_4710_1_5815 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)) (ec60404_4710_1_663 (ec60404_4710_1_5656 j m) (ec60404_4710_1_878 ec60404_4710_1_2366) ec60404_4710_1_232 (ec60404_4710_1_5405 j m) ec60404_4710_1_678 ec60404_4710_1_935 (ec60404_4710_1_5671 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6183 j m)) (ec60404_4710_1_5681 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5690 j m ec60404_4710_1_814 ec60404_4710_1_2366 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5674 j m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5258 j m) (nat_lit 0) ec60404_4710_1_762 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5674 j m)) (ec60404_4710_1_5671 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5238 j m) (ec60404_4710_1_5258 j m) ((ec60404_4710_1_235 j (ec60404_4710_1_995 m)).1 (ec60404_4710_1_5173 j hj) (ec60404_4710_1_5244 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5258 j m) (ec60404_4710_1_5238 j m) (ec60404_4710_1_156 j (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5258 j m) (ec60404_4710_1_5238 j m) (ec60404_4710_1_5316 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5238 j m)) (ec60404_4710_1_238 m))))) (ec60404_4710_1_5690 j m ec60404_4710_1_1184 ec60404_4710_1_1719 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5674 j m) ec60404_4710_1_232 (ec60404_4710_1_960 j) ec60404_4710_1_690 ec60404_4710_1_848 (ec60404_4710_1_5681 j m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6183 j m)) (ec60404_4710_1_5671 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_232 (ec60404_4710_1_133 j) (ec60404_4710_1_960 j) (ec60404_4710_1_5190 j hj) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_960 j) (ec60404_4710_1_133 j) (ec60404_4710_1_156 j ec60404_4710_1_382 ec60404_4710_1_232 (ec60404_4710_1_960 j) (ec60404_4710_1_133 j) (ec60404_4710_1_997 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_884 j) (ec60404_4710_1_133 j) (ec60404_4710_1_884 j) (ec60404_4710_1_169 j ec60404_4710_1_232 (ec60404_4710_1_884 j) ec60404_4710_1_232 (ec60404_4710_1_884 j) (ec60404_4710_1_165 j) ec60404_4710_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_4710_1_884 j))) (ec60404_4710_1_165 j)) ec60404_4710_1_1105)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5674 j m) (ec60404_4710_1_5392 j m) (ec60404_4710_1_5405 j m) ec60404_4710_1_1215 ec60404_4710_1_914 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5674 j m) (ec60404_4710_1_5258 j m) (ec60404_4710_1_960 j) ec60404_4710_1_787 ec60404_4710_1_856 (ec60404_4710_1_5681 j m ec60404_4710_1_84 (ec60404_4710_1_5258 j m) ec60404_4710_1_640 (ec60404_4710_1_6076 j m)) (ec60404_4710_1_5681 j m ec60404_4710_1_219 (ec60404_4710_1_960 j) (ec60404_4710_1_5362 j m) (ec60404_4710_1_5964 j m))) (ec60404_4710_1_5671 j m ec60404_4710_1_343 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5438 j m) (ec60404_4710_1_5658 j m)) (ec60404_4710_1_156 j (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5392 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_649 j (ec60404_4710_1_5284 m)) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5424 j m) (ec60404_4710_1_169 j (ec60404_4710_1_5284 m) (ec60404_4710_1_884 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_5424 j m) (ec60404_4710_1_165 j) (ec60404_4710_1_5324 m) (ec60404_4710_1_675 j (ec60404_4710_1_5350 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5384 m))) (ec60404_4710_1_5297 m (ec60404_4710_1_133 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_884 j) (ec60404_4710_1_5424 j m) (ec60404_4710_1_5324 m) (ec60404_4710_1_165 j) (ec60404_4710_1_207 j (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5399 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec60404_4710_1_133 j) (ec60404_4710_1_5213 m) ec60404_4710_1_382 (ec60404_4710_1_5258 j m) (ec60404_4710_1_960 j) (ec60404_4710_1_5316 j m) (ec60404_4710_1_997 j)) (ec60404_4710_1_5236 m))))))) (ec60404_4710_1_5819 j m ec60404_4710_1_1264 ec60404_4710_1_1728 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5811 j m) ec60404_4710_1_403 (ec60404_4710_1_5351 m) ec60404_4710_1_766 ec60404_4710_1_893 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5811 j m) ec60404_4710_1_232 ec60404_4710_1_639 (nat_lit 2) (ec60404_4710_1_6474 j m)) (ec60404_4710_1_5815 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec60404_4710_1_403 (ec60404_4710_1_5284 m) (ec60404_4710_1_5351 m) (ec60404_4710_1_594 (ec60404_4710_1_5498 m) ec60404_4710_1_2844 ec60404_4710_1_403 (ec60404_4710_1_5284 m) ec60404_4710_1_720 ec60404_4710_1_779 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5534 m) ec60404_4710_1_232 ec60404_4710_1_549 (nat_lit 2) (ec60404_4710_1_5516 m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec60404_4710_1_6055 m))) (ec60404_4710_1_5518 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec60404_4710_1_5545 m ec60404_4710_1_1164 ec60404_4710_1_2383 Bool.false Bool.false (ec60404_4710_1_5595 m (ec60404_4710_1_5213 m) ec60404_4710_1_661 ec60404_4710_1_817 (ec60404_4710_1_6130 m) (ec60404_4710_1_5516 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)) (ec60404_4710_1_5703 m)) (ec60404_4710_1_5545 m ec60404_4710_1_1245 ec60404_4710_1_1711 Bool.false Bool.false (ec60404_4710_1_5595 m ec60404_4710_1_382 ec60404_4710_1_661 ec60404_4710_1_887 (ec60404_4710_1_6130 m) (ec60404_4710_1_5516 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m)) ec60404_4710_1_1480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5534 m) (ec60404_4710_1_5283 m) (ec60404_4710_1_5284 m) ec60404_4710_1_1319 ec60404_4710_1_732 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5534 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_819 ec60404_4710_1_916 (ec60404_4710_1_5518 m ec60404_4710_1_177 (ec60404_4710_1_5213 m) (ec60404_4710_1_5359 m) (ec60404_4710_1_5844 m)) (ec60404_4710_1_5518 m ec60404_4710_1_350 ec60404_4710_1_382 (ec60404_4710_1_5474 m) (ec60404_4710_1_5541 m))) (ec60404_4710_1_5516 m ec60404_4710_1_89 (ec60404_4710_1_5284 m) ec60404_4710_1_609 (ec60404_4710_1_5977 m)) (ec60404_4710_1_5236 m))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5351 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5315 m ec60404_4710_1_382 ec60404_4710_1_232 (ec60404_4710_1_5351 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5377 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5350 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5297 m ec60404_4710_1_232 (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5324 m) ec60404_4710_1_332 (ec60404_4710_1_5399 m)) (ec60404_4710_1_5324 m)) ec60404_4710_1_1105)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_5811 j m) (ec60404_4710_1_5610 j m) (ec60404_4710_1_5363 j m) ec60404_4710_1_1327 ec60404_4710_1_786 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_5811 j m) (ec60404_4710_1_5405 j m) (ec60404_4710_1_5351 m) ec60404_4710_1_841 ec60404_4710_1_919 (ec60404_4710_1_5814 j m ec60404_4710_1_216 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5473 j m) (ec60404_4710_1_6131 j m)) (ec60404_4710_1_5814 j m ec60404_4710_1_318 (ec60404_4710_1_5351 m) (ec60404_4710_1_5701 j m) (ec60404_4710_1_5817 j m))) (ec60404_4710_1_5815 j m ec60404_4710_1_106 (ec60404_4710_1_5363 j m) ec60404_4710_1_564 (ec60404_4710_1_6293 j m)) (ec60404_4710_1_5315 m (ec60404_4710_1_880 j) (ec60404_4710_1_723 j) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5610 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_4710_1_5339 m (ec60404_4710_1_880 j)) (ec60404_4710_1_5363 j m) (ec60404_4710_1_5431 j m) (ec60404_4710_1_5297 m (ec60404_4710_1_880 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_1213 j) (ec60404_4710_1_5431 j m) (ec60404_4710_1_5324 m) (ec60404_4710_1_934 j) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_4710_1_880 j) (ec60404_4710_1_5350 m) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5399 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_4710_1_880 j) (ec60404_4710_1_5284 m) (ec60404_4710_1_1213 j) (ec60404_4710_1_5350 m) (ec60404_4710_1_5431 j m) (ec60404_4710_1_934 j) (ec60404_4710_1_5324 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_4710_1_880 j) ec60404_4710_1_232 (ec60404_4710_1_5350 m) (ec60404_4710_1_5350 m) (ec60404_4710_1_5384 m)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec60404_4710_1_5284 m) (ec60404_4710_1_133 j) ec60404_4710_1_382 (ec60404_4710_1_5405 j m) (ec60404_4710_1_5351 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5405 j m)) (ec60404_4710_1_5377 m)) (ec60404_4710_1_353 j))))))) (ec60404_4710_1_5540 j m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_339 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5492 j m)) (ec60404_4710_1_5903 j m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (ec60404_4710_1_5853 j m)

private theorem ec60404_4710_1_6994 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1660 (nat_lit 1)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6347 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52717846605786576730385022546224807355064152269064988262400)) (ec60404_4710_1_6990 j D R z m)

private theorem ec60404_4710_1_6998 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1723) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6379 j D R z m (nat_lit 1048576) (ec60404_4710_1_6994 j D R z m)

private theorem ec60404_4710_1_7001 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2291 (ec60404_4710_1_6566 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2291 (ec60404_4710_1_5616 j m) (ec60404_4710_1_6566 j D R z m tiny) (ec60404_4710_1_6976 j D R z m tiny)

private theorem ec60404_4710_1_7005 :
    ∀ (j : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5358 j m) (ec60404_4710_1_5426 j m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5358 j m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5426 j m))) :=
  fun (j : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (m : Nat) ↦ (ec60404_4710_1_5643 j m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_4710_1_5643 j m).1 (ec60404_4710_1_6694 j hj m) (ec60404_4710_1_6991 j hj m))

private theorem ec60404_4710_1_7015 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2259 (ec60404_4710_1_6543 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2259 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6543 j D R z m tiny) (ec60404_4710_1_7001 j D R z m tiny)

private theorem ec60404_4710_1_7028 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2193 (ec60404_4710_1_6538 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2193 (ec60404_4710_1_5328 m) (ec60404_4710_1_6538 j D R z m tiny) (ec60404_4710_1_7015 j D R z m tiny)

private theorem ec60404_4710_1_7048 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2168 (ec60404_4710_1_6529 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2168 (ec60404_4710_1_5479 j D R m) (ec60404_4710_1_6529 j D R z m tiny) (ec60404_4710_1_7028 j D R z m tiny)

private theorem ec60404_4710_1_7056 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2131 (ec60404_4710_1_6521 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2131 (ec60404_4710_1_5604 j m) (ec60404_4710_1_6521 j D R z m tiny) (ec60404_4710_1_7048 j D R z m tiny)

private theorem ec60404_4710_1_7078 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2093 (ec60404_4710_1_6516 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2093 (ec60404_4710_1_5361 m) (ec60404_4710_1_6516 j D R z m tiny) (ec60404_4710_1_7056 j D R z m tiny)

private theorem ec60404_4710_1_7087 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2548 ec60404_4710_1_3155) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6377 j D R z m (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2548 ec60404_4710_1_3155 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_2517 (nat_lit 65536) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1440 (ec60404_4710_1_5321 m) (ec60404_4710_1_6228 j D R z m) (ec60404_4710_1_6735 j D R z m))) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_2385 ec60404_4710_1_1751 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1277 (ec60404_4710_1_5231 m) (ec60404_4710_1_6148 j D R z m) (ec60404_4710_1_6802 j D R z m)) (ec60404_4710_1_6998 j D R z m))

private theorem ec60404_4710_1_7097 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2548 ec60404_4710_1_3155) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7087 j D R z m (ec60404_4710_1_6020 j D R z m genericMarker)

private theorem ec60404_4710_1_7117 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec60404_4710_1_3869) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3869 Bool.true (nat_lit 858993459199) (ec60404_4710_1_7097 j D R z m genericMarker)

private theorem ec60404_4710_1_7122 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R)) (Nat.add ec60404_4710_1_1950 ec60404_4710_1_1805) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6361 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5204 D R) ec60404_4710_1_1950 ec60404_4710_1_1805 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_514 (ec60404_4710_1_5426 j m) (ec60404_4710_1_5752 j D R m) (ec60404_4710_1_6961 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_201 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5623 j D R m) (ec60404_4710_1_6983 j D R z m))

private theorem ec60404_4710_1_7133 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_3912 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3877 ec60404_4710_1_3912) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3877 ec60404_4710_1_3912 Bool.true Bool.true (ec60404_4710_1_7117 j D R z m genericMarker)

private theorem ec60404_4710_1_7152 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4896 z) ec60404_4710_1_379) (Nat.add ec60404_4710_1_2005 ec60404_4710_1_1751) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6361 j D R z m (ec60404_4710_1_4896 z) ec60404_4710_1_379 ec60404_4710_1_2005 ec60404_4710_1_1751 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_626 (ec60404_4710_1_4896 z) (ec60404_4710_1_5841 j D R m) (ec60404_4710_1_6945 j D R z m)) (ec60404_4710_1_6998 j D R z m)

private theorem ec60404_4710_1_7161 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_2030 (ec60404_4710_1_6513 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_2030 (ec60404_4710_1_4958 z) (ec60404_4710_1_6513 j D R z m tiny) (ec60404_4710_1_7078 j D R z m tiny)

private theorem ec60404_4710_1_7181 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6349 j D R z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1057) (Nat.add ec60404_4710_1_1753 ec60404_4710_1_1926) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6361 j D R z m (ec60404_4710_1_5528 j D R m) ec60404_4710_1_1057 ec60404_4710_1_1753 ec60404_4710_1_1926 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_29 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_585 (ec60404_4710_1_6986 j D R z m)) (ec60404_4710_1_6381 j D R z m (nat_lit 5) (ec60404_4710_1_6982 j D R z m))

private theorem ec60404_4710_1_7202 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5395 m)) (ec60404_4710_1_1685 ec60404_4710_1_1543) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (Nat.add (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (Nat.mul (Nat.succ n) (Nat.add (ec60404_4710_1_1685 ec60404_4710_1_1543) (Nat.add ec60404_4710_1_1753 ec60404_4710_1_1926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) Bool.true → @LT.lt Real Real.instLT (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) (Nat.add ec60404_4710_1_1753 ec60404_4710_1_1926) (ec60404_4710_1_1685 ec60404_4710_1_1543) (ec60404_4710_1_7181 j D R z m)

private theorem ec60404_4710_1_7211 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3285 ec60404_4710_1_2119) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6366 j D R z m (ec60404_4710_1_5413 m) (ec60404_4710_1_5361 m) ec60404_4710_1_3285 ec60404_4710_1_2119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6349 j D R z m) (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2392 ec60404_4710_1_2038 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1277 (ec60404_4710_1_5231 m) (ec60404_4710_1_6148 j D R z m) (ec60404_4710_1_6802 j D R z m)) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_782 (ec60404_4710_1_5232 m) (ec60404_4710_1_5877 j D R z m) (ec60404_4710_1_6934 j D R z m))) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_892 (ec60404_4710_1_5361 m) (ec60404_4710_1_5943 j D R z m) (ec60404_4710_1_6913 j D R z m))

private theorem ec60404_4710_1_7217 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT ec60404_4710_1_1082 ec60404_4710_1_395 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_1942 ec60404_4710_1_1742) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6377 j D R z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1942 ec60404_4710_1_1742 (ec60404_4710_1_6367 j D R z m ec60404_4710_1_1001 ec60404_4710_1_1898 (nat_lit 100) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_264 ec60404_4710_1_1001 (ec60404_4710_1_5704 j D R m) (ec60404_4710_1_6973 j D R z m))) (ec60404_4710_1_6379 j D R z m (nat_lit 70) (ec60404_4710_1_6994 j D R z m))

private theorem ec60404_4710_1_7219 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_1942 ec60404_4710_1_1742) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7217 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec60404_4710_1_7221 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3285 ec60404_4710_1_2119) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7211 j D R z m (ec60404_4710_1_6000 j D R z m genericMarker)

private theorem ec60404_4710_1_7231 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 51539607551)) ec60404_4710_1_2840) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_2840 Bool.true (nat_lit 51539607551) (ec60404_4710_1_7219 j D R z m)

private theorem ec60404_4710_1_7232 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec60404_4710_1_3819) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3819 Bool.false (nat_lit 858993459199) (ec60404_4710_1_7221 j D R z m genericMarker)

private theorem ec60404_4710_1_7243 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1978 (ec60404_4710_1_6507 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1978 (ec60404_4710_1_5290 m) (ec60404_4710_1_6507 j D R z m tiny) (ec60404_4710_1_7161 j D R z m tiny)

private theorem ec60404_4710_1_7250 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4205 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2882 ec60404_4710_1_4205) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_2882 ec60404_4710_1_4205 Bool.true Bool.true (ec60404_4710_1_7231 j D R z m)

private theorem ec60404_4710_1_7252 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_3962 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3827 ec60404_4710_1_3962) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3827 ec60404_4710_1_3962 Bool.false Bool.false (ec60404_4710_1_7232 j D R z m genericMarker)

private theorem ec60404_4710_1_7270 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3310 ec60404_4710_1_3539) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3310 ec60404_4710_1_3539 Bool.true Bool.true (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3292 Bool.true (nat_lit 1638399) (ec60404_4710_1_6377 j D R z m (ec60404_4710_1_5237 j D R) (ec60404_4710_1_4980 z) ec60404_4710_1_2158 ec60404_4710_1_2274 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_955 (ec60404_4710_1_5237 j D R) (ec60404_4710_1_5991 j D R z m) (ec60404_4710_1_6898 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1134 (ec60404_4710_1_4980 z) (ec60404_4710_1_6058 j D R z m) (ec60404_4710_1_6853 j D R z m)) (ec60404_4710_1_5136 j D R z genericMarker))) (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3499 Bool.true (nat_lit 3689348814741910323199) (ec60404_4710_1_6377 j D R z m (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_5382 m) ec60404_4710_1_2331 ec60404_4710_1_2563 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1161 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6070 j D R z m) (ec60404_4710_1_6839 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1494 (ec60404_4710_1_5382 m) (ec60404_4710_1_6241 j D R z m) (ec60404_4710_1_6717 j D R z m)) (ec60404_4710_1_6008 j D R z m genericMarker_1)))

private theorem ec60404_4710_1_7278 :
    ∀ (j D : Nat) (R : Real) (z m n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (Nat.add (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (Nat.mul (Nat.succ n) (Nat.add (ec60404_4710_1_1685 ec60404_4710_1_1543) (Nat.add ec60404_4710_1_1753 ec60404_4710_1_1926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) Bool.true → @LT.lt Real Real.instLT (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7202 j D R z m (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1543 (ec60404_4710_1_5395 m) (ec60404_4710_1_6286 j D R z m) (ec60404_4710_1_6675 j D R z m))

private theorem ec60404_4710_1_7279 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (Nat.add (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (Nat.mul (Nat.succ (nat_lit 858993459199)) (Nat.add (ec60404_4710_1_1685 ec60404_4710_1_1543) (Nat.add ec60404_4710_1_1753 ec60404_4710_1_1926))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) Bool.true → @LT.lt Real Real.instLT (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7278 j D R z m (nat_lit 858993459199)

private theorem ec60404_4710_1_7281 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52717846605786576730385022546224807355064152269064988262400) ec60404_4710_1_1660 (ec60404_4710_1_6340 j D R z m)) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) Bool.true → @LT.lt Real Real.instLT (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7279 j D R z m (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_7302 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_4896 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1920) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1920 (ec60404_4710_1_4896 z) (ec60404_4710_1_6506 j D R z m tiny) (ec60404_4710_1_7243 j D R z m tiny)

private theorem ec60404_4710_1_7303 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1920 (ec60404_4710_1_6506 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1920 (ec60404_4710_1_4896 z) (ec60404_4710_1_6506 j D R z m tiny) (ec60404_4710_1_7243 j D R z m tiny)

private theorem ec60404_4710_1_7324 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3406 ec60404_4710_1_1850) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3406 ec60404_4710_1_1850 Bool.false Bool.true (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3370 Bool.false (nat_lit 819199) (ec60404_4710_1_6368 j D R z m (ec60404_4710_1_1000 j) (ec60404_4710_1_5237 j D R) ec60404_4710_1_2479 ec60404_4710_1_2141 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_940 j) ec60404_4710_1_2436 (nat_lit 1048576) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1315 (ec60404_4710_1_940 j) (ec60404_4710_1_6178 j D R z m) (ec60404_4710_1_6783 j D R z m))) (ec60404_4710_1_6912 j D R z m) (ec60404_4710_1_5226 j D R))) (ec60404_4710_1_6362 j D R z m ec60404_4710_1_1752 Bool.true (nat_lit 13179461651446644170450419613260461682322680581671181352959) (ec60404_4710_1_6377 j D R z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1723 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6349 j D R z m)) (ec60404_4710_1_6994 j D R z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec60404_4710_1_7328 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4991 z) (ec60404_4710_1_4981 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2329 ec60404_4710_1_3023) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6377 j D R z m (ec60404_4710_1_4991 z) (ec60404_4710_1_4981 z) ec60404_4710_1_2329 ec60404_4710_1_3023 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_4980 z) ec60404_4710_1_2264 (nat_lit 65536) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1134 (ec60404_4710_1_4980 z) (ec60404_4710_1_6058 j D R z m) (ec60404_4710_1_6853 j D R z m))) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_379 ec60404_4710_1_2249 ec60404_4710_1_1751 (ec60404_4710_1_6884 j D R z m) (ec60404_4710_1_6998 j D R z m))

private theorem ec60404_4710_1_7329 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2329 ec60404_4710_1_3023) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7328 j D R z m (ec60404_4710_1_4987 z (ec60404_4710_1_4975 z (ec60404_4710_1_5139 j D R z genericMarker)))

private theorem ec60404_4710_1_7338 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3826 ec60404_4710_1_4413) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3826 ec60404_4710_1_4413 Bool.true Bool.true (ec60404_4710_1_7324 j D R z m)

private theorem ec60404_4710_1_7343 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_3757) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3757 Bool.true (nat_lit 24) (ec60404_4710_1_7329 j D R z genericMarker m)

private theorem ec60404_4710_1_7358 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1861 (ec60404_4710_1_6497 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1861 (ec60404_4710_1_5463 z m) (ec60404_4710_1_6497 j D R z m tiny) (ec60404_4710_1_7303 j D R z m tiny)

private theorem ec60404_4710_1_7363 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4462 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3778 ec60404_4710_1_4462) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3778 ec60404_4710_1_4462 Bool.true Bool.true (ec60404_4710_1_7343 j D R z genericMarker m)

private theorem ec60404_4710_1_7375 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2270 ec60404_4710_1_3005) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6377 j D R z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_2270 ec60404_4710_1_3005 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_4948 z) ec60404_4710_1_2237 (nat_lit 65536) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1077 (ec60404_4710_1_4948 z) (ec60404_4710_1_6042 j D R z m) (ec60404_4710_1_6867 j D R z m))) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_2184 ec60404_4710_1_1751 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1026 (ec60404_4710_1_4928 z) (ec60404_4710_1_6026 j D R z m) (ec60404_4710_1_6883 j D R z m)) (ec60404_4710_1_6998 j D R z m))

private theorem ec60404_4710_1_7377 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2270 ec60404_4710_1_3005) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7375 j D R z m (ec60404_4710_1_5313 j D R z genericMarker)

private theorem ec60404_4710_1_7395 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 10901795161962772852871647566233599)) ec60404_4710_1_3728) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3728 Bool.true (nat_lit 10901795161962772852871647566233599) (ec60404_4710_1_7377 j D R z genericMarker m)

private theorem ec60404_4710_1_7401 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3506 ec60404_4710_1_3413) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) ec60404_4710_1_3506 ec60404_4710_1_3413 (ec60404_4710_1_6673 j D R z m tiny (nat_lit 32) (ec60404_4710_1_6978 j D R z m tiny)) (ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2193 (ec60404_4710_1_5328 m) (ec60404_4710_1_6538 j D R z m tiny) (ec60404_4710_1_7015 j D R z m tiny))

private theorem ec60404_4710_1_7427 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1828 (ec60404_4710_1_6485 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1828 (ec60404_4710_1_5737 j D R m) (ec60404_4710_1_6485 j D R z m tiny) (ec60404_4710_1_7358 j D R z m tiny)

private theorem ec60404_4710_1_7470 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (ec60404_4710_1_5426 j m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_2516 ec60404_4710_1_1755) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7471 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1755 (ec60404_4710_1_6481 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1755 (ec60404_4710_1_5426 j m) (ec60404_4710_1_6481 j D R z m tiny) (ec60404_4710_1_7427 j D R z m tiny)

private theorem ec60404_4710_1_7507 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_5481 j m) ec60404_4710_1_3573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5481 j m)) (Nat.add ec60404_4710_1_3246 ec60404_4710_1_3573) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6672 j D R z m tiny (ec60404_4710_1_5481 j m) ec60404_4710_1_3246 ec60404_4710_1_3573 (ec60404_4710_1_7470 j D R z m tiny)

private theorem ec60404_4710_1_7509 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3451 ec60404_4710_1_3085) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3451 ec60404_4710_1_3085 Bool.false Bool.false (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3412 Bool.false (nat_lit 858993459199) (ec60404_4710_1_6366 j D R z m (ec60404_4710_1_5361 m) (ec60404_4710_1_5395 m) ec60404_4710_1_2123 ec60404_4710_1_2585 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_892 (ec60404_4710_1_5361 m) (ec60404_4710_1_5943 j D R z m) (ec60404_4710_1_6913 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1543 (ec60404_4710_1_5395 m) (ec60404_4710_1_6286 j D R z m) (ec60404_4710_1_6675 j D R z m)) (ec60404_4710_1_5892 m))) (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3036 Bool.false (nat_lit 819199) (ec60404_4710_1_6368 j D R z m (ec60404_4710_1_5195 D R) (ec60404_4710_1_5237 j D R) ec60404_4710_1_1871 ec60404_4710_1_2141 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_5204 D R) ec60404_4710_1_1842 (nat_lit 1048576) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_201 (ec60404_4710_1_5204 D R) (ec60404_4710_1_5623 j D R m) (ec60404_4710_1_6983 j D R z m))) (ec60404_4710_1_6912 j D R z m) (ec60404_4710_1_5241 j D R)))

private theorem ec60404_4710_1_7523 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1686 (ec60404_4710_1_6472 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1686 (ec60404_4710_1_5360 m) (ec60404_4710_1_6472 j D R z m tiny) (ec60404_4710_1_7471 j D R z m tiny)

private theorem ec60404_4710_1_7524 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @LT.lt Real Real.instLT (ec60404_4710_1_4983 z) (ec60404_4710_1_4947 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2113 ec60404_4710_1_2867) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6377 j D R z m (ec60404_4710_1_4983 z) (ec60404_4710_1_4947 z) ec60404_4710_1_2113 ec60404_4710_1_2867 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_4958 z) ec60404_4710_1_2092 (nat_lit 65536) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_836 (ec60404_4710_1_4958 z) (ec60404_4710_1_5925 j D R z m) (ec60404_4710_1_6923 j D R z m))) (ec60404_4710_1_7152 j D R z m)

private theorem ec60404_4710_1_7525 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2113 ec60404_4710_1_2867) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7524 j D R z m (ec60404_4710_1_5054 z)

private theorem ec60404_4710_1_7544 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 3868562622766813359059763199)) ec60404_4710_1_3616) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3616 Bool.true (nat_lit 3868562622766813359059763199) (ec60404_4710_1_7525 j D R z m)

private theorem ec60404_4710_1_7551 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4468 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3637 ec60404_4710_1_4468) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3637 ec60404_4710_1_4468 Bool.true Bool.false (ec60404_4710_1_7544 j D R z m)

private theorem ec60404_4710_1_7587 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1663 (ec60404_4710_1_6428 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1663 (ec60404_4710_1_5461 m) (ec60404_4710_1_6428 j D R z m tiny) (ec60404_4710_1_7523 j D R z m tiny)

private theorem ec60404_4710_1_7590 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), @Eq Real (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_1774 ec60404_4710_1_2880) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6359 j D R z m (ec60404_4710_1_5528 j D R m) (ec60404_4710_1_5527 j D R m) ec60404_4710_1_1774 ec60404_4710_1_2880 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_29 (ec60404_4710_1_5528 j D R m) ec60404_4710_1_585 (ec60404_4710_1_6986 j D R z m)) (ec60404_4710_1_7122 j D R z m)

private theorem ec60404_4710_1_7612 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3248 ec60404_4710_1_3247) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3248 ec60404_4710_1_3247 Bool.false Bool.false (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3196 Bool.false (nat_lit 858993459199) (ec60404_4710_1_6359 j D R z m (ec60404_4710_1_5426 j m) (ec60404_4710_1_5416 j m) ec60404_4710_1_1925 ec60404_4710_1_2354 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_514 (ec60404_4710_1_5426 j m) (ec60404_4710_1_5752 j D R m) (ec60404_4710_1_6961 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1238 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6114 j D R z m) (ec60404_4710_1_6819 j D R z m)) (ec60404_4710_1_5696 j m))) (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3194 Bool.false (nat_lit 253530120045645880299340641075199) (ec60404_4710_1_6366 j D R z m (ec60404_4710_1_4946 z) (ec60404_4710_1_4958 z) ec60404_4710_1_2239 ec60404_4710_1_2063 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_4928 z) ec60404_4710_1_2176 (nat_lit 43) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1026 (ec60404_4710_1_4928 z) (ec60404_4710_1_6026 j D R z m) (ec60404_4710_1_6883 j D R z m))) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_836 (ec60404_4710_1_4958 z) (ec60404_4710_1_5925 j D R z m) (ec60404_4710_1_6923 j D R z m)) (ec60404_4710_1_4988 z)))

private theorem ec60404_4710_1_7619 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5426 j m) (ec60404_4710_1_5481 j m)) (Nat.add ec60404_4710_1_3246 ec60404_4710_1_3573) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7507 j D R z m tiny (ec60404_4710_1_6655 j D R z m tiny ec60404_4710_1_2477 (ec60404_4710_1_5481 j m) (ec60404_4710_1_6647 j D R z m tiny) (ec60404_4710_1_6653 j D R z m tiny))

private theorem ec60404_4710_1_7625 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4443 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4070 ec60404_4710_1_4443) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4070 ec60404_4710_1_4443 Bool.false Bool.false (ec60404_4710_1_7612 j D R z m)

private theorem ec60404_4710_1_7632 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1597 (ec60404_4710_1_6422 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1597 (ec60404_4710_1_5364 z m) (ec60404_4710_1_6422 j D R z m tiny) (ec60404_4710_1_7587 j D R z m tiny)

private theorem ec60404_4710_1_7635 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_1774 ec60404_4710_1_2880) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) ↦ ec60404_4710_1_7590 j D R z m (ec60404_4710_1_6699 j D hj hd R hr m)

private theorem ec60404_4710_1_7645 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.mul (Nat.succ (nat_lit 858993459199)) ec60404_4710_1_3472) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) ↦ ec60404_4710_1_6362 j D R z m ec60404_4710_1_3472 Bool.false (nat_lit 858993459199) (ec60404_4710_1_7635 j D hj hd R hr z m)

private theorem ec60404_4710_1_7659 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4340 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3511 ec60404_4710_1_4340) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3511 ec60404_4710_1_4340 Bool.false Bool.true (ec60404_4710_1_7645 j D hj hd R hr z m)

private theorem ec60404_4710_1_7675 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1512 (ec60404_4710_1_6391 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1512 (ec60404_4710_1_5808 j D R m) (ec60404_4710_1_6391 j D R z m tiny) (ec60404_4710_1_7632 j D R z m tiny)

private theorem ec60404_4710_1_7712 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1467 (ec60404_4710_1_6342 j D R z m tiny) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1467 (ec60404_4710_1_5172 tiny) (ec60404_4710_1_6342 j D R z m tiny) (ec60404_4710_1_7675 j D R z m tiny)

private theorem ec60404_4710_1_7751 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1449 (ec60404_4710_1_6233 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1449 (ec60404_4710_1_5821 j D R m tiny) (ec60404_4710_1_6233 j D R z m) (ec60404_4710_1_7712 j D R z m tiny)

private theorem ec60404_4710_1_7775 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3084 ec60404_4710_1_3938) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3084 ec60404_4710_1_3938 Bool.true Bool.false (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3024 Bool.true (nat_lit 714460047734392281685796294900685209574) (ec60404_4710_1_6377 j D R z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1781 ec60404_4710_1_2249 (ec60404_4710_1_6367 j D R z m ec60404_4710_1_232 ec60404_4710_1_1731 (nat_lit 18446744073709551616) (ec60404_4710_1_6345 j D R z m (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52717846605786576730385022546224807355064152269064988262400)) (ec60404_4710_1_6990 j D R z m))) (ec60404_4710_1_6884 j D R z m) (ec60404_4710_1_5326 j D R z genericMarker))) (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3925 Bool.false (nat_lit 858993459199) (ec60404_4710_1_6368 j D R z m (ec60404_4710_1_5347 m) (ec60404_4710_1_5354 m) ec60404_4710_1_2495 ec60404_4710_1_3362 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1400 (ec60404_4710_1_5347 m) (ec60404_4710_1_6207 j D R z m) (ec60404_4710_1_6761 j D R z m)) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_5257 m) ec60404_4710_1_1086 ec60404_4710_1_2600 ec60404_4710_1_1918 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1575 (ec60404_4710_1_5257 m) (ec60404_4710_1_6313 j D R z m) (ec60404_4710_1_6353 j D R z m)) (ec60404_4710_1_6381 j D R z m (nat_lit 1) (ec60404_4710_1_6982 j D R z m))) (ec60404_4710_1_5414 m (ec60404_4710_1_6686 m) (ec60404_4710_1_452 (ec60404_4710_1_5517 m) ec60404_4710_1_2076 (ec60404_4710_1_5284 m) (ec60404_4710_1_5273 m) ec60404_4710_1_464 ec60404_4710_1_731 (ec60404_4710_1_5549 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6005 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5553 m) (ec60404_4710_1_5213 m) ec60404_4710_1_579 (nat_lit 2) (ec60404_4710_1_5554 m ec60404_4710_1_84 (ec60404_4710_1_5213 m) (ec60404_4710_1_5378 m) (ec60404_4710_1_5869 m))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5553 m) ec60404_4710_1_1364 ec60404_4710_1_1135 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_5553 m) (ec60404_4710_1_5284 m) (ec60404_4710_1_5283 m) ec60404_4710_1_453 ec60404_4710_1_1124 (ec60404_4710_1_5554 m (nat_lit 1) (ec60404_4710_1_5284 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec60404_4710_1_6005 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5553 m) (ec60404_4710_1_5213 m) ec60404_4710_1_382 ec60404_4710_1_615 ec60404_4710_1_738 (ec60404_4710_1_6001 m) (ec60404_4710_1_5549 m ec60404_4710_1_219 ec60404_4710_1_382 (ec60404_4710_1_5496 m) (ec60404_4710_1_5555 m))) (ec60404_4710_1_5236 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5553 m) ec60404_4710_1_382 (ec60404_4710_1_5213 m) ec60404_4710_1_790 ec60404_4710_1_615 (ec60404_4710_1_5554 m ec60404_4710_1_219 ec60404_4710_1_382 (ec60404_4710_1_5496 m) (ec60404_4710_1_5555 m)) (ec60404_4710_1_6001 m) (ec60404_4710_1_5757 m)))))))

private theorem ec60404_4710_1_7783 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3827 ec60404_4710_1_3962) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7252 j D R z m genericMarker (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3958 Bool.false (nat_lit 858993459199) (ec60404_4710_1_6359 j D R z m (ec60404_4710_1_5416 j m) (ec60404_4710_1_5430 j m) ec60404_4710_1_2363 ec60404_4710_1_3534 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1238 (ec60404_4710_1_5416 j m) (ec60404_4710_1_6114 j D R z m) (ec60404_4710_1_6819 j D R z m)) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_940 j) (ec60404_4710_1_5347 m) ec60404_4710_1_2446 ec60404_4710_1_2505 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1315 (ec60404_4710_1_940 j) (ec60404_4710_1_6178 j D R z m) (ec60404_4710_1_6783 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1400 (ec60404_4710_1_5347 m) (ec60404_4710_1_6207 j D R z m) (ec60404_4710_1_6761 j D R z m))) (ec60404_4710_1_6691 j hj m)))

private theorem ec60404_4710_1_7801 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1391 (ec60404_4710_1_6205 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1391 (ec60404_4710_1_5444 z m) (ec60404_4710_1_6205 j D R z m) (ec60404_4710_1_7751 j D R z m tiny)

private theorem ec60404_4710_1_7805 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @Eq Real (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3558 ec60404_4710_1_4191) Bool.false :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6659 j D R z m tiny (ec60404_4710_1_5654 j m) (ec60404_4710_1_5686 j m) ec60404_4710_1_3558 ec60404_4710_1_4191 (ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_2437 (ec60404_4710_1_5654 j m) (ec60404_4710_1_6624 j D R z m tiny) (ec60404_4710_1_6760 j D R z m tiny)) (ec60404_4710_1_7619 j D R z m tiny)

private theorem ec60404_4710_1_7831 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3877 ec60404_4710_1_3912) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7133 j D R z m genericMarker (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3898 Bool.true (nat_lit 56294995342131199) (ec60404_4710_1_6377 j D R z m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2579 ec60404_4710_1_3223 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_5382 m) ec60404_4710_1_2556 (nat_lit 65536) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1494 (ec60404_4710_1_5382 m) (ec60404_4710_1_6241 j D R z m) (ec60404_4710_1_6717 j D R z m))) (ec60404_4710_1_6361 j D R z m (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2526 ec60404_4710_1_1751 (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1440 (ec60404_4710_1_5321 m) (ec60404_4710_1_6228 j D R z m) (ec60404_4710_1_6735 j D R z m)) (ec60404_4710_1_6998 j D R z m)) (ec60404_4710_1_6073 j D R z m genericMarker)))

private theorem ec60404_4710_1_7841 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1334 (ec60404_4710_1_6139 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1334 (ec60404_4710_1_5525 z m) (ec60404_4710_1_6139 j D R z m) (ec60404_4710_1_7801 j D R z m tiny)

private theorem ec60404_4710_1_7884 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1282 (ec60404_4710_1_6083 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1282 (ec60404_4710_1_5382 m) (ec60404_4710_1_6083 j D R z m) (ec60404_4710_1_7841 j D R z m tiny)

private theorem ec60404_4710_1_7899 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3427 ec60404_4710_1_4104) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3427 ec60404_4710_1_4104 Bool.false Bool.false (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3392 Bool.false (nat_lit 858993459199) (ec60404_4710_1_6359 j D R z m (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) ec60404_4710_1_2598 ec60404_4710_1_2020 (ec60404_4710_1_6345 j D R z m ec60404_4710_1_1575 (ec60404_4710_1_5257 m) (ec60404_4710_1_6313 j D R z m) (ec60404_4710_1_6353 j D R z m)) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_782 (ec60404_4710_1_5232 m) (ec60404_4710_1_5877 j D R z m) (ec60404_4710_1_6934 j D R z m)) (ec60404_4710_1_5409 m))) (ec60404_4710_1_7509 j D R z m)

private theorem ec60404_4710_1_7932 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1235 (ec60404_4710_1_6056 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1235 (ec60404_4710_1_5321 m) (ec60404_4710_1_6056 j D R z m) (ec60404_4710_1_7884 j D R z m tiny)

private theorem ec60404_4710_1_7968 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1166 (ec60404_4710_1_6035 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1166 (ec60404_4710_1_5231 m) (ec60404_4710_1_6035 j D R z m) (ec60404_4710_1_7932 j D R z m tiny)

private theorem ec60404_4710_1_7972 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3276 ec60404_4710_1_3747) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_3276 ec60404_4710_1_3747 Bool.false Bool.true (ec60404_4710_1_6362 j D R z m ec60404_4710_1_3234 Bool.false (nat_lit 3689348814741910323199) (ec60404_4710_1_6368 j D R z m (ec60404_4710_1_4955 z) (ec60404_4710_1_5292 j D R z) ec60404_4710_1_2048 ec60404_4710_1_2320 (ec60404_4710_1_6367 j D R z m (ec60404_4710_1_4896 z) ec60404_4710_1_1969 (nat_lit 1048576) (ec60404_4710_1_6345 j D R z m ec60404_4710_1_626 (ec60404_4710_1_4896 z) (ec60404_4710_1_5841 j D R m) (ec60404_4710_1_6945 j D R z m))) (ec60404_4710_1_6347 j D R z m ec60404_4710_1_1161 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6070 j D R z m) (ec60404_4710_1_6839 j D R z m)) (ec60404_4710_1_5268 j D R z))) (ec60404_4710_1_7395 j D R z genericMarker m)

private theorem ec60404_4710_1_7988 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4589 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4287 ec60404_4710_1_4589) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4287 ec60404_4710_1_4589 Bool.true Bool.true (ec60404_4710_1_7972 j D R z genericMarker m)

private theorem ec60404_4710_1_8003 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1119 (ec60404_4710_1_6007 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1119 (ec60404_4710_1_5292 j D R z) (ec60404_4710_1_6007 j D R z m) (ec60404_4710_1_7968 j D R z m tiny)

private theorem ec60404_4710_1_8052 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1089 (ec60404_4710_1_5979 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1089 (ec60404_4710_1_4948 z) (ec60404_4710_1_5979 j D R z m) (ec60404_4710_1_8003 j D R z m tiny)

private theorem ec60404_4710_1_8095 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny) ec60404_4710_1_1030 (ec60404_4710_1_5960 j D R z m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6657 j D R z m tiny ec60404_4710_1_1030 (ec60404_4710_1_4928 z) (ec60404_4710_1_5960 j D R z m) (ec60404_4710_1_8052 j D R z m tiny)

private theorem ec60404_4710_1_8127 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_2882 ec60404_4710_1_4205) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7250 j D R z m (ec60404_4710_1_7270 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8150 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1569273039322387588093571004596561740600893594530111238974600) ec60404_4710_1_2516 (ec60404_4710_1_6651 j D R z m tiny)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_111 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_2516 ec60404_4710_1_966) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6654 j D R z m tiny ec60404_4710_1_966 (ec60404_4710_1_111 z) (ec60404_4710_1_5936 j D R z m) (ec60404_4710_1_8095 j D R z m tiny)

private theorem ec60404_4710_1_8187 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec60404_4710_1_111 z))) (Nat.mul (nat_lit 256) ec60404_4710_1_2812) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6667 j D R z m tiny (ec60404_4710_1_111 z) ec60404_4710_1_2812 (nat_lit 256) (ec60404_4710_1_8150 j D R z m tiny)

private theorem ec60404_4710_1_8219 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6656 j D R z m tiny) (ec60404_4710_1_4896 z) ec60404_4710_1_3302 → @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2837 ec60404_4710_1_3302) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6661 j D R z m tiny (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) ec60404_4710_1_2837 ec60404_4710_1_3302 (ec60404_4710_1_8187 j D R z m tiny)

private theorem ec60404_4710_1_8275 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3558 ec60404_4710_1_4191) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_7805 j D R z m tiny (ec60404_4710_1_7005 j hj m)

private theorem ec60404_4710_1_8290 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 4294960742399)) ec60404_4710_1_4484) Bool.false :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4484 Bool.false (nat_lit 4294960742399) (ec60404_4710_1_8275 j D hj R z m tiny)

private theorem ec60404_4710_1_8307 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4549 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4488 ec60404_4710_1_4549) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4488 ec60404_4710_1_4549 Bool.false Bool.true (ec60404_4710_1_8290 j D hj R z m tiny)

private theorem ec60404_4710_1_8549 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3778 ec60404_4710_1_4462) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7363 j D R z genericMarker m (ec60404_4710_1_7831 j D R z m genericMarker_1)

private theorem ec60404_4710_1_8599 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3637 ec60404_4710_1_4468) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7551 j D R z m (ec60404_4710_1_7783 j D hj R z m genericMarker)

private theorem ec60404_4710_1_8602 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → ∀ (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4526 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4582 ec60404_4710_1_4526) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4582 ec60404_4710_1_4526 Bool.true Bool.true (ec60404_4710_1_8599 j D hj R z m genericMarker)

private theorem ec60404_4710_1_8620 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3511 ec60404_4710_1_4340) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_7659 j D hj hd R hr z m (ec60404_4710_1_7775 j D R z genericMarker m)

private theorem ec60404_4710_1_8622 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_3826 ec60404_4710_1_4413) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7338 j D R z m (ec60404_4710_1_8127 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8628 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4615 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4578 ec60404_4710_1_4615) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4578 ec60404_4710_1_4615 Bool.true Bool.false (ec60404_4710_1_8622 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8640 :
    ∀ (j D : Nat) (R : Real) (z m : Nat) (tiny : Real), @LT.lt Real Real.instLT (ec60404_4710_1_4919 z) (ec60404_4710_1_4896 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2837 ec60404_4710_1_3302) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (tiny : Real) ↦ ec60404_4710_1_8219 j D R z m tiny (ec60404_4710_1_7302 j D R z m tiny)

private theorem ec60404_4710_1_8641 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_2837 ec60404_4710_1_3302) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_8640 j D R z m tiny (ec60404_4710_1_5325 j D R z genericMarker)

private theorem ec60404_4710_1_8649 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4070 ec60404_4710_1_4443) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) ↦ ec60404_4710_1_7625 j D R z m (ec60404_4710_1_7899 j D R z m)

private theorem ec60404_4710_1_8653 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat) (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 19342783599043548860016230399)) ec60404_4710_1_3981) Bool.true :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_3981 Bool.true (nat_lit 19342783599043548860016230399) (ec60404_4710_1_8641 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_8926 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4287 ec60404_4710_1_4589) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7988 j D R z genericMarker m (ec60404_4710_1_8549 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_8929 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4711 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4691 ec60404_4710_1_4711) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4691 ec60404_4710_1_4711 Bool.true Bool.true (ec60404_4710_1_8926 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9072 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4582 ec60404_4710_1_4526) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8602 j D hj R z m genericMarker_1 (ec60404_4710_1_8620 j D hj hd R hr z genericMarker m)

private theorem ec60404_4710_1_9086 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4578 ec60404_4710_1_4615) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8628 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_8649 j D R z m)

private theorem ec60404_4710_1_9089 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) ec60404_4710_1_4779 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6356 j D R z m ec60404_4710_1_4734 ec60404_4710_1_4779 Bool.true Bool.true (ec60404_4710_1_9086 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9200 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4691 ec60404_4710_1_4711) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_8929 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9072 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9262 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6349 j D R z m) (Nat.add ec60404_4710_1_4734 ec60404_4710_1_4779) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_9089 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_9200 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9265 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5395 m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7281 j D R z m (ec60404_4710_1_9262 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9266 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_5328 m) (ec60404_4710_1_5535 j D R m) → False :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_5328 m) (ec60404_4710_1_5535 j D R m)) (ec60404_4710_1_5395 m) (ec60404_4710_1_5580 j D R m) (ec60404_4710_1_5638 j D R m (ec60404_4710_1_6022 j D R z m genericMarker_1)) (ec60404_4710_1_9265 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9267 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_5328 m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_5328 m) (ec60404_4710_1_5535 j D R m) (ec60404_4710_1_9266 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9274 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_3506 ec60404_4710_1_3413) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_7401 j D R z m tiny (ec60404_4710_1_9267 j D hj hd R hr z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9275 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.mul (Nat.succ (nat_lit 24)) ec60404_4710_1_4232) Bool.true :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6663 j D R z m tiny ec60404_4710_1_4232 Bool.true (nat_lit 24) (ec60404_4710_1_9274 j D hj hd R hr z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9277 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_3988 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4245 ec60404_4710_1_3988) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4245 ec60404_4710_1_3988 Bool.true Bool.true (ec60404_4710_1_9275 j D hj hd R hr z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9287 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4245 ec60404_4710_1_3988) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_9277 j D hj hd R hr z genericMarker m genericMarker_1 tiny (ec60404_4710_1_8653 j D R z genericMarker m tiny)

private theorem ec60404_4710_1_9295 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4488 ec60404_4710_1_4549) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_8307 j D hj R z m tiny (ec60404_4710_1_9287 j D hj hd R hr z genericMarker m genericMarker_1 tiny)

private theorem ec60404_4710_1_9296_q847_oai :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (tiny : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) ec60404_4710_1_4695 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6656 j D R z m tiny) (Nat.add ec60404_4710_1_4697 ec60404_4710_1_4695) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (tiny : Real) ↦ ec60404_4710_1_6666 j D R z m tiny ec60404_4710_1_4697 ec60404_4710_1_4695 Bool.true Bool.true (ec60404_4710_1_9295 j D hj hd R hr z genericMarker m genericMarker_1 tiny)

end OAI.NumberTheory.Transcendence.Exponential.ME
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9296_q847_oai := @OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9296_q847_oai
