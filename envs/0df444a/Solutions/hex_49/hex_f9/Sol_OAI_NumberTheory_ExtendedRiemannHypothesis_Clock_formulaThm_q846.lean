-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.formulaThm_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:41:42.685131+00:00
-- url     : https://prove2.me/submissions/638ed513-9513-4bc8-8323-19ad34b62c3d

import Lean
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Theorems.hex_a7.hex_83.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Formula_ec7940_4806_1_509_q846
import Theorems.hex_0b.hex_fd.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Formula_solve_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Params
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters for the clock construction

Finite quantitative estimates are collected separately from checking them under asymptotic
hypotheses. `Params` contains the inputs to these estimates. In addition to parameters from
the paper (`q` prime, `m` multiplicity, `M` a bound for Seed geometry) it includes a convenient
slack parameter `B`: this can be taken polylogarithmic in `m`.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

namespace Params

variable (p : Params)

/-- Shorthand to pass all lower bounds to `scl`. -/
theorem lower :
    1000000 ≤ p.q ∧ p.q ≤ p.B ∧ p.B ^ 500 ≤ p.m ∧ 1000 * (p.q : ℝ) ≤ p.M :=
  ⟨p.q_lower, p.B_lower, p.m_lower, p.M_lower⟩

end Params

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Series
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

namespace Series

variable {α β R : Type*} [Ring R]

open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl

theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl

theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  ext; simp [coeff_D, coeff_pull]

@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  ext
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl

theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  ext s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]

variable {T : α → R}

theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl

@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]

theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc

theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)

theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]

theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  ext; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]

theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  ext; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]

theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  ext s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Definitions
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl

variable (t : C → ℝ)

theorem coeff_iterate_empty (u : ℝ) (T : α → Mat) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Counting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Counting bounds

Two key counting estimates for circuit construction. The elementary bounded-multiplicities
encoding gives a sufficient bound in both cases.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {α : Type*} [DecidableEq α] {n B : ℕ}

private theorem counts_inj {s t : Multiset α} {hs : s.card ≤ n} {ht : t.card ≤ n}
    (e : counts s hs = counts t ht) : s = t :=
  Multiset.ext.mpr fun x => congrArg Fin.val (congrFun e x)

/-- The universe of possible template terms is finite with controlled size. -/
theorem exists_term_finset (m k : ℕ) (hk : 0 < k) (hB : B ≤ 2 * k) :
    ∃ s : Finset (Term B), (∀ e, e ∈ s ↔ Term.Bounds m k e) ∧
      s.card ≤ (2 * k + 1) ^ (2 * B + 4) := by
  let P (e : Term B) := Term.Bounds m k e
  let f (x : Subtype P) :
      ((Letter B → Fin (2 * k + 1)) × Fin B × Fin (2 * k + 1) × Bool) :=
    (counts x.val.slots (by have := x.property.degree; omega),
      x.val.pad, ⟨x.val.high, by have := x.property.degree; omega⟩, x.val.extra)
  have hi : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Term.ext (counts_inj h.1) h.2.1 h.2.2.1 h.2.2.2)
  let := Fintype.ofInjective f hi
  refine ⟨Finset.univ.map (Function.Embedding.subtype P), ?_, ?_⟩
  · intro e
    simp [P]
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Letter.card] at h
  rw [Finset.card_map, Finset.card_univ]
  apply h.trans
  rw [show 2 * B + 4 = 2 * B + 1 + (1 + (1 + 1)) by omega, pow_add _ (2 * B + 1)]
  apply Nat.mul_le_mul_left
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Newton
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quadratic convergence of the clock factorization algorithm

The key estimate on the factorization used for circuit construction: powers of two
degrees are correct after logarithmically many iterations. We also show that the
factorization equation holds in the limit. The only property of the projections used
here is that they sum to the identity and preserve degree. Slope control is proved
separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {R α : Type*} [Ring R]

namespace Series

variable {n m : ℕ} {f g : Series α R}

theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem Vanishes.sub (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f - g) := by
  intro s hs
  rw [map_sub, hf _ hs, hg _ hs, sub_self]

theorem Vanishes.add (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro s hs
  rw [map_add, hf _ hs, hg _ hs, add_zero]

theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim

theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf

theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)

theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]

theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  ext s
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]

theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih

end Series

open Series

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

theorem Series.Vanishes.cut {f : Ser} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]

theorem cut_fast_add_slow (n : ℕ) (f : Ser) :
    cut .fast t u n f + cut .slow t u n f = f := by
  ext s i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all

private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n + n) ((1 - p) * x * (1 - q) - 1) := by
  have ex : x = p + q + 1 := by rw [he, sub_add_cancel]
  have e : (1 - p) * x * (1 - q) - 1 =
      p * x * q - p * (x - 1) - (x - 1) * q := by rw [ex]; noncomm_ring
  rw [e]
  exact (((hp.mul_right _).mul hq).sub (hp.mul h)).sub (h.mul hq)

private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)

private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]

/-- Quadratic convergence. -/
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩

@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1

@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2

/-- Factorization equation, in terms of the inverse factors. -/
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes n (fast t u T - x) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).1]
    exact sub_self _
  have hb : Vanishes n (slow t u T - y) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).2]
    exact sub_self _
  have hc : Vanishes n (x * expo T * y - 1) :=
    fun s hs => vanish_error _ _ _ _ s (hs.trans hlt)
  have e :
      fast t u T * expo T * slow t u T - 1 =
        (fast t u T - x) * expo T * slow t u T +
        x * expo T * (slow t u T - y) + (x * expo T * y - 1) := by noncomm_ring
  rw [e]
  exact (((ha.mul_right _).mul_right _).add (hb.mul_left _)).add hc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

section Natural
variable (m n : ℕ)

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

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h
theorem natNLt (a b : ℕ) (h : ¬a < b) : (b : ℝ) ≤ a := natLe b a (le_of_not_gt h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Assemble
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

private theorem ec7940_839_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_171 (ec7940_839_1_441 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

private theorem ec7940_839_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_839_1_446 p)

private theorem ec7940_839_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_839_1_446 p)

private theorem ec7940_839_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_839_1_446 p)

private theorem ec7940_839_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_166 (ec7940_839_1_434 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p) (ec7940_839_1_442 p)

private theorem ec7940_839_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_164 (ec7940_839_1_433 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)

private theorem ec7940_839_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_144 (ec7940_839_1_429 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p) (ec7940_839_1_495 p)

private theorem ec7940_839_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_141 (ec7940_839_1_427 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p) (ec7940_839_1_497 p)

private theorem ec7940_839_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_127 (ec7940_839_1_417 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p) (ec7940_839_1_498 p)

private theorem ec7940_839_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_122 (ec7940_839_1_410 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p) (ec7940_839_1_500 p)

private theorem ec7940_839_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_117 (ec7940_839_1_404 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p) (ec7940_839_1_501 p)

private theorem ec7940_839_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_116 (ec7940_839_1_394 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p) (ec7940_839_1_504 p)

private theorem ec7940_839_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_103 (ec7940_839_1_378 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p) (ec7940_839_1_505 p)

private theorem ec7940_839_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_89 (ec7940_839_1_365 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p) (ec7940_839_1_507 p)

private theorem ec7940_839_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p) ec7940_839_1_67 ec7940_839_1_279 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_444 p ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279 (ec7940_839_1_508 p)

private theorem ec7940_839_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_839_1_171 ec7940_839_1_24) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_445 p ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159 (ec7940_839_1_510 p)

private theorem ec7940_839_1_519 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_839_1_446 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_290 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_454 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) ec7940_839_1_207 ec7940_839_1_290 (ec7940_839_1_447 p ec7940_839_1_137 ec7940_839_1_195 (nat_lit 594) (ec7940_839_1_511 p))

private theorem ec7940_839_1_543 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_839_1_137) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_839_1_21) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_519 p (ec7940_839_1_456 p ec7940_839_1_21 ec7940_839_1_285 (nat_lit 256) (ec7940_839_1_443 p ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p) (ec7940_839_1_492 p)))

private theorem ec7940_839_1_544 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_839_1_446 p) (Nat.add ec7940_839_1_207 ec7940_839_1_290) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_543 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_4696_1_11 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1

private theorem ec7940_4696_1_28 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_24 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4696_1_24 p)

private theorem ec7940_4696_1_29 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y a b c : Real), @Eq Real (ec7940_4696_1_20 p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) c :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4696_1_20 p)

private theorem ec7940_4696_1_36 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_4696_1_20 p)

private theorem ec7940_4696_1_37 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_20 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4696_1_20 p)

private theorem ec7940_4696_1_38 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec7940_4696_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec7940_4696_1_23

private theorem ec7940_4696_1_39 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec7940_4696_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec7940_4696_1_23

private theorem ec7940_4696_1_46 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec7940_4696_1_23) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 44) ec7940_4696_1_23 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 44) ec7940_4696_1_23

private theorem ec7940_4696_1_48 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec7940_4696_1_23) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec7940_4696_1_23

private theorem ec7940_4696_1_52 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec7940_4696_1_23), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 s ec7940_4696_1_23 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec7940_4696_1_23

private theorem ec7940_4696_1_53 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4696_1_20 p)

private theorem ec7940_4696_1_59 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_4696_1_17 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec7940_4696_1_17) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec7940_4696_1_17 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

private theorem ec7940_4696_1_62 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec7940_4696_1_58 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_58 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4696_1_58

private theorem ec7940_4696_1_80 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_27 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) ec7940_4696_1_27) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) c) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_36 p ec7940_4696_1_27

private theorem ec7940_4696_1_82 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_24 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_24 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_53 p (ec7940_4696_1_24 p)

private theorem ec7940_4696_1_93 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec7940_4696_1_88 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec7940_4696_1_88 p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec7940_4696_1_88 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

private theorem ec7940_4696_1_97 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_94 p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_94 p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec7940_4696_1_94 p)

private theorem ec7940_4696_1_102 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_58 (ec7940_4696_1_20 p)) (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_62 (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec7940_4696_1_124 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LT.lt Real Real.instLT (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_24 p) → @LE.le Real Real.instLE (ec7940_4696_1_24 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_24 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_107 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_107 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_24 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_107 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4696_1_24 p) (ec7940_4696_1_107 p)

private theorem ec7940_4696_1_130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_25 ec7940_4696_1_118 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_135 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_25 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118

private theorem ec7940_4696_1_138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LT.lt Real Real.instLT (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_20 p) → @LE.le Real Real.instLE (ec7940_4696_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_122 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_122 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_122 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_53 p (ec7940_4696_1_122 p)

private theorem ec7940_4696_1_147 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_92 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_92 p) → @LT.lt Real Real.instLT (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_92 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_92 p) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_92 p) → @LE.le Real Real.instLE (ec7940_4696_1_92 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_107 p) → @LE.le Real Real.instLE (ec7940_4696_1_107 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_107 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_92 p) (ec7940_4696_1_107 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_92 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_107 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4696_1_92 p) (ec7940_4696_1_107 p)

private theorem ec7940_4696_1_149 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_145 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_145 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_145 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_145 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p))) (@LE.le Real Real.instLE (ec7940_4696_1_145 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec7940_4696_1_145 p)

private theorem ec7940_4696_1_150 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_145 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_145 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_145 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p))) (@LE.le Real Real.instLE (ec7940_4696_1_145 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4696_1_149 p).2

private theorem ec7940_4696_1_154 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_15 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p)

private theorem ec7940_4696_1_156 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_38 (ec7940_4696_1_143 p)

private theorem ec7940_4696_1_158 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p) ec7940_4696_1_23 (ec7940_4696_1_143 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_52 (ec7940_4696_1_143 p)

private theorem ec7940_4696_1_159 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_48 (ec7940_4696_1_143 p)

private theorem ec7940_4696_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) ec7940_4696_1_15 (ec7940_4696_1_142 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p)

private theorem ec7940_4696_1_162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_15 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p)

private theorem ec7940_4696_1_179 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_108 p) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec7940_4696_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_108 p) → @LE.le Real Real.instLE (ec7940_4696_1_108 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_122 p) → @LE.le Real Real.instLE (ec7940_4696_1_122 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_122 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_108 p) (ec7940_4696_1_122 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_108 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_122 p))))))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec7940_4696_1_108 p) (ec7940_4696_1_122 p)).2.2.2.2.2

private theorem ec7940_4696_1_188 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec7940_4696_1_58 (ec7940_4696_1_152 p)) (ec7940_4696_1_152 p) Bool.false (nat_lit 10) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_62 (ec7940_4696_1_152 p) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec7940_4696_1_194 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec7940_4696_1_185 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_185 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_185 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_185 p))) (And (@LT.lt Real Real.instLT (ec7940_4696_1_185 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec7940_4696_1_185 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec7940_4696_1_185 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_185 p))) (@LE.le Real Real.instLE (ec7940_4696_1_185 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec7940_4696_1_185 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec7940_4696_1_185 p)

private theorem ec7940_4696_1_232 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_3 ec7940_4696_1_77 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133

private theorem ec7940_4696_1_240 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) ec7940_4696_1_27) (ec7940_4696_1_128 p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_24 p) (ec7940_4696_1_128 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec7940_4696_1_24 p) ec7940_4696_1_27 (ec7940_4696_1_128 p) (ec7940_4696_1_128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4696_1_128 p))

private theorem ec7940_4696_1_247 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_38 (ec7940_4696_1_244 p)

private theorem ec7940_4696_1_248 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p) ec7940_4696_1_23 (ec7940_4696_1_244 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_52 (ec7940_4696_1_244 p)

private theorem ec7940_4696_1_250 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_23 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_48 (ec7940_4696_1_244 p)

private theorem ec7940_4696_1_251 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_249 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4696_1_249 p)

private theorem ec7940_4696_1_252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4696_1_249 p)

private theorem ec7940_4696_1_253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_143 p) ec7940_4696_1_5 (ec7940_4696_1_72 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_39 (ec7940_4696_1_143 p) ec7940_4696_1_5 (ec7940_4696_1_108 p) (ec7940_4696_1_72 p) (ec7940_4696_1_158 p)

private theorem ec7940_4696_1_254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) ec7940_4696_1_9 (ec7940_4696_1_120 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) ec7940_4696_1_9 (ec7940_4696_1_19 p) (ec7940_4696_1_120 p) (ec7940_4696_1_161 p)

private theorem ec7940_4696_1_260 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) ec7940_4696_1_74 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) (Nat.mul (Nat.succ n) ec7940_4696_1_74) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4696_1_249 p) ec7940_4696_1_74

private theorem ec7940_4696_1_269 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) ec7940_4696_1_87 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) ec7940_4696_1_101 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) (Nat.add ec7940_4696_1_87 ec7940_4696_1_101) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4696_1_249 p) ec7940_4696_1_87 ec7940_4696_1_101

private theorem ec7940_4696_1_284 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec7940_4696_1_214 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec7940_4696_1_196 p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4696_1_214 p) (ec7940_4696_1_196 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4696_1_27 (ec7940_4696_1_196 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)

private theorem ec7940_4696_1_293 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_94 p) (ec7940_4696_1_24 p)) (ec7940_4696_1_157 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4696_1_94 p) (ec7940_4696_1_24 p) (ec7940_4696_1_128 p) (ec7940_4696_1_96 p) (ec7940_4696_1_157 p) (ec7940_4696_1_97 p) (ec7940_4696_1_28 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec7940_4696_1_24 p) (ec7940_4696_1_128 p) ec7940_4696_1_27 (ec7940_4696_1_128 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec7940_4696_1_128 p)))

private theorem ec7940_4696_1_302 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p) ec7940_4696_1_5 (ec7940_4696_1_205 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_39 (ec7940_4696_1_244 p) ec7940_4696_1_5 (ec7940_4696_1_152 p) (ec7940_4696_1_205 p) (ec7940_4696_1_248 p)

private theorem ec7940_4696_1_303 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p)) (ec7940_4696_1_152 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_23 ec7940_4696_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_250 p ec7940_4696_1_5 (ec7940_4696_1_152 p) (ec7940_4696_1_205 p) (ec7940_4696_1_248 p)

private theorem ec7940_4696_1_313 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_195 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_23 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_247 p (nat_lit 1) (ec7940_4696_1_195 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4696_1_302 p)

private theorem ec7940_4696_1_322 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_20 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_55 (ec7940_4696_1_20 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) ec7940_4696_1_25 ec7940_4696_1_118 (Nat.add ec7940_4696_1_85 ec7940_4696_1_100) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_55 (nat_lit 0) (ec7940_4696_1_30 ec7940_4696_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec7940_4696_1_134) (ec7940_4696_1_135 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec7940_4696_1_134 ec7940_4696_1_85 ec7940_4696_1_100 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec7940_4696_1_134 ec7940_4696_1_65 Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec7940_4696_1_134 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_27 (nat_lit 0) ec7940_4696_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec7940_4696_1_134) (ec7940_4696_1_130 (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4696_1_232) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec7940_4696_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_4696_1_27) ec7940_4696_1_55 ec7940_4696_1_68 ec7940_4696_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec7940_4696_1_134 ec7940_4696_1_27 ec7940_4696_1_51 (nat_lit 1000000) (ec7940_4696_1_135 (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) ec7940_4696_1_232)) (ec7940_4696_1_130 ec7940_4696_1_3 ec7940_4696_1_55 ec7940_4696_1_77 ec7940_4696_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_4696_1_55 ec7940_4696_1_27 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_4696_1_18))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec7940_4696_1_18 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)

private theorem ec7940_4696_1_324 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_24 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_20 p) (ec7940_4696_1_24 p) (ec7940_4696_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)

private theorem ec7940_4696_1_329 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_330 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_331 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_163 (ec7940_4696_1_328 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_333 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)

private theorem ec7940_4696_1_334 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_335 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_336 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_337 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_338 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_339 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_340 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_341 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4696_1_332 p)

private theorem ec7940_4696_1_343 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_249 p) (Nat.add ec7940_4696_1_78 ec7940_4696_1_40) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4696_1_249 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec7940_4696_1_152 p)) (ec7940_4696_1_195 p) ec7940_4696_1_78 ec7940_4696_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4696_1_249 p) (ec7940_4696_1_152 p) ec7940_4696_1_63 (nat_lit 10) (ec7940_4696_1_247 p ec7940_4696_1_5 (ec7940_4696_1_152 p) (ec7940_4696_1_205 p) (ec7940_4696_1_248 p))) (ec7940_4696_1_250 p (nat_lit 1) (ec7940_4696_1_195 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4696_1_302 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4696_1_195 p) (ec7940_4696_1_152 p) Bool.false (nat_lit 10) (nat_lit 0) (ec7940_4696_1_188 p))

private theorem ec7940_4696_1_345 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec7940_4696_1_20 p) (ec7940_4696_1_24 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec7940_4696_1_82 p).1 (ec7940_4696_1_322 p) (ec7940_4696_1_324 p)

private theorem ec7940_4696_1_346 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_107 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec7940_4696_1_15 (ec7940_4696_1_142 p) (Nat.add ec7940_4696_1_89 ec7940_4696_1_105) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_107 p) (nat_lit 0) (ec7940_4696_1_26 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4696_1_160 p)) (ec7940_4696_1_162 p (nat_lit 1) (ec7940_4696_1_107 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_4696_1_254 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4696_1_160 p) ec7940_4696_1_89 ec7940_4696_1_105 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4696_1_160 p) ec7940_4696_1_73 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4696_1_160 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_19 p) (nat_lit 0) ec7940_4696_1_67 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4696_1_160 p)) (ec7940_4696_1_154 p ec7940_4696_1_9 (ec7940_4696_1_19 p) (ec7940_4696_1_120 p) (ec7940_4696_1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_114 p) (ec7940_4696_1_19 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_112 p) (ec7940_4696_1_114 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec7940_4696_1_24 p) ec7940_4696_1_21 ((by decide +kernel))).2.1 (ec7940_4696_1_324 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec7940_4696_1_114 p) (ec7940_4696_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec7940_4696_1_21))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec7940_4696_1_104 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4696_1_160 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_4696_1_19 p)) (ec7940_4696_1_107 p) ec7940_4696_1_79 ec7940_4696_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4696_1_160 p) (ec7940_4696_1_19 p) ec7940_4696_1_71 (nat_lit 4) (ec7940_4696_1_162 p ec7940_4696_1_9 (ec7940_4696_1_19 p) (ec7940_4696_1_120 p) (ec7940_4696_1_161 p))) (ec7940_4696_1_154 p (nat_lit 1) (ec7940_4696_1_107 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec7940_4696_1_254 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4696_1_107 p) (ec7940_4696_1_19 p) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec7940_4696_1_56 (ec7940_4696_1_19 p) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec7940_4696_1_17)))))

private theorem ec7940_4696_1_347 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p)

private theorem ec7940_4696_1_348 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_153 (ec7940_4696_1_327 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p)

private theorem ec7940_4696_1_349 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_146 (ec7940_4696_1_325 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_146 (ec7940_4696_1_113 p) (ec7940_4696_1_325 p) (ec7940_4696_1_348 p)

private theorem ec7940_4696_1_350 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_144 (ec7940_4696_1_323 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_144 (ec7940_4696_1_219 p) (ec7940_4696_1_323 p) (ec7940_4696_1_349 p)

private theorem ec7940_4696_1_351 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_141 (ec7940_4696_1_321 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_141 (ec7940_4696_1_125 p) (ec7940_4696_1_321 p) (ec7940_4696_1_350 p)

private theorem ec7940_4696_1_352 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_200 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_137 (ec7940_4696_1_200 p) (ec7940_4696_1_320 p) (ec7940_4696_1_351 p)

private theorem ec7940_4696_1_353 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_137 (ec7940_4696_1_320 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_137 (ec7940_4696_1_200 p) (ec7940_4696_1_320 p) (ec7940_4696_1_351 p)

private theorem ec7940_4696_1_354 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_137 (ec7940_4696_1_200 p) (ec7940_4696_1_320 p) (ec7940_4696_1_351 p)

private theorem ec7940_4696_1_355 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_219 p) ec7940_4696_1_228 → @LT.lt Real Real.instLT (ec7940_4696_1_200 p) (ec7940_4696_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_225 ec7940_4696_1_228) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_341 p (ec7940_4696_1_200 p) (ec7940_4696_1_219 p) ec7940_4696_1_225 ec7940_4696_1_228 (ec7940_4696_1_352 p)

private theorem ec7940_4696_1_356 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_54 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_132 (ec7940_4696_1_54 p) (ec7940_4696_1_317 p) (ec7940_4696_1_353 p)

private theorem ec7940_4696_1_357 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_54 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_132) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_132 (ec7940_4696_1_54 p) (ec7940_4696_1_317 p) (ec7940_4696_1_353 p)

private theorem ec7940_4696_1_358 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_132 (ec7940_4696_1_317 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_132 (ec7940_4696_1_54 p) (ec7940_4696_1_317 p) (ec7940_4696_1_353 p)

private theorem ec7940_4696_1_359 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_47 p) ec7940_4696_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) (ec7940_4696_1_47 p)) (Nat.add ec7940_4696_1_222 ec7940_4696_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_335 p (ec7940_4696_1_54 p) (ec7940_4696_1_47 p) ec7940_4696_1_222 ec7940_4696_1_209 (ec7940_4696_1_357 p)

private theorem ec7940_4696_1_360 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_13) ec7940_4696_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_223 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p (ec7940_4696_1_54 p) ec7940_4696_1_13 ec7940_4696_1_223 ec7940_4696_1_234 (ec7940_4696_1_356 p)

private theorem ec7940_4696_1_361 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_127 (ec7940_4696_1_315 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_127 (ec7940_4696_1_189 p) (ec7940_4696_1_315 p) (ec7940_4696_1_358 p)

private theorem ec7940_4696_1_362 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_127 (ec7940_4696_1_189 p) (ec7940_4696_1_315 p) (ec7940_4696_1_358 p)

private theorem ec7940_4696_1_363 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_189 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_127 (ec7940_4696_1_189 p) (ec7940_4696_1_315 p) (ec7940_4696_1_358 p)

private theorem ec7940_4696_1_364 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_113 p) (ec7940_4696_1_125 p))) (Nat.add ec7940_4696_1_230 ec7940_4696_1_226) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p (ec7940_4696_1_113 p) (ec7940_4696_1_125 p) ec7940_4696_1_230 ec7940_4696_1_226 (ec7940_4696_1_333 p ec7940_4696_1_146 (ec7940_4696_1_113 p) (ec7940_4696_1_325 p) (ec7940_4696_1_348 p)) (ec7940_4696_1_333 p ec7940_4696_1_141 (ec7940_4696_1_125 p) (ec7940_4696_1_321 p) (ec7940_4696_1_350 p))

private theorem ec7940_4696_1_365 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_201 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_123 (ec7940_4696_1_201 p) (ec7940_4696_1_314 p) (ec7940_4696_1_361 p)

private theorem ec7940_4696_1_366 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_123 (ec7940_4696_1_201 p) (ec7940_4696_1_314 p) (ec7940_4696_1_361 p)

private theorem ec7940_4696_1_367 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_123 (ec7940_4696_1_314 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_123 (ec7940_4696_1_201 p) (ec7940_4696_1_314 p) (ec7940_4696_1_361 p)

private theorem ec7940_4696_1_368 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_189 p) ec7940_4696_1_221 → @Eq Real (ec7940_4696_1_189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_113 p) (ec7940_4696_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_277 ec7940_4696_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_113 p) (ec7940_4696_1_125 p)) (ec7940_4696_1_189 p) ec7940_4696_1_277 ec7940_4696_1_221 (ec7940_4696_1_364 p)

private theorem ec7940_4696_1_369 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_223 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_360 p (ec7940_4696_1_347 p)

private theorem ec7940_4696_1_370 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_189 p)) ec7940_4696_1_220 → @Eq Real (ec7940_4696_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_189 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_217 ec7940_4696_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_189 p)) ec7940_4696_1_217 ec7940_4696_1_220 (ec7940_4696_1_365 p)

private theorem ec7940_4696_1_371 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_148 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_121 (ec7940_4696_1_148 p) (ec7940_4696_1_310 p) (ec7940_4696_1_367 p)

private theorem ec7940_4696_1_372 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_121 (ec7940_4696_1_310 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_121 (ec7940_4696_1_148 p) (ec7940_4696_1_310 p) (ec7940_4696_1_367 p)

private theorem ec7940_4696_1_373 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_148 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_121 (ec7940_4696_1_148 p) (ec7940_4696_1_310 p) (ec7940_4696_1_367 p)

private theorem ec7940_4696_1_374 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_113 p) ec7940_4696_1_231 → @Eq Real (ec7940_4696_1_113 p) (ec7940_4696_1_57 p ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (ec7940_4696_1_57 p ec7940_4696_1_13) (ec7940_4696_1_113 p) ec7940_4696_1_275 ec7940_4696_1_231 (ec7940_4696_1_369 p)

private theorem ec7940_4696_1_375 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_148 p))) ec7940_4696_1_216 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec7940_4696_1_332 p) (ec7940_4696_1_148 p) ec7940_4696_1_216 (ec7940_4696_1_371 p)

private theorem ec7940_4696_1_376 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_165 p) ec7940_4696_1_191 → @Eq Real (ec7940_4696_1_148 p) (ec7940_4696_1_165 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_215 ec7940_4696_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_148 p) (ec7940_4696_1_165 p) ec7940_4696_1_215 ec7940_4696_1_191 (ec7940_4696_1_373 p)

private theorem ec7940_4696_1_377 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_115 (ec7940_4696_1_306 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_115 (ec7940_4696_1_164 p) (ec7940_4696_1_306 p) (ec7940_4696_1_372 p)

private theorem ec7940_4696_1_378 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_164 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_115 (ec7940_4696_1_164 p) (ec7940_4696_1_306 p) (ec7940_4696_1_372 p)

private theorem ec7940_4696_1_379 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_115 (ec7940_4696_1_164 p) (ec7940_4696_1_306 p) (ec7940_4696_1_372 p)

private theorem ec7940_4696_1_380 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT (ec7940_4696_1_200 p) (ec7940_4696_1_219 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_225 ec7940_4696_1_228) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_355 p (ec7940_4696_1_330 p ec7940_4696_1_144 (ec7940_4696_1_219 p) (ec7940_4696_1_323 p) (ec7940_4696_1_349 p))

private theorem ec7940_4696_1_381 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_164 p) ec7940_4696_1_212 → @Eq Real (ec7940_4696_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_148 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_216 ec7940_4696_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_148 p)) (ec7940_4696_1_164 p) ec7940_4696_1_216 ec7940_4696_1_212 (ec7940_4696_1_375 p)

private theorem ec7940_4696_1_382 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_13) ec7940_4696_1_234 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_164 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_211 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p (ec7940_4696_1_164 p) ec7940_4696_1_13 ec7940_4696_1_211 ec7940_4696_1_234 (ec7940_4696_1_378 p)

private theorem ec7940_4696_1_383 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_47 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_109 (ec7940_4696_1_47 p) (ec7940_4696_1_304 p) (ec7940_4696_1_377 p)

private theorem ec7940_4696_1_384 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_109 (ec7940_4696_1_304 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_109 (ec7940_4696_1_47 p) (ec7940_4696_1_304 p) (ec7940_4696_1_377 p)

private theorem ec7940_4696_1_385 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_47 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_109) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_109 (ec7940_4696_1_47 p) (ec7940_4696_1_304 p) (ec7940_4696_1_377 p)

private theorem ec7940_4696_1_386 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_111 p)) ec7940_4696_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_47 p) (ec7940_4696_1_111 p))) (Nat.add ec7940_4696_1_210 ec7940_4696_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p (ec7940_4696_1_47 p) (ec7940_4696_1_111 p) ec7940_4696_1_210 ec7940_4696_1_203 (ec7940_4696_1_383 p)

private theorem ec7940_4696_1_387 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_106 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_103 (ec7940_4696_1_106 p) (ec7940_4696_1_301 p) (ec7940_4696_1_384 p)

private theorem ec7940_4696_1_388 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_106 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_103 (ec7940_4696_1_106 p) (ec7940_4696_1_301 p) (ec7940_4696_1_384 p)

private theorem ec7940_4696_1_389 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_103 (ec7940_4696_1_301 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_103 (ec7940_4696_1_106 p) (ec7940_4696_1_301 p) (ec7940_4696_1_384 p)

private theorem ec7940_4696_1_390 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_111 p) ec7940_4696_1_202 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) (Nat.add ec7940_4696_1_208 ec7940_4696_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_335 p (ec7940_4696_1_106 p) (ec7940_4696_1_111 p) ec7940_4696_1_208 ec7940_4696_1_202 (ec7940_4696_1_388 p)

private theorem ec7940_4696_1_391 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_57 p (ec7940_4696_1_47 p)) ec7940_4696_1_266 → @Eq Real (ec7940_4696_1_106 p) (ec7940_4696_1_57 p (ec7940_4696_1_47 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_207 ec7940_4696_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_106 p) (ec7940_4696_1_57 p (ec7940_4696_1_47 p)) ec7940_4696_1_207 ec7940_4696_1_266 (ec7940_4696_1_387 p)

private theorem ec7940_4696_1_392 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_95 (ec7940_4696_1_171 p) (ec7940_4696_1_296 p) (ec7940_4696_1_389 p)

private theorem ec7940_4696_1_393 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_95) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_95 (ec7940_4696_1_171 p) (ec7940_4696_1_296 p) (ec7940_4696_1_389 p)

private theorem ec7940_4696_1_394 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_95 (ec7940_4696_1_296 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_95 (ec7940_4696_1_171 p) (ec7940_4696_1_296 p) (ec7940_4696_1_389 p)

private theorem ec7940_4696_1_395 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_164 p) ec7940_4696_1_13)) (Nat.add ec7940_4696_1_211 ec7940_4696_1_234) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_382 p (ec7940_4696_1_347 p)

private theorem ec7940_4696_1_396 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_113 p) (ec7940_4696_1_57 p ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_374 p (ec7940_4696_1_330 p ec7940_4696_1_146 (ec7940_4696_1_113 p) (ec7940_4696_1_325 p) (ec7940_4696_1_348 p))

private theorem ec7940_4696_1_397 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_275 ec7940_4696_1_231) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_396 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4696_1_108 p) (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 1) (ec7940_4696_1_102 p) ((by decide +kernel))).1 (ec7940_4696_1_322 p))

private theorem ec7940_4696_1_398 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_111 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_91 (ec7940_4696_1_111 p) (ec7940_4696_1_286 p) (ec7940_4696_1_394 p)

private theorem ec7940_4696_1_399 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_111 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_91 (ec7940_4696_1_111 p) (ec7940_4696_1_286 p) (ec7940_4696_1_394 p)

private theorem ec7940_4696_1_400 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_91 (ec7940_4696_1_286 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_91 (ec7940_4696_1_111 p) (ec7940_4696_1_286 p) (ec7940_4696_1_394 p)

private theorem ec7940_4696_1_401 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) ec7940_4696_1_257 → @Eq Real (ec7940_4696_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_206 ec7940_4696_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) ec7940_4696_1_206 ec7940_4696_1_257 (ec7940_4696_1_392 p)

private theorem ec7940_4696_1_402 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_219 p) (ec7940_4696_1_201 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_229 ec7940_4696_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_219 p) (ec7940_4696_1_201 p) ec7940_4696_1_229 ec7940_4696_1_218 (ec7940_4696_1_333 p ec7940_4696_1_144 (ec7940_4696_1_219 p) (ec7940_4696_1_323 p) (ec7940_4696_1_349 p)) (ec7940_4696_1_366 p)

private theorem ec7940_4696_1_403 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_200 p) ec7940_4696_1_224 → @Eq Real (ec7940_4696_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_164 p) ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_270 ec7940_4696_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_164 p) ec7940_4696_1_13) (ec7940_4696_1_200 p) ec7940_4696_1_270 ec7940_4696_1_224 (ec7940_4696_1_395 p)

private theorem ec7940_4696_1_404 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_229 ec7940_4696_1_218) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_402 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4696_1_214 p) (ec7940_4696_1_196 p) (ec7940_4696_1_284 p))

private theorem ec7940_4696_1_405 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_86 (ec7940_4696_1_273 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_86 (ec7940_4696_1_140 p) (ec7940_4696_1_273 p) (ec7940_4696_1_400 p)

private theorem ec7940_4696_1_406 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_86 (ec7940_4696_1_140 p) (ec7940_4696_1_273 p) (ec7940_4696_1_400 p)

private theorem ec7940_4696_1_407 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_86) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_86 (ec7940_4696_1_140 p) (ec7940_4696_1_273 p) (ec7940_4696_1_400 p)

private theorem ec7940_4696_1_408 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_295) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_295 Bool.false (nat_lit 127) (ec7940_4696_1_397 p)

private theorem ec7940_4696_1_409 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_271) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_271 Bool.false (nat_lit 127) (ec7940_4696_1_404 p)

private theorem ec7940_4696_1_410 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_165 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_76 (ec7940_4696_1_165 p) (ec7940_4696_1_239 p) (ec7940_4696_1_405 p)

private theorem ec7940_4696_1_411 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_165 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_76 (ec7940_4696_1_165 p) (ec7940_4696_1_239 p) (ec7940_4696_1_405 p)

private theorem ec7940_4696_1_412 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_76 (ec7940_4696_1_239 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_76 (ec7940_4696_1_165 p) (ec7940_4696_1_239 p) (ec7940_4696_1_405 p)

private theorem ec7940_4696_1_413 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_131 p) ec7940_4696_1_174 → @Eq Real (ec7940_4696_1_131 p) (ec7940_4696_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_197 ec7940_4696_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (ec7940_4696_1_140 p) (ec7940_4696_1_131 p) ec7940_4696_1_197 ec7940_4696_1_174 (ec7940_4696_1_406 p)

private theorem ec7940_4696_1_414 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_69 ec7940_4696_1_12 (ec7940_4696_1_235 p) (ec7940_4696_1_412 p)

private theorem ec7940_4696_1_415 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) ec7940_4696_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_69 ec7940_4696_1_12 (ec7940_4696_1_235 p) (ec7940_4696_1_412 p)

private theorem ec7940_4696_1_416 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_69 (ec7940_4696_1_235 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_69 ec7940_4696_1_12 (ec7940_4696_1_235 p) (ec7940_4696_1_412 p)

private theorem ec7940_4696_1_417 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_171 p) ec7940_4696_1_204 → @Eq Real (ec7940_4696_1_165 p) (ec7940_4696_1_171 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_193 ec7940_4696_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_340 p (ec7940_4696_1_165 p) (ec7940_4696_1_171 p) ec7940_4696_1_193 ec7940_4696_1_204 (ec7940_4696_1_410 p)

private theorem ec7940_4696_1_418 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4696_1_12) (Nat.mul (nat_lit 256) ec7940_4696_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec7940_4696_1_332 p) ec7940_4696_1_12 ec7940_4696_1_184 (nat_lit 256) (ec7940_4696_1_415 p)

private theorem ec7940_4696_1_419 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_44 (ec7940_4696_1_199 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_44 ec7940_4696_1_110 (ec7940_4696_1_199 p) (ec7940_4696_1_416 p)

private theorem ec7940_4696_1_420 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) ec7940_4696_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_44 ec7940_4696_1_110 (ec7940_4696_1_199 p) (ec7940_4696_1_416 p)

private theorem ec7940_4696_1_421 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_44 ec7940_4696_1_110 (ec7940_4696_1_199 p) (ec7940_4696_1_416 p)

private theorem ec7940_4696_1_422 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_16 ec7940_4696_1_14 (ec7940_4696_1_172 p) (ec7940_4696_1_419 p)

private theorem ec7940_4696_1_423 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) ec7940_4696_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_16 ec7940_4696_1_14 (ec7940_4696_1_172 p) (ec7940_4696_1_419 p)

private theorem ec7940_4696_1_424 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_16 (ec7940_4696_1_172 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_16 ec7940_4696_1_14 (ec7940_4696_1_172 p) (ec7940_4696_1_419 p)

private theorem ec7940_4696_1_425 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4696_1_110)) (Nat.mul (nat_lit 594) ec7940_4696_1_182) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_338 p ec7940_4696_1_110 ec7940_4696_1_182 (nat_lit 594) (ec7940_4696_1_421 p)

private theorem ec7940_4696_1_426 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) ec7940_4696_1_14 ec7940_4696_1_176 → @Eq Real ec7940_4696_1_14 ec7940_4696_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_182 ec7940_4696_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p ec7940_4696_1_110 ec7940_4696_1_14 ec7940_4696_1_182 ec7940_4696_1_176 (ec7940_4696_1_421 p)

private theorem ec7940_4696_1_427 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_189 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_113 p) (ec7940_4696_1_125 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_277 ec7940_4696_1_221) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_368 p (ec7940_4696_1_362 p)

private theorem ec7940_4696_1_428 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (ec7940_4696_1_131 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 ec7940_4696_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p ec7940_4696_1_1 (ec7940_4696_1_131 p) ec7940_4696_1_75 (ec7940_4696_1_424 p)

private theorem ec7940_4696_1_429 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_131 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 ec7940_4696_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p ec7940_4696_1_1 (ec7940_4696_1_131 p) ec7940_4696_1_75 (ec7940_4696_1_424 p)

private theorem ec7940_4696_1_430 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) ec7940_4696_1_1 ec7940_4696_1_75 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_329 p ec7940_4696_1_1 (ec7940_4696_1_131 p) ec7940_4696_1_75 (ec7940_4696_1_424 p)

private theorem ec7940_4696_1_431 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_4696_1_14)) (Nat.mul (nat_lit 1) ec7940_4696_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_338 p ec7940_4696_1_14 ec7940_4696_1_177 (nat_lit 1) (ec7940_4696_1_422 p)

private theorem ec7940_4696_1_432 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4696_1_12) ec7940_4696_1_192 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4696_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_186 ec7940_4696_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4696_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4696_1_12) ec7940_4696_1_186 ec7940_4696_1_192 (ec7940_4696_1_425 p)

private theorem ec7940_4696_1_433 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_201 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_189 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_217 ec7940_4696_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_370 p (ec7940_4696_1_363 p)

private theorem ec7940_4696_1_434 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_217 ec7940_4696_1_220) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_433 p (ec7940_4696_1_194 p).1

private theorem ec7940_4696_1_435 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_4696_1_163 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_333 p (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18064)) (ec7940_4696_1_430 p)

private theorem ec7940_4696_1_436 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p)) ec7940_4696_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_4696_1_163 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_330 p (nat_lit 1) ec7940_4696_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18064)) (ec7940_4696_1_430 p)

private theorem ec7940_4696_1_437 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec7940_4696_1_12) ec7940_4696_1_183 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12)) (Nat.add ec7940_4696_1_180 ec7940_4696_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_336 p ec7940_4696_1_35 ec7940_4696_1_12 ec7940_4696_1_180 ec7940_4696_1_183 (ec7940_4696_1_431 p)

private theorem ec7940_4696_1_438 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_125 p) ec7940_4696_1_227 → @Eq Real (ec7940_4696_1_125 p) (ec7940_4696_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_175 ec7940_4696_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (ec7940_4696_1_131 p) (ec7940_4696_1_125 p) ec7940_4696_1_175 ec7940_4696_1_227 (ec7940_4696_1_429 p)

private theorem ec7940_4696_1_439 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_267) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_267 Bool.false (nat_lit 127) (ec7940_4696_1_434 p)

private theorem ec7940_4696_1_440 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) ec7940_4696_1_110 ec7940_4696_1_181 → @Eq Real ec7940_4696_1_110 ec7940_4696_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_170 ec7940_4696_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p ec7940_4696_1_27 ec7940_4696_1_110 ec7940_4696_1_170 ec7940_4696_1_181 (ec7940_4696_1_435 p)

private theorem ec7940_4696_1_441 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p) (ec7940_4696_1_47 p)) (Nat.add ec7940_4696_1_222 ec7940_4696_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_359 p (ec7940_4696_1_385 p)

private theorem ec7940_4696_1_442 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add (nat_lit 0) ec7940_4696_1_169) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_341 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec7940_4696_1_27 (nat_lit 0) ec7940_4696_1_169 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4696_1_332 p)) (ec7940_4696_1_436 p)

private theorem ec7940_4696_1_443 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add (nat_lit 0) ec7940_4696_1_169) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_442 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec7940_4696_1_444 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_200 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_164 p) ec7940_4696_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_270 ec7940_4696_1_224) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_403 p (ec7940_4696_1_354 p)

private theorem ec7940_4696_1_445 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 849)) ec7940_4696_1_173) Bool.true :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_173 Bool.true (nat_lit 849) (ec7940_4696_1_443 p)

private theorem ec7940_4696_1_446 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_164 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec7940_4696_1_148 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_216 ec7940_4696_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_381 p (ec7940_4696_1_379 p)

private theorem ec7940_4696_1_447 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_216 ec7940_4696_1_212) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_446 p (ec7940_4696_1_149 p).1

private theorem ec7940_4696_1_448 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_264) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_264 Bool.false (nat_lit 127) (ec7940_4696_1_447 p)

private theorem ec7940_4696_1_449 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_268 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_265 ec7940_4696_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_265 ec7940_4696_1_268 Bool.false Bool.false (ec7940_4696_1_448 p)

private theorem ec7940_4696_1_450 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_125 p) (ec7940_4696_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_175 ec7940_4696_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_438 p (ec7940_4696_1_330 p ec7940_4696_1_141 (ec7940_4696_1_125 p) (ec7940_4696_1_321 p) (ec7940_4696_1_350 p))

private theorem ec7940_4696_1_451 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_175 ec7940_4696_1_227) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_450 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4696_1_122 p) (ec7940_4696_1_126 p) (ec7940_4696_1_93 p))

private theorem ec7940_4696_1_452 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_261) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_261 Bool.false (nat_lit 127) (ec7940_4696_1_451 p)

private theorem ec7940_4696_1_453 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_263 ec7940_4696_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_263 ec7940_4696_1_300 Bool.false Bool.false (ec7940_4696_1_452 p)

private theorem ec7940_4696_1_454 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_148 p) (ec7940_4696_1_165 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_215 ec7940_4696_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_376 p (ec7940_4696_1_411 p)

private theorem ec7940_4696_1_455 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_215 ec7940_4696_1_191) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_454 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4696_1_145 p) (ec7940_4696_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_4696_1_20 p) (ec7940_4696_1_122 p) (ec7940_4696_1_126 p) (ec7940_4696_1_145 p) (ec7940_4696_1_151 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4696_1_145 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4696_1_151 p)) (ec7940_4696_1_93 p)))

private theorem ec7940_4696_1_456 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_47 p) (ec7940_4696_1_111 p))) (Nat.add ec7940_4696_1_210 ec7940_4696_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_386 p (ec7940_4696_1_398 p)

private theorem ec7940_4696_1_457 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_259) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_259 Bool.false (nat_lit 127) (ec7940_4696_1_455 p)

private theorem ec7940_4696_1_458 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (ec7940_4696_1_140 p) ec7940_4696_1_198 → @Eq Real (ec7940_4696_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_47 p) (ec7940_4696_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_258 ec7940_4696_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_47 p) (ec7940_4696_1_111 p)) (ec7940_4696_1_140 p) ec7940_4696_1_258 ec7940_4696_1_198 (ec7940_4696_1_456 p)

private theorem ec7940_4696_1_459 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) (Nat.add ec7940_4696_1_208 ec7940_4696_1_202) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_390 p (ec7940_4696_1_399 p)

private theorem ec7940_4696_1_460 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_165 p) (ec7940_4696_1_171 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_193 ec7940_4696_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_417 p (ec7940_4696_1_393 p)

private theorem ec7940_4696_1_461 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_193 ec7940_4696_1_204) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_460 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4696_1_151 p) (ec7940_4696_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_4696_1_92 p) (ec7940_4696_1_94 p) (ec7940_4696_1_107 p) (ec7940_4696_1_151 p) (ec7940_4696_1_168 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_4696_1_117 p (ec7940_4696_1_94 p)) (ec7940_4696_1_151 p) (ec7940_4696_1_187 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4696_1_92 p) (ec7940_4696_1_94 p) (ec7940_4696_1_129 p) (ec7940_4696_1_128 p) (ec7940_4696_1_187 p) (ec7940_4696_1_29 p (ec7940_4696_1_24 p) (ec7940_4696_1_98 p) (ec7940_4696_1_96 p) (ec7940_4696_1_129 p) (ec7940_4696_1_37 p) (ec7940_4696_1_28 p) (ec7940_4696_1_80 p (ec7940_4696_1_96 p) (ec7940_4696_1_96 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4696_1_96 p)))) (ec7940_4696_1_97 p) (ec7940_4696_1_36 p (ec7940_4696_1_96 p) (ec7940_4696_1_128 p) (ec7940_4696_1_157 p) (ec7940_4696_1_240 p))) (ec7940_4696_1_29 p (ec7940_4696_1_126 p) (ec7940_4696_1_98 p) (ec7940_4696_1_157 p) (ec7940_4696_1_187 p) (ec7940_4696_1_37 p) (ec7940_4696_1_293 p) (ec7940_4696_1_80 p (ec7940_4696_1_157 p) (ec7940_4696_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec7940_4696_1_157 p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4696_1_168 p)) (ec7940_4696_1_59 p)))

private theorem ec7940_4696_1_462 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_255) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_255 Bool.false (nat_lit 127) (ec7940_4696_1_461 p)

private theorem ec7940_4696_1_463 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_256 ec7940_4696_1_297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_256 ec7940_4696_1_297 Bool.false Bool.false (ec7940_4696_1_462 p)

private theorem ec7940_4696_1_464 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_106 p) (ec7940_4696_1_57 p (ec7940_4696_1_47 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_207 ec7940_4696_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_391 p (ec7940_4696_1_441 p)

private theorem ec7940_4696_1_465 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_131 p) (ec7940_4696_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_197 ec7940_4696_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_413 p (ec7940_4696_1_428 p)

private theorem ec7940_4696_1_466 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_207 ec7940_4696_1_266) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_464 p ((ec7940_4696_1_82 p).2.2.2.2.2.2.2.2.2.2.1 (ec7940_4696_1_345 p))

private theorem ec7940_4696_1_467 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_197 ec7940_4696_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_465 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec7940_4696_1_126 p) (ec7940_4696_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec7940_4696_1_24 p) (ec7940_4696_1_94 p) (ec7940_4696_1_107 p) (ec7940_4696_1_126 p) (ec7940_4696_1_136 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec7940_4696_1_84 p (ec7940_4696_1_94 p)) (ec7940_4696_1_126 p) (ec7940_4696_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec7940_4696_1_24 p) (ec7940_4696_1_94 p) (ec7940_4696_1_96 p) (ec7940_4696_1_128 p) (ec7940_4696_1_157 p) (ec7940_4696_1_28 p) (ec7940_4696_1_97 p) (ec7940_4696_1_240 p)) (ec7940_4696_1_293 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec7940_4696_1_136 p)) (ec7940_4696_1_59 p)))

private theorem ec7940_4696_1_468 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_242) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_242 Bool.false (nat_lit 127) (ec7940_4696_1_467 p)

private theorem ec7940_4696_1_469 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_285) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_285 Bool.false (nat_lit 127) (ec7940_4696_1_466 p)

private theorem ec7940_4696_1_470 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12)) (Nat.add ec7940_4696_1_180 ec7940_4696_1_183) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_437 p (ec7940_4696_1_414 p)

private theorem ec7940_4696_1_471 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4696_1_14 ec7940_4696_1_110 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_182 ec7940_4696_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_426 p (ec7940_4696_1_423 p)

private theorem ec7940_4696_1_472 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_182 ec7940_4696_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_471 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec7940_4696_1_473 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_4696_1_110) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_186 ec7940_4696_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_432 p (ec7940_4696_1_418 p)

private theorem ec7940_4696_1_474 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_186 ec7940_4696_1_192) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_473 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec7940_4696_1_475 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_287 ec7940_4696_1_294) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_287 ec7940_4696_1_294 Bool.false Bool.false (ec7940_4696_1_469 p)

private theorem ec7940_4696_1_476 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_305 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_245 ec7940_4696_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_245 ec7940_4696_1_305 Bool.false Bool.false (ec7940_4696_1_468 p)

private theorem ec7940_4696_1_477 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4696_1_238) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_238 Bool.false (nat_lit 255) (ec7940_4696_1_472 p)

private theorem ec7940_4696_1_478 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec7940_4696_1_332 p) ec7940_4696_1_13 ec7940_4696_1_233 → @Eq Real ec7940_4696_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_339 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) ec7940_4696_1_13 ec7940_4696_1_243 ec7940_4696_1_233 (ec7940_4696_1_470 p)

private theorem ec7940_4696_1_479 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_246 ec7940_4696_1_262) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_246 ec7940_4696_1_262 Bool.false Bool.false (ec7940_4696_1_474 p)

private theorem ec7940_4696_1_480 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4696_1_110 ec7940_4696_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_170 ec7940_4696_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_440 p (ec7940_4696_1_420 p)

private theorem ec7940_4696_1_481 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_170 ec7940_4696_1_181) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_480 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec7940_4696_1_110 ec7940_4696_1_27 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

private theorem ec7940_4696_1_482 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 849)) ec7940_4696_1_236) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_236 Bool.false (nat_lit 849) (ec7940_4696_1_481 p)

private theorem ec7940_4696_1_483 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real ec7940_4696_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_4696_1_35 ec7940_4696_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_478 p (ec7940_4696_1_330 p ec7940_4696_1_153 ec7940_4696_1_13 (ec7940_4696_1_327 p) (ec7940_4696_1_331 p))

private theorem ec7940_4696_1_484 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_243 ec7940_4696_1_233) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_483 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec7940_4696_1_485 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_272 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_237 ec7940_4696_1_272) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_237 ec7940_4696_1_272 Bool.false Bool.false (ec7940_4696_1_482 p)

private theorem ec7940_4696_1_486 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 255)) ec7940_4696_1_282) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_282 Bool.false (nat_lit 255) (ec7940_4696_1_484 p)

private theorem ec7940_4696_1_487 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_283 ec7940_4696_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_283 ec7940_4696_1_241 Bool.false Bool.false (ec7940_4696_1_486 p)

private theorem ec7940_4696_1_488 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_171 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_106 p) (ec7940_4696_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_206 ec7940_4696_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_401 p (ec7940_4696_1_459 p)

private theorem ec7940_4696_1_489 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (ec7940_4696_1_140 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_47 p) (ec7940_4696_1_111 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_258 ec7940_4696_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_458 p (ec7940_4696_1_407 p)

private theorem ec7940_4696_1_490 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_265 ec7940_4696_1_268) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_449 p (ec7940_4696_1_439 p)

private theorem ec7940_4696_1_491 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_206 ec7940_4696_1_257) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_488 p ((ec7940_4696_1_147 p).2.2.2.2.2.2.2.2.2.2.1 ((ec7940_4696_1_147 p).1 (ec7940_4696_1_345 p) (ec7940_4696_1_346 p)))

private theorem ec7940_4696_1_492 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_258 ec7940_4696_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_489 p ((ec7940_4696_1_124 p).2.2.2.2.2.2.2.2.2.2.1 ((ec7940_4696_1_124 p).1 (ec7940_4696_1_324 p) (ec7940_4696_1_346 p)))

private theorem ec7940_4696_1_493 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_308 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_299 ec7940_4696_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_299 ec7940_4696_1_308 Bool.false Bool.false (ec7940_4696_1_490 p)

private theorem ec7940_4696_1_494 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_279) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_279 Bool.false (nat_lit 127) (ec7940_4696_1_491 p)

private theorem ec7940_4696_1_495 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.mul (Nat.succ (nat_lit 127)) ec7940_4696_1_278) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_337 p ec7940_4696_1_278 Bool.false (nat_lit 127) (ec7940_4696_1_492 p)

private theorem ec7940_4696_1_496 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_290 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_281 ec7940_4696_1_290) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_281 ec7940_4696_1_290 Bool.false Bool.false (ec7940_4696_1_494 p)

private theorem ec7940_4696_1_497 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_280 ec7940_4696_1_307) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_280 ec7940_4696_1_307 Bool.false Bool.false (ec7940_4696_1_495 p)

private theorem ec7940_4696_1_498 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_256 ec7940_4696_1_297) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_463 p (ec7940_4696_1_408 p)

private theorem ec7940_4696_1_499 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_237 ec7940_4696_1_272) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_485 p (ec7940_4696_1_409 p)

private theorem ec7940_4696_1_500 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_246 ec7940_4696_1_262) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_479 p (ec7940_4696_1_457 p)

private theorem ec7940_4696_1_501 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_312 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_292 ec7940_4696_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_292 ec7940_4696_1_312 Bool.false Bool.false (ec7940_4696_1_500 p)

private theorem ec7940_4696_1_502 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_283 ec7940_4696_1_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_487 p (ec7940_4696_1_477 p)

private theorem ec7940_4696_1_503 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_245 ec7940_4696_1_305) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_476 p (ec7940_4696_1_498 p)

private theorem ec7940_4696_1_504 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_263 ec7940_4696_1_300) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_453 p (ec7940_4696_1_502 p)

private theorem ec7940_4696_1_505 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_299 ec7940_4696_1_308) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_493 p (ec7940_4696_1_504 p)

private theorem ec7940_4696_1_506 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_292 ec7940_4696_1_312) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_501 p (ec7940_4696_1_503 p)

private theorem ec7940_4696_1_507 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) ec7940_4696_1_326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec7940_4696_1_332 p) (Nat.add ec7940_4696_1_318 ec7940_4696_1_326) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_334 p ec7940_4696_1_318 ec7940_4696_1_326 Bool.false Bool.false (ec7940_4696_1_506 p)

private theorem ec7940_4696_1_508 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p)) → @LT.lt Real Real.instLT (ec7940_4696_1_190 p) (ec7940_4696_1_213 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec7940_4696_1_213 p) (ec7940_4696_1_190 p) h

private theorem ec7940_4696_1_509 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_185 p) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_4696_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_4696_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_4696_1_196 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_194 p).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_214 p) (ec7940_4696_1_196 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_195 p) (ec7940_4696_1_214 p) (ec7940_4696_1_46 (ec7940_4696_1_244 p) ec7940_4696_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_195 p) (nat_lit 0) ec7940_4696_1_41 (ec7940_4696_1_251 p) (ec7940_4696_1_313 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec7940_4696_1_269 p Bool.false Bool.false (ec7940_4696_1_260 p Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_4696_1_249 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_152 p) (nat_lit 0) ec7940_4696_1_70 (ec7940_4696_1_252 p) (ec7940_4696_1_303 p) ((ec7940_4696_1_150 p).2.2.1 ((ec7940_4696_1_138 p).2.2.2.2.1 (ec7940_4696_1_11 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec7940_4696_1_116 p)).1)))) (ec7940_4696_1_343 p))) (ec7940_4696_1_508 p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec7940_4696_1_214 p) (ec7940_4696_1_196 p) (ec7940_4696_1_284 p))))

private theorem ec7940_4696_1_510 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec7940_4696_1_145 p)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p))) ↦ (ec7940_4696_1_150 p).1 ((ec7940_4696_1_138 p).1 (ec7940_4696_1_322 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec7940_4696_1_122 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_4696_1_122 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec7940_4696_1_185 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec7940_4696_1_179 p).1 (ec7940_4696_1_46 (ec7940_4696_1_143 p) (Nat.add ec7940_4696_1_81 ec7940_4696_1_99) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_108 p) (nat_lit 0) ec7940_4696_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec7940_4696_1_155 p)) (ec7940_4696_1_156 p ec7940_4696_1_5 (ec7940_4696_1_108 p) (ec7940_4696_1_72 p) (ec7940_4696_1_158 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec7940_4696_1_155 p) ec7940_4696_1_81 ec7940_4696_1_99 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec7940_4696_1_155 p) ec7940_4696_1_60 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec7940_4696_1_155 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_20 p) (nat_lit 0) ec7940_4696_1_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec7940_4696_1_155 p)) (ec7940_4696_1_159 p (nat_lit 1) (ec7940_4696_1_20 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4696_1_253 p)) (ec7940_4696_1_11 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec7940_4696_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec7940_4696_1_20 p)) (ec7940_4696_1_108 p) ec7940_4696_1_64 ec7940_4696_1_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec7940_4696_1_155 p) (ec7940_4696_1_20 p) ec7940_4696_1_41 (nat_lit 10) (ec7940_4696_1_156 p (nat_lit 1) (ec7940_4696_1_20 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec7940_4696_1_253 p))) (ec7940_4696_1_159 p ec7940_4696_1_5 (ec7940_4696_1_108 p) (ec7940_4696_1_72 p) (ec7940_4696_1_158 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec7940_4696_1_108 p) (ec7940_4696_1_20 p) Bool.false (nat_lit 10) (nat_lit 0) (ec7940_4696_1_102 p)))))) (ec7940_4696_1_509 p h))))

private theorem ec7940_4696_1_511 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p)) → False :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (h : Not (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 18064) ec7940_4696_1_163 (ec7940_4696_1_328 p) (Nat.add ec7940_4696_1_342 ec7940_4696_1_344) (ec7940_4696_1_334 p ec7940_4696_1_342 ec7940_4696_1_344 Bool.true Bool.false (ec7940_4696_1_334 p ec7940_4696_1_311 ec7940_4696_1_319 Bool.true Bool.false (ec7940_4696_1_334 p ec7940_4696_1_288 ec7940_4696_1_298 Bool.true Bool.false (ec7940_4696_1_334 p ec7940_4696_1_276 ec7940_4696_1_178 Bool.true Bool.true (ec7940_4696_1_337 p ec7940_4696_1_274 Bool.true (nat_lit 127) (ec7940_4696_1_380 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec7940_4696_1_195 p) (ec7940_4696_1_214 p) (ec7940_4696_1_508 p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec7940_4696_1_23 (ec7940_4696_1_244 p) ec7940_4696_1_139 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_195 p) (nat_lit 0) ec7940_4696_1_41 (ec7940_4696_1_251 p) (ec7940_4696_1_313 p) (nat_lit 0) ((by decide +kernel)) (ec7940_4696_1_269 p Bool.true Bool.false (ec7940_4696_1_260 p Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec7940_4696_1_249 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec7940_4696_1_152 p) (nat_lit 0) ec7940_4696_1_70 (ec7940_4696_1_252 p) (ec7940_4696_1_303 p) (ec7940_4696_1_510 p h))) (ec7940_4696_1_343 p)))))) (ec7940_4696_1_445 p)) (ec7940_4696_1_499 p)) (ec7940_4696_1_505 p)) (ec7940_4696_1_507 p (ec7940_4696_1_334 p ec7940_4696_1_309 ec7940_4696_1_316 Bool.false Bool.false (ec7940_4696_1_475 p (ec7940_4696_1_337 p ec7940_4696_1_291 Bool.false (nat_lit 127) (ec7940_4696_1_427 p ((ec7940_4696_1_179 p).2.2.2.2.2.1 (ec7940_4696_1_509 p h))))) (ec7940_4696_1_497 p (ec7940_4696_1_496 p (ec7940_4696_1_337 p ec7940_4696_1_289 Bool.false (nat_lit 127) (ec7940_4696_1_444 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec7940_4696_1_195 p) (ec7940_4696_1_152 p) Bool.false (nat_lit 10) (nat_lit 1) (ec7940_4696_1_188 p) ((by decide +kernel))).1 (ec7940_4696_1_510 p h))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Formula theorem from the template theorem. -/
theorem of_template
    (template : ∀ {C : Type} [Fintype C] [DecidableEq C] {t : C → ℝ} {a b : ℝ}
      {B m k : ℕ},
      0 < m → 0 < B → k = 4 * m * B → 0 < a → a ≤ b →
      (∀ i j, t i - t j < 2 * (m : ℝ) * B * b) →
      HasTemplate.{0, 0} t B a b m k) :
    FormulaThm := by
  intro p C _ _ t cells span
  apply solve_q846 { p with C, t, cells, span }
  change HasTemplate t p.B p.a p.b p.m p.k
  apply template
  · exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) fun (h : Not (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500)
    (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0)) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat
    (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1)
    (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe
    (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat
    (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8)
    (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat
    (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))))) ((by decide +kernel))))
  · exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) fun (h : Not (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
    (nat_lit 0)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP
    (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) h))))
    ((by decide +kernel))))
  · rfl
  · exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (Nat.mul (Nat.succ (nat_lit 3)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP
    (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))
    ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))
    (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul
    (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1)
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (@OfNat.ofNat Nat (nat_lit 500) (instOfNatNat (nat_lit 500)))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 20))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 0)) (Nat.add (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))).1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))
    (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004)
    (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1)
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale
    (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004)
    (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).2.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat
    (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real
    (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))
    (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4)
    (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR
    (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@OfNat.ofNat Real
    (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))).2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true
    (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9))
    (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (nat_lit 1)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))) (Nat.mul (Nat.succ (nat_lit 9)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))))) (Nat.add (Nat.mul (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)))
    (nat_lit 1))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)))) Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.mul (Nat.succ (nat_lit 999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat
    (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (Nat.mul (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 1000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full
    (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat
    (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat
    (nat_lit 1000000))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.lower p).1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (Nat.mul (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real
    (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat
    (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))))) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))))) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (by infer_instance))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p))) (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))))) h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (Nat.mul (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (nat_lit 1)) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast
    (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) Bool.false (nat_lit 4) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat
    (nat_lit 4)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)) Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))))))) ((by decide +kernel))))
  · exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec7940_4696_1_213 p) (ec7940_4696_1_190 p)) (ec7940_4696_1_511 p)))
  · intro i j
    refine (span _ _).trans_lt ?_
    exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec7940_4806_1_106 p) (ec7940_4806_1_227 p)) (ec7940_4806_1_509_q846 p)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Slope
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {α R : Type*} [Ring R]

namespace Series

variable {ι : Type*} [AddCommMonoid ι]

variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}

theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)

theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _

variable [SetLike.GradedMonoid G]

theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)

theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)

theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg

theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg

/-- If `f` has grade 0 and constant coefficient 1, so does its inverse. -/
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s

theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList

end Series

variable {C : Type*}

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'

theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : Mat}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)

variable [Fintype C] [DecidableEq C]

instance instGradedMonoidNatMatrixAddSubgroupSlope (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, ite_eq_right hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))

theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim

theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)

theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  ext s i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact ite_eq_left (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)

theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]

theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)

theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..

theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])

theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]

private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩

theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s

theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s

theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)

theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Cancellation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Window cancellation

The cancellation theorem for a speed window, in an explicit form used to build a formula.

Here is the calculation in symbols. Write `E = F S` for the two-factor factorization of the
polarized exponential, at threshold `u`. Take the derivative for insertion of a slot at a
letter with matrix `L`. Assuming the letter matrices commute, we have

```
  F⁻¹ F' + S' S⁻¹ = F⁻¹ E' S⁻¹ = S L S⁻¹ = F⁻¹ L F.
```

The two summands have fast and slow slope support respectively, **counting** the extra slot.
Thus `X := F⁻¹ F'` is the fast projection of `S L S⁻¹`. The slow blocks of `L` make no
contribution because both `S` and `S⁻¹` have slow slope support. Now differentiate
`F_a W = F_b`, where `W` is the window on `[a,b)`:

```
  W' = W X_b - X_a W.
```

This expresses `W'` just using the blocks of `L` of displacement `≥ a`.
An analogous formula just uses the blocks of displacement `< b`.

This simplification of the cancellation argument has a further payoff. Since the fast
formula is *explicit* in the projected matrix of the marked slot, we can construct the
correction circuit already syntactically suitable for peeling; no need for a separate
cancellation argument there.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)

theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..

theorem window_eq_slow :
    window t a b T = slowFactor t a T * slow t b T := rfl

theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]

theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]

theorem window_mul_slowFactor :
    window t a b T * slowFactor t b T = slowFactor t a T := by
  rw [window_eq_slow, mul_assoc, slow_mul_slowFactor, mul_one]

theorem slow_mul_window :
    slow t a T * window t a b T = slow t b T := by
  rw [window_eq_slow, ← mul_assoc, slow_mul_slowFactor, one_mul]

theorem X_apply (L : Mat) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl

theorem Y_apply (L : Mat) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl

variable {u a b}

theorem X_mask (h : a ≤ u) (L : Mat) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h

theorem Y_mask (h : u ≤ b) (L : Mat) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)

variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc

/-- `X = F⁻¹ F'` and `Y = S' S⁻¹` for the marked slot. -/
theorem insertion :
    X t u T (T x) = fast t u T * D x (fastFactor t u T) ∧
    Y t u T (T x) = D x (slowFactor t u T) * slow t u T := by
  have hf : OnSide .fast t u 1 (fast t u T * D x (fastFactor t u T)) :=
    (onSide_fast t u T).mul_left ((onSide_fastFactor t u T).derivative x)
  have hs : OnSide .slow t u 1 (D x (slowFactor t u T) * slow t u T) :=
    ((onSide_slowFactor t u T).derivative x).mul_right (onSide_slow t u T)
  have h : fast t u T * D x (expo T) * slow t u T =
      fast t u T * D x (fastFactor t u T) + D x (slowFactor t u T) * slow t u T := by
    rw [factorization t u, D_mul, mul_add, add_mul, ← mul_assoc _ (fastFactor t u T),
      fast_mul_fastFactor, one_mul, mul_assoc, mul_assoc, slowFactor_mul_slow, mul_one]
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, h, map_add, hf.cut_eq,
      hs.cut_fast, add_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, h, map_add,
      hf.cut_slow, hs.cut_eq, zero_add]

theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(insertion t b hc x).1, (insertion t a hc x).1, ← mul_assoc, window_mul_fast,
    ← fastFactor_mul_window t a b T, D_mul, mul_add, ← mul_assoc, ← mul_assoc,
    fast_mul_fastFactor, one_mul, add_sub_cancel_left]

theorem D_window_slow :
    D x (window t a b T) =
      Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x) := by
  rw [(insertion t a hc x).2, (insertion t b hc x).2, mul_assoc, slow_mul_window,
    ← window_mul_slowFactor t a b T, D_mul, add_mul, mul_assoc, mul_assoc,
    slowFactor_mul_slow, mul_one, add_sub_cancel_right]

/-- Inserting a slot into a window coefficient is additive in that letter matrix. -/
theorem window_multilinear (s : Multiset α) :
    ∃ h : Mat →+ Mat, ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : Mat →+ Ser :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩

variable {a b}

/-- The projection-based formula used in the correction template is correct. -/
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Credit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Suppose a color `low` splits into `lo + mid + hi` as in `WindowTest`: the middle piece
gives one credit; each side piece gives `m` credits after one of the above projections.
If at least `m` slots of a window coefficient are low, the coefficient has full (`m`)
credit. Indeed, expand those slots by multilinearity. If some side piece occurs we
get full credit by the special credit gain. Otherwise we get one credit per mid.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/-! ## Changing alphabet -/

section

variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)

theorem pull_cut (side : Side) (n : ℕ) (f : Ser) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  ext; simp [coeff_cut, coeff_pull]

include hc

theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]

theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]

theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]

theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]

end

/-! ## Path credits -/

variable {p : Pot C R} {c : Multiset α →+ ℕ}

theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x

theorem scored_cut {f : Ser} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)

variable (he : Scored p c 0 (expo T))
include he

private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩

theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s

theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s

theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)

theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he

theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)

variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab

/-- Credit gain for one slot, using either of the two masks. -/
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))

private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]

end

/-! ## Application in a window test -/

variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)

/-- A window coefficient gets full credit if there are at least `m` low slots for the
chosen chunk. -/
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  -- Change alphabet.
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)

include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Span
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. Our goal is an integral linear combination (with bounded coefficients)
of correction terms, representing the bit modulo a subgroup of errors (tagged + slow) for
every test. We work throughout with the predicate that such a representation exists. This
avoids any large explicit sums; it is easy to give bounds for the magnitudes of coefficients
during recursive expansions.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`).
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

namespace Series

variable {α R : Type*} [Ring R]

theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]

end Series

namespace Problem

variable {C : Type u} (q : Problem C)

theorem k_eq : q.k = 2 * q.d := q.hk'

variable [Fintype C] [DecidableEq C]

variable {q}
variable {f g : q.Family} {n : ℕ}

theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)

theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩

theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]

theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩

theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]

theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)

theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)

theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-! ## Slot assignments -/

section

variable {B : ℕ}

variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)

private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]

private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]

private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]

private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]

end

variable (q)

omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]

omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]

private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]

private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  · -- Correction case. We can mark a pad, and low cost is at most d - m.
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  · -- Kept terms have many lows for every chunk, so have full credit.
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))

private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h

private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  · -- Enough window slots for all the assignments.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · -- Too many slots above speed b, so this term vanishes.
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _

/-! ## Representability of the fast coefficients -/

/-- Split slots in the identity `U_a = W * U_b` (`U` denotes `fast`).
Assign `i` to the window, `j` to `U_b`, with `n` more slots. -/
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Fast coefficients of relevant degrees can be represented by the correction terms,
with or without a trailing bit. -/
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost

end Problem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Template
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_deg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.charge_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job.comap_letter _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The bit identity and correction template

We derive the bit identity using a Pascal recurrence in place of explicit coefficients.
Writing `M` for the idempotent bit matrix, `D` for insertion of a bit slot,
`E` for the polarized exponential and `U` for the inverse fast factor at speed `a`,
set

```
  H(i,j) = [(D^j U) E]_i          f(i,j) = H(i,j) M
```

where `[_]_i` takes the coefficient at `i` bit slots. As `D E = E M`, we have

```
  H(i+1,j) = H(i,j+1) + f(i,j)
  f(i+1,j) = f(i,j+1) + f(i,j).
```

Using the second identity:

* Expand `M = f(0,0)` up to the diagonal `i+j=2k-1`.
* If `j ≥ k`, expand `f(i,j)` going down in `i`, to the axis `i=0`, staying in
  `j ≥ k` and `i+j < 2k`. On this axis `f(0,j) = [U]_j M`.
* Similarly if `i ≥ k` expand to the axis `j=0`. Now

```
  f(i,0) = H(i,0) - [U]_i (1-M)
```

since `H(i,j)(1-M)` is constant on diagonals, by the first recurrence. And
`H(i,0) = [U E]_i` is a slow coefficient.

This expresses `M` using only slow coefficients and the terms `[U]_i`, `[U]_i M` for
`k ≤ i < 2k`. Applying the spanning results gives the desired correction template.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

variable {C : Type u} [Fintype C] [DecidableEq C]

namespace Problem

noncomputable section

variable (q : Problem C)

private theorem bit_idem : q.bit * q.bit = q.bit :=
  funext fun x => x.data.idem

private theorem H_step (i j : ℕ) :
    q.H (i + 1) j = q.H i (j + 1) + q.f i j := by
  funext x
  rw [H, Multiset.replicate_succ, ← coeff_D, D_mul, D_expo x.comm, ← mul_assoc, map_add,
      coeff_mul_const, Pi.add_apply, H, Function.iterate_succ_apply']
  rfl

private theorem f_step (i j : ℕ) :
    q.f (i + 1) j = q.f i (j + 1) + q.f i j := by
  rw [f, H_step, add_mul, f, mul_assoc, bit_idem]
  rfl

private theorem H_diagonal (i j : ℕ) :
    q.H i j * (1 - q.bit) = q.H 0 (i + j) * (1 - q.bit) := by
  induction i generalizing j with
  | zero => rw [zero_add]
  | succ i ih =>
    rw [H_step, add_mul, ih, Nat.add_right_comm, Nat.add_assoc, f, mul_assoc,
        mul_sub q.bit 1, mul_one, bit_idem, sub_self, mul_zero, add_zero]

private theorem f_axis (i : ℕ) : q.f i 0 = q.H i 0 - (q.H 0 i - q.f 0 i) := by
  have e := q.H_diagonal i 0
  rw [Nat.add_zero, mul_sub, mul_one, mul_sub, mul_one] at e
  rw [f, f, ← e, sub_sub_cancel]

private theorem H_zero (j : ℕ) (x : q.Test) :
    q.H 0 j x = coeff (Multiset.replicate j .bit) (fast q.t q.a x.T) := by
  simp [H, coeff_empty_iterate_D]

private theorem good_f_zero (j : ℕ) (hj : q.k ≤ j) (h : j < 2 * q.k) :
    q.Good (3 * q.k) (q.f 0 j) := by
  apply (q.good_fast true j hj h).congr
  intro x
  rw [f, Pi.mul_apply, H_zero]
  rfl

private theorem good_slow (i n : ℕ) (hi : q.k ≤ i) (h : i < 2 * q.k) :
    q.Good n (q.H i 0) := by
  apply good_of_err
  intro x
  apply AddSubgroup.mem_sup_right
  constructor
  · apply x.p.mono h.le le_rfl
    have hs := scored_slowFactor q.t q.a (test_scored x.data) (Multiset.replicate i .bit)
    change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ x.p.grade i 0
    simpa [pathGrade] using hs
  · have hs : q.H i 0 x ∈ slope .slow q.t q.a i := by
      change coeff (Multiset.replicate i .bit) (slowFactor q.t q.a x.T) ∈ _
      simpa using onSide_slowFactor q.t q.a x.T (Multiset.replicate i .bit)
    intro u v huv
    left
    have hlt : q.t u - q.t v < (i : ℝ) * q.a :=
      allows_of_mem_slope hs (q.hk.trans_le hi).ne' huv
    exact hlt.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) q.ha.le)

private theorem good_f_right (i j : ℕ) (hj : q.k ≤ j) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + i) (q.f i j) := by
  induction i generalizing j with
  | zero => exact good_f_zero q j hj (by omega)
  | succ i ih =>
    rw [f_step]
    exact (ih (j + 1) (by omega) (by omega)).add (ih j hj (by omega))

private theorem good_f_left (i j : ℕ) (hi : q.k ≤ i) (h : i + j < 2 * q.k) :
    q.Good (3 * q.k + 2 + j) (q.f i j) := by
  induction j generalizing i with
  | zero =>
    rw [f_axis, Nat.add_zero]
    rw [Nat.add_zero] at h
    exact (good_slow q i (3 * q.k + 1) hi h).sub
      (((q.good_fast false i hi h).congr (g := q.H 0 i) (by
        intro x; simp [H_zero, tailBit])).sub (good_f_zero q i hi h))
  | succ j ih =>
    rw [eq_sub_of_add_eq (f_step q i j).symm]
    exact (ih (i + 1) (by omega) (by omega)).sub (ih i hi (by omega))

private theorem good_f (i j n : ℕ) (h : i + j + n + 1 = 2 * q.k) :
    q.Good (6 * q.k + n) (q.f i j) := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : q.k ≤ i
    · exact (good_f_left q i j hi (by omega)).mono (by omega)
    · exact (good_f_right q i j (by omega) (by omega)).mono (by omega)
  | succ n ih =>
    rw [eq_sub_of_add_eq' (f_step q i j).symm]
    exact (ih (i + 1) j (by omega)).sub (ih i (j + 1) (by omega))

private theorem good_bit : q.Good (12 * q.k) q.bit := by
  have := q.hk
  apply ((good_f q 0 0 (2 * q.k - 1) (by omega)).mono (n' := 12 * q.k) (by omega)).congr
  intro x
  simp [f, H_zero]

private theorem to_template (hcard : q.terms.card ≤ (2 * q.k + 1) ^ (2 * q.B + 4)) :
    HasTemplate.{u, v} q.t q.B q.a q.b q.m q.k := by
  obtain ⟨c, hc, herr⟩ := good_bit.{u, v} q
  refine ⟨q.terms, c, hcard, fun e => (q.mem_terms e).mp, hc, ?_⟩
  intro R _ T p test
  let x : q.Test := ⟨R, T, p, test⟩
  obtain ⟨z, hz, y, hy, heq⟩ := AddSubgroup.mem_sup.mp (herr x)
  refine ⟨z, hz, y, hy.1, heq.symm, ?_⟩
  intro i j hij
  have := q.hk
  have h := allows_of_mem_slope hy.2 (by omega) hij
  simpa [Side.allows] using h

end

end Problem

/-- Existence of the single-window correction template. The displacement span bound ensures
that sufficiently high coefficients above the window vanish. -/
theorem hasTemplate {t : C → ℝ} {a b : ℝ} {B m k : ℕ}
    (hm : 0 < m) (hB : 0 < B) (hk : k = 4 * m * B) (ha : 0 < a) (hab : a ≤ b)
    (hspan : ∀ i j, t i - t j < (2 * (m : ℝ) * B) * b) :
    HasTemplate t B a b m k := by
  have hBk : B ≤ k := by
    rw [hk]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hm)
  have hkpos := hB.trans_le hBk
  obtain ⟨terms, hmem, hcard⟩ := exists_term_finset m k hkpos (show B ≤ 2 * k by omega)
  let q : Problem C :=
    { t, a, b, ha, hab, B, m, k, hm, terms
      hk := hkpos
      hk' := by rw [hk, ← mul_assoc, ← mul_assoc]; rfl
      span := by simpa using hspan
      mem_terms := hmem }
  exact q.to_template hcard

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Theorem
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Existence of the correction formula (one job at the formal level). -/
theorem formulaThm_q846_oai : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.formulaThm_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.formulaThm_q846_oai
