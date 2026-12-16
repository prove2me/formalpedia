-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Cost.Data.height_bound_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:23:15.865466+00:00
-- url     : https://prove2.me/submissions/de8ef975-ef64-4ef2-97b0-0429fa55b561

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000
import Theorems.hex_1f.hex_d7.Thm_OAI_NumberTheory_ABC_Scale_N_pos_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842

section
-- module Solutions.OAIQ842AE.ABC_Cost_LogCard
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Log-cardinality formulas, useful for tensor layouts. -/

section

namespace OAI.NumberTheory.ABC.Cost

open Real (log)

lemma log_nat_card_prod (X : Type*) (Y : Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma log_nat_card_fun (X : Type*) (Y : Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]

lemma log_card_prod (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X) + log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y

lemma log_card_fun (X : Type*) (Y : Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X * log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y

end OAI.NumberTheory.ABC.Cost
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_Stack
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack tensors

Definitions for §§11–12. We use one fixed tag space for all stacks
(the product of labels with alternatives) and zero padding, including
for the distinguished block C.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

/-! ## Basic lemmas -/

lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl

/-- Entry rule after embedding into K or reducing. -/
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]

end Cost.Data
end OAI.NumberTheory.ABC
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn

theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le

theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _

instance instNeZeroNatN : NeZero σ.n := ⟨σ.n_pos.ne'⟩
instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos_q842.ne'⟩

theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos_q842)) σ.zeta_pos)

theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ842AE.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ842AE.ABC_Cost_MarkedResult
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for the distinguished position

Proof of the marked tensor bound of §11.3 of the ABC paper. See Spec for
the interface. In the estimates of absolute values we describe bounds
on log sizes as "costs" (distinct from tensor price). We bound absolute
values at each place directly since the transport entries are integral;
this simplifies the average-smallness bookkeeping relative to
`stack:old` in the paper. The steps:

* Marked tensor with a distinguished **difference**: one layout-local
  restriction gives the requisite upper bound on price.
* Marked tensor with a distinguished **probe**: bound its absolute values.
* The number of entries in marked tensor layouts: choosing the threshold.
* For the distinguished **first probe**, apply the placewise choice
  rule, with decomposition as difference + small probe at each place.
* Use the price increment assumption at the target label.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost
namespace MarkedBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

local notation "extendK" => algebraMap (𝓞 K) K

/-! ## Cost of differences -/

/-! ## Absolute values -/

/-- A difference has the same common upper bound as the probes: at any row the
entry of one or the other is zero (unless the difference is zero). -/
lemma diff_abv (p : LooseProbeData K σ) (i : Fin σ.N) (a : p.Alt)
    (v : Place K) (r : p.Row) (c : p.Col) :
    v.abv ((p.probe i p.first r c : K) - p.probe i a r c) ≤
      exp (Gauge.arch v (3 * p.h i)) := by
  rcases eq_or_ne a p.first with rfl | hne
  · rw [sub_self, map_zero]
    exact (Real.exp_pos _).le
  rcases eq_or_ne (p.probe i p.first r c) 0 with he | he
  · simpa only [he, map_zero, zero_sub, v.abv.map_neg] using p.upper i a v r c
  rw [p.disjoint i a hne r c he c]
  simpa using p.upper i p.first v r c

/-- Integer transport entries cost only at infinity. -/
lemma abv_intCast_le {x : ℤ} {r : ℝ}
    (v : Place K) (hx : |(x : ℝ)| ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    change v x ≤ _
    rwa [v.map_intCast, Int.norm_eq_abs]
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact (Place.isNonarchimedean _ hv).apply_intCast_le_one

/-- At label i, transport costs at most ζ hᵢ / 4, at infinity only. -/
lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_intCast_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp

/-- Multiplying the transport estimate by a block entry estimate;
the mask indicator is harmless. -/
lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv (extendK (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv ((extendK ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le

lemma U_abv (v : Place K) (n : ℕ) (b : ℝ)
    (budget : ∀ j : Fin σ.N, j.val < n → 4 * d.h j ≤ b) :
    ∀ x, v.abv ((extendK ∘ d.U n) x) ≤ exp (Gauge.arch v b) := by
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    have : σ.zeta * d.h j ≤ 1 * d.h j :=
      mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
    linarith only [budget j hj, this, d.h_pos j]
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

/-! ## Layout sizes -/

lemma size_bound (ht : d.Tall (threshold σ)) (i : Fin σ.N)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i := by
  have : NeZero m := ⟨(show 0 < m from hm).ne'⟩
  have hn : (1 : ℝ) ≤ 2 * σ.n := by
    have : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
    linarith
  let R := log (card d.Row) + log (card d.Col) + log (card d.D)
  have hR : 0 ≤ R := add_nonneg
    (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    (Real.log_natCast_nonneg _)
  have hX : log (card d.X) ≤ intercept σ + 2 * σ.n * R := by
    unfold X Base MLeg MinusN PlusN DN
    simp only [log_card_prod, log_card_fun, Fintype.card_fin]
    have hmns := mul_le_mul_of_nonneg_left d.size_minus (Nat.cast_nonneg (α := ℝ) σ.n)
    have hpls := mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg (α := ℝ) σ.n)
    have halt := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) d.halt
    have hdim := mul_le_mul_of_nonneg_right hn (add_nonneg
      (Real.log_natCast_nonneg (card d.Row)) (Real.log_natCast_nonneg (card d.Col)))
    unfold intercept R
    linear_combination hmns + hpls + halt + hdim
  rw [Nat.card_eq_fintype_card, log_card_prod, log_card_fun, Fintype.card_fin]
  have hint : 0 ≤ intercept σ := by
    have := σ.B_pos
    have := σ.cmask_pos
    have := Real.log_natCast_nonneg σ.N
    have := Real.log_nonneg σ.S_gt_one.le
    unfold intercept
    positivity
  calc
    _ ≤ 16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n * R)) := by
      gcongr
    _ ≤ (16 + 8 * (log σ.mstar + σ.mstar * (intercept σ + 2 * σ.n))) * (1 + R) := by
      have hac : 0 ≤ 16 + 8 * (log σ.mstar + σ.mstar * intercept σ) := by
        have := Real.log_natCast_nonneg σ.mstar
        positivity
      have hacR := mul_nonneg hac hR
      have hnn : 0 ≤ 8 * (σ.mstar : ℝ) * (2 * σ.n) := by positivity
      linear_combination hacR + hnn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (ht i) σ.zeta_pos.le
      rw [← mul_assoc, threshold, mul_div_cancel₀ _ σ.zeta_pos.ne'] at h
      simpa only [R, add_assoc] using h

/-! ## Applying the rule -/

end MarkedBound

open MarkedBound

open OAI.NumberTheory.Transcendence.Arith NumberField Real

/-- Bounds on the size and absolute values of stack entries through the target
used in the price transfer for effective abc. -/
theorem Data.height_bound_q842_oai {σ : Scale} {K : Type} [Field K] [NumberField K]
    (d : Data K σ) (ht : d.Tall (threshold σ)) (i : Fin σ.N) (win : d.Wins i) :
    16 + 8 * log (Nat.card d.X) ≤ d.h i ∧
      ∀ (v : Place K) x,
        v.abv ((algebraMap _ K ∘ d.U (i.val + 1)) x) ≤ exp (Gauge.arch v (4 * d.h i)) := by
  constructor
  · have sz := size_bound d ht i 1 le_rfl σ.mstar_pos_q842
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, one_mul, pow_one] at sz
    exact sz.trans (mul_le_of_le_one_left (d.h_pos i).le σ.zeta_le_one)
  · intro v
    apply U_abv
    intro j hj
    have h : j ≤ i := Nat.le_of_lt_succ hj
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (le_mul_of_one_le_left (d.h_pos j).le σ.separation_gt_one.le).trans
        (win.sep j lt)

end OAI.NumberTheory.ABC.Cost
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Cost.Data.height_bound_q842_oai := @OAI.NumberTheory.ABC.Cost.Data.height_bound_q842_oai
