-- Prove2me | solution 1 for PriceCapacities.LowerBound.lemma_11_3_general
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T12:42:03.038086+00:00
-- url     : https://prove2.me/submissions/00f302c7-1dae-43c0-bf18-dc1a0fb122ac

import Definitions.hex_c8.hex_93.Def_PriceCapacities_LowerBound_UnconstrainedModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.LinearCombination
section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

structure EuclideanEmbedding (r d : ℕ) where
  toFun : Euclidean r → Euclidean d
  map_add : ∀ v w, toFun (v + w) = toFun v + toFun w
  map_smul : ∀ (a : ℝ) v, toFun (a • v) = a • toFun v
  normSq_map : ∀ v, normSq (toFun v) = normSq v

instance {r d : ℕ} : CoeFun (EuclideanEmbedding r d)
    (fun _ => Euclidean r → Euclidean d) := ⟨EuclideanEmbedding.toFun⟩

variable {I : Type*} [Fintype I]

theorem dot_comm (x y : I → ℝ) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem normSq_nonneg (x : I → ℝ) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

theorem average_nonneg {A : Type*} [Fintype A] {f : A → ℝ}
    (h : ∀ a, 0 ≤ f a) : 0 ≤ average f := by
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem average_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : average f ≤ average g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

@[simp] theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, h]

theorem average_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    average (fun a => f a + g a) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

theorem cubeSign_sq (b : Bool) : cubeSign b ^ 2 = 1 := by
  cases b <;> norm_num [cubeSign]

theorem pattern_card (r : ℕ) : Fintype.card (PatternIndex r) = 2 ^ r := by
  simp [PatternIndex]

theorem cubeRep_normSq (r : ℕ) (s : PatternIndex r) : normSq (cubeRep r s) = 1 := by
  have hN : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hNne : ((r + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN
  have hsqrt : (Real.sqrt ((r + 1 : ℕ) : ℝ)) ^ 2 = (r + 1 : ℕ) :=
    Real.sq_sqrt (le_of_lt hN)
  have hentry (i : Fin (r + 1)) : (cubeRep r s i) ^ 2 = 1 / (r + 1 : ℕ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [cubeRep, Fin.cases_zero, div_pow, one_pow, hsqrt]
    · simp only [cubeRep, Fin.cases_succ, div_pow, cubeSign_sq, hsqrt]
  unfold normSq dot
  simp_rw [← pow_two, hentry]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    using mul_inv_cancel₀ hNne

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def walshBit (s x : Bool) : ℝ := if s && x then -1 else 1

def walshCharacter {r : ℕ} (s x : PatternIndex r) : ℝ := ∏ i, walshBit (s i) (x i)

theorem walshBit_orthogonality (s t : Bool) :
    (∑ b : Bool, walshBit s b * walshBit t b) = if s = t then 2 else 0 := by
  cases s <;> cases t <;> norm_num [walshBit, Fintype.sum_bool]

theorem walsh_orthogonality {r : ℕ} (s t : PatternIndex r) :
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
      if s = t then (2 : ℝ) ^ r else 0 := by
  calc
    (∑ x : PatternIndex r, walshCharacter s x * walshCharacter t x) =
        ∑ x : PatternIndex r, ∏ i, (walshBit (s i) (x i) * walshBit (t i) (x i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin r, ∑ b : Bool, walshBit (s i) b * walshBit (t i) b :=
      (Fintype.prod_sum (fun i b => walshBit (s i) b * walshBit (t i) b)).symm
    _ = ∏ i : Fin r, if s i = t i then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact walshBit_orthogonality _ _
    _ = if s = t then (2 : ℝ) ^ r else 0 := by
      by_cases hst : s = t
      · subst t
        simp
      · have hcoord : ∃ i, s i ≠ t i := by
          by_contra hn
          apply hst
          funext i
          by_contra hi
          exact hn ⟨i, hi⟩
        obtain ⟨i, hi⟩ := hcoord
        rw [if_neg hst]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def cubeXor {r : ℕ} (x y : PatternIndex r) : PatternIndex r := fun i => Bool.xor (x i) (y i)

theorem cubeXor_involutive {r : ℕ} (x : PatternIndex r) : Function.Involutive (cubeXor x) := by
  intro y
  funext i
  dsimp only [cubeXor]
  cases x i <;> cases y i <;> rfl

def cubeXorEquiv {r : ℕ} (x : PatternIndex r) : PatternIndex r ≃ PatternIndex r :=
  { toFun := cubeXor x
    invFun := cubeXor x
    left_inv := cubeXor_involutive x
    right_inv := cubeXor_involutive x }

theorem walshCharacter_xor {r : ℕ} (s x y : PatternIndex r) :
    walshCharacter s (cubeXor x y) = walshCharacter s x * walshCharacter s y := by
  rw [walshCharacter, walshCharacter, walshCharacter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  dsimp only [cubeXor]
  cases s i <;> cases x i <;> cases y i <;> norm_num [walshBit]

theorem walsh_convolution_diagonalization {r : ℕ} (f : PatternIndex r → ℝ)
    (s θ : PatternIndex r) :
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
      walshCharacter s θ * (∑ u : PatternIndex r, f u * walshCharacter s u) := by
  calc
    (∑ x : PatternIndex r, f (cubeXor θ x) * walshCharacter s x) =
        ∑ u : PatternIndex r, f (cubeXor θ (cubeXor θ u)) * walshCharacter s (cubeXor θ u) :=
      ((cubeXorEquiv θ).sum_comp (fun x => f (cubeXor θ x) * walshCharacter s x)).symm
    _ = ∑ u : PatternIndex r, f u * (walshCharacter s θ * walshCharacter s u) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [(cubeXor_involutive θ) u, walshCharacter_xor]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring

theorem cubeSign_mul_xor (a b : Bool) :
    cubeSign a * cubeSign b = walshBit true (Bool.xor a b) := by
  cases a <;> cases b <;> norm_num [cubeSign, walshBit]

theorem cubeRep_dot_xor (r : ℕ) (θ x : PatternIndex r) :
    dot (cubeRep r θ) (cubeRep r x) =
      (1 + ∑ i : Fin r, walshBit true (cubeXor θ x i)) / ((r + 1 : ℕ) : ℝ) := by
  have hd : 0 ≤ ((r + 1 : ℕ) : ℝ) := by positivity
  have hs : Real.sqrt ((r + 1 : ℕ) : ℝ) * Real.sqrt ((r + 1 : ℕ) : ℝ) =
      ((r + 1 : ℕ) : ℝ) := by nlinarith [Real.sq_sqrt hd]
  unfold dot cubeRep
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  simp_rw [div_mul_div_comm, hs, one_mul, cubeSign_mul_xor]
  rw [← Finset.sum_div]
  dsimp only [cubeXor]
  ring

def projectionCubeKernel (r : ℕ) (g : PatternIndex r) : ℝ :=
  |(1 + ∑ i : Fin r, walshBit true (g i)) / ((r + 1 : ℕ) : ℝ)|

end CapacitatedCoresets
end
end

section
noncomputable section

namespace CapacitatedCoresets

def normalizedCentralBinom (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem normalizedCentralBinom_pos (n : ℕ) : 0 < normalizedCentralBinom n := by
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos n) (by positivity)

theorem normalizedCentralBinom_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * normalizedCentralBinom (n + 1) =
      ((n : ℝ) + 1 / 2) * normalizedCentralBinom n := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold normalizedCentralBinom
  rw [pow_succ]
  field_simp
  nlinarith

theorem central_binomial_lower_squared (n : ℕ) :
    1 ≤ (4 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : ((n : ℝ) + 1) ^ 2 * (4 * n + 1) ≤
        (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) := by
      calc
        ((n : ℝ) + 1) ^ 2 ≤
            ((n : ℝ) + 1) ^ 2 * ((4 * n + 1) * normalizedCentralBinom n ^ 2) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
        _ ≤ (4 * n + 5) * ((n : ℝ) + 1 / 2) ^ 2 * normalizedCentralBinom n ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ = (4 * n + 5) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by ring
        _ = (4 * n + 5) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by rw [h]
        _ = _ := by ring
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 * 1 ≤
      ((n : ℝ) + 1) ^ 2 * ((4 * n + 5) * normalizedCentralBinom (n + 1) ^ 2) by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

theorem central_binomial_upper_squared (n : ℕ) :
    (3 * (n : ℝ) + 1) * normalizedCentralBinom n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [normalizedCentralBinom]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hpoly : (3 * (n : ℝ) + 4) * ((n : ℝ) + 1 / 2) ^ 2 ≤
        ((n : ℝ) + 1) ^ 2 * (3 * n + 1) := by nlinarith
    have h := normalizedCentralBinom_recurrence n
    have hh : ((n : ℝ) + 1) ^ 2 *
        ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 := by
      calc
        ((n : ℝ) + 1) ^ 2 * ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) =
            (3 * n + 4) * (((n : ℝ) + 1) * normalizedCentralBinom (n + 1)) ^ 2 := by ring
        _ = (3 * n + 4) * (((n : ℝ) + 1 / 2) * normalizedCentralBinom n) ^ 2 := by rw [h]
        _ ≤ ((n : ℝ) + 1) ^ 2 * ((3 * n + 1) * normalizedCentralBinom n ^ 2) := by
          have hm := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (normalizedCentralBinom n))
          nlinarith only [hm]
        _ ≤ ((n : ℝ) + 1) ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ih (le_of_lt hp)
    have hc := le_of_mul_le_mul_left (show ((n : ℝ) + 1) ^ 2 *
      ((3 * n + 4) * normalizedCentralBinom (n + 1) ^ 2) ≤ ((n : ℝ) + 1) ^ 2 * 1 by
        simpa only [mul_one] using hh) hp
    push_cast
    nlinarith only [hc]

theorem choose_mul_sqrt_le (n j : ℕ) :
    (n.choose j : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ 2 * 2 ^ n := by
  let m := (n + 1) / 2
  have h₁ : n ≤ 2 * m := by dsimp [m]; omega
  have h₂ : 2 * m ≤ n + 1 := by dsimp [m]; omega
  have hchoose : (n.choose j : ℝ) ≤ m.centralBinom := by
    exact_mod_cast (Nat.choose_le_choose j h₁).trans (Nat.choose_le_centralBinom j m)
  have htop : (n : ℝ) + 1 ≤ 3 * m + 1 := by
    exact_mod_cast (by omega : n + 1 ≤ 3 * m + 1)
  have hsquare := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hsq : (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, hsquare]
    exact (mul_le_mul_of_nonneg_left htop (sq_nonneg _)).trans
      (by simpa only [mul_comm] using central_binomial_upper_squared m)
  have hnorm : normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
    nlinarith only [hsq, sq_nonneg (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1) - 1)]
  have hpow : (4 : ℝ) ^ m ≤ 2 * 2 ^ n := by
    calc
      (4 : ℝ) ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) h₂
      _ = _ := by ring
  calc
    (n.choose j : ℝ) * _ ≤ (m.centralBinom : ℝ) * _ :=
      mul_le_mul_of_nonneg_right hchoose (Real.sqrt_nonneg _)
    _ = (normalizedCentralBinom m * Real.sqrt ((n : ℝ) + 1)) * 4 ^ m := by
      unfold normalizedCentralBinom
      field_simp
    _ ≤ 4 ^ m := by simpa using mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ (4 : ℝ) ^ m)
    _ ≤ _ := hpow

theorem projection_coefficient_lower (n j : ℕ) (hj : j ≤ n) :
    1 / (4 * Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3)) ≤
      normalizedCentralBinom j * normalizedCentralBinom (n - j) /
        ((2 * (n : ℝ) + 2) * n.choose j) := by
  let s := Real.sqrt ((n : ℝ) + 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs₂ : s ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hroot : Real.sqrt ((2 : ℝ) ^ (2 * n + 1) * (2 * (n : ℝ) + 2) ^ 3) =
      2 * 2 ^ n * (2 * (n : ℝ) + 2) * s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [pow_succ, mul_comm 2 n, pow_mul, mul_pow, hs₂]
    ring
  have hcent (i : ℕ) (hi : i ≤ n) : 1 ≤ 2 * s * normalizedCentralBinom i := by
    have hr : (4 * (i : ℝ) + 1) ≤ 4 * ((n : ℝ) + 1) := by
      have : (i : ℝ) ≤ n := by exact_mod_cast hi
      linarith
    have h := (central_binomial_lower_squared i).trans
      (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    have hsq : 1 ≤ (2 * s * normalizedCentralBinom i) ^ 2 := by
      rw [mul_pow, mul_pow, hs₂]
      nlinarith only [h]
    have hpos : 0 < 2 * s * normalizedCentralBinom i :=
      mul_pos (by positivity) (normalizedCentralBinom_pos i)
    exact (one_le_pow_iff_of_nonneg hpos.le (by decide : (2 : ℕ) ≠ 0)).1 hsq
  have hprod := mul_le_mul (hcent j hj) (hcent (n - j) (Nat.sub_le _ _)) (by norm_num)
    (le_of_lt (mul_pos (by positivity) (normalizedCentralBinom_pos _)))
  have hchoose := choose_mul_sqrt_le n j
  change (n.choose j : ℝ) * s ≤ 2 * 2 ^ n at hchoose
  have hden : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [hroot, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcombined := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (n.choose j : ℝ))
  have hbounded := mul_le_mul_of_nonneg_right hchoose
    (show 0 ≤ 4 * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) from
      le_of_lt (mul_pos (mul_pos (by positivity) (normalizedCentralBinom_pos _))
        (normalizedCentralBinom_pos _)))
  have hfinal : (n.choose j : ℝ) ≤
      8 * 2 ^ n * s * normalizedCentralBinom j * normalizedCentralBinom (n - j) := by
    nlinarith only [hcombined, hbounded]
  have := mul_le_mul_of_nonneg_right hfinal (by positivity : 0 ≤ 2 * (n : ℝ) + 2)
  linarith only [this]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
open Finset Polynomial
namespace CapacitatedCoresets

theorem signed_level_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V U : Finset ι) (hUV : U ⊆ V) (l : ℕ) :
    (∑ S ∈ V.powersetCard l, (-1 : ℝ) ^ (S ∩ U).card) =
      (((1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) : ℝ[X])).coeff l := by
  classical
  let a (i : ι) : ℝ := if i ∈ U then -1 else 1
  have hprod (S : Finset ι) : (∏ i ∈ S, a i) = (-1 : ℝ) ^ (S ∩ U).card := by
    simp [a, Finset.prod_ite, Finset.filter_mem_eq_inter]
  have hterm (i : ι) : 1 + C (a i) * X =
      if i ∈ U then 1 - X else 1 + X := by
    by_cases h : i ∈ U <;> simp [a, h, sub_eq_add_neg]
  have hpoly : (∏ i ∈ V, (1 + C (a i) * X)) =
      (1 - X) ^ U.card * (1 + X) ^ (V.card - U.card) := by
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter,
      Finset.inter_eq_right.mpr hUV]
    simp [Finset.card_sdiff_of_subset hUV]
  have hexpand : (∏ i ∈ V, (1 + C (a i) * X)) =
      ∑ S ∈ V.powerset, C ((-1 : ℝ) ^ (S ∩ U).card) * X ^ S.card := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, ← map_prod, hprod]
    simp
  rw [← hpoly, hexpand, Polynomial.finsetSum_coeff]
  simp only [C_mul_X_pow_eq_monomial, coeff_monomial]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp [eq_comm]

theorem signed_level_reciprocity (n a b : ℕ) :
    (n.choose a : ℝ) * (((1-X)^a * (1+X)^(n-a) : ℝ[X])).coeff b =
      (n.choose b : ℝ) * (((1-X)^b * (1+X)^(n-b) : ℝ[X])).coeff a := by
  classical
  let L (i : ℕ) := (univ : Finset (Fin n)).powersetCard i
  have count (i j : ℕ) :
      (∑ S ∈ L i, ∑ T ∈ L j, (-1 : ℝ) ^ (T ∩ S).card) =
        (n.choose i : ℝ) * (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
    calc
      _ = ∑ _S ∈ L i, (((1-X)^i * (1+X)^(n-i) : ℝ[X])).coeff j := by
        apply Finset.sum_congr rfl
        intro S hS
        have hcard : S.card = i := (Finset.mem_powersetCard.mp hS).2
        simpa [L, hcard] using signed_level_sum univ S (subset_univ _) j
      _ = _ := by simp [L, Finset.card_powersetCard]
  rw [← count a b, Finset.sum_comm, ← count b a]
  simp only [Finset.inter_comm]

private theorem balanced_level_coeff (n j : ℕ) (hj : j ≤ n) :
    (((1 - X) ^ n * (1 + X) ^ n : ℝ[X])).coeff (2*j) =
      (-1 : ℝ)^j * n.choose j := by
  have expand :
      ((1 - X) ^ n * (1 + X) ^ n : ℝ[X]) =
        ∑ k ∈ range (n+1), C ((-1 : ℝ)^k * n.choose k) * X^(2*k) := by
    rw [← mul_pow, show (1-X)*(1+X) = C (-1 : ℝ)*X^2+1 by simp; ring, add_pow]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mul_pow, ← map_pow, ← pow_mul, one_pow, mul_one, map_mul, C_eq_natCast]
    ring
  rw [expand, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
  · intro k _ hne
    have h : 2*k ≠ 2*j := by omega
    rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp [h, Ne.symm h]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem signed_middle_coefficient (n j : ℕ) (hj : j ≤ n) :
    ((2*n).choose (2*j) : ℝ) *
      (((1-X)^(2*j) * (1+X)^(2*n-2*j) : ℝ[X])).coeff n =
      (n.centralBinom : ℝ) * ((-1 : ℝ)^j * n.choose j) := by
  rw [signed_level_reciprocity, show 2*n-n=n by omega, balanced_level_coeff n j hj]
  rfl

theorem abs_two_sign_difference (v : ℤ) :
    |2 * (v : ℝ) + 2| + |2 * (v : ℝ) - 2| - 2 * |2 * (v : ℝ)| =
      if v = 0 then 4 else 0 := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · have hv : (v : ℝ) ≤ -1 := by exact_mod_cast (by omega : v ≤ -1)
    rw [if_neg h.ne, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · norm_num
  · have hv : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    rw [if_neg h.ne', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring

def absoluteSignSum {ι : Type*} [DecidableEq ι] (V S : Finset ι) : ℝ :=
  ∑ T ∈ V.powerset, |(V.card : ℝ) - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S).card

theorem absoluteSignSum_remove_pair {ι : Type*} [DecidableEq ι] (V S : Finset ι)
    (i j : ι) (hi : i ∉ V) (hj : j ∉ V) (hij : i ≠ j) (n : ℕ) (hV : V.card = 2*n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) =
      4 * ∑ T ∈ V.powersetCard n, (-1 : ℝ) ^ (T ∩ S).card := by
  classical
  let S' := insert i (insert j S)
  let f (T : Finset ι) := |2 * (n : ℝ) + 2 - 2 * T.card| * (-1 : ℝ) ^ (T ∩ S').card
  have hi' : i ∉ insert j V := by simp [hij, hi]
  have hstart : absoluteSignSum (insert i (insert j V)) S' =
      ∑ T ∈ (insert i (insert j V)).powerset, f T := by
    simp only [absoluteSignSum, f, Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hj,
      hV, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring_nf
  have hlevel : V.powersetCard n = V.powerset.filter (fun T => T.card = n) := by
    ext T
    simp
  change absoluteSignSum _ S' = _
  rw [hstart, Finset.sum_powerset_insert hi', Finset.sum_powerset_insert hj,
    Finset.sum_powerset_insert hj, hlevel, Finset.sum_filter, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hiT : i ∉ T := fun h => hi ((Finset.mem_powerset.mp hT) h)
  have hjT : j ∉ T := fun h => hj ((Finset.mem_powerset.mp hT) h)
  have hiJT : i ∉ insert j T := by simp [hij, hiT]
  have hinter : T ∩ S' = T ∩ S := by
    rw [show S' = insert i (insert j S) by rfl, Finset.inter_insert_of_notMem hiT,
      Finset.inter_insert_of_notMem hjT]
  have hiS : i ∈ S' := by simp [S']
  have hjS : j ∈ S' := by simp [S']
  have hiIT : i ∉ T ∩ S := fun h => hiT (Finset.mem_inter.mp h).1
  have hjIT : j ∉ T ∩ S := fun h => hjT (Finset.mem_inter.mp h).1
  have hiJI : i ∉ insert j (T ∩ S) := by simp [hij, hiIT]
  simp only [f, Finset.insert_inter_of_mem hiS, Finset.insert_inter_of_mem hjS, hinter,
    Finset.card_insert_of_notMem hiT, Finset.card_insert_of_notMem hjT,
    Finset.card_insert_of_notMem hiJT, Finset.card_insert_of_notMem hiIT,
    Finset.card_insert_of_notMem hjIT, Finset.card_insert_of_notMem hiJI,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hdiff := abs_two_sign_difference ((n : ℤ) - (T.card : ℤ))
  push_cast at hdiff
  by_cases heq : T.card = n
  · subst n
    simp
    ring_nf
    norm_num
    ring
  · have hne : (n : ℤ) - (T.card : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at hdiff
    rw [if_neg heq, mul_zero]
    have hmul := congrArg (fun t : ℝ => t * (-1 : ℝ) ^ (T ∩ S).card) hdiff
    ring_nf at hmul ⊢
    linarith only [hmul]

private theorem central_choose_identity (n j : ℕ) (hj : j ≤ n) :
    (n.centralBinom : ℝ) * (n.choose j : ℝ)^2 =
      ((2*n).choose (2*j) : ℝ) * j.centralBinom * (n-j).centralBinom := by
  have hchoose (a b : ℕ) (h : b ≤ a) :
      (a.choose b : ℝ) = a.factorial / ((b.factorial : ℝ) * (a-b).factorial) := by
    apply (eq_div_iff (by positivity)).2
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  simp only [Nat.centralBinom, hchoose _ _ (show n ≤ 2*n by omega), hchoose n j hj,
    hchoose _ _ (show 2*j ≤ 2*n by omega), hchoose _ _ (show j ≤ 2*j by omega),
    hchoose _ _ (show n-j ≤ 2*(n-j) by omega), show 2*n-n=n by omega,
    show 2*j-j=j by omega, show 2*n-2*j=2*(n-j) by omega,
    show 2*(n-j)-(n-j)=n-j by omega]
  field_simp
  <;> ring

theorem absoluteSignSum_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V S : Finset ι) (hS : S ⊆ V) (i j : ι) (hi : i ∉ V) (hj : j ∉ V)
    (hij : i ≠ j) (n l : ℕ) (hV : V.card = 2*n) (hL : S.card = 2*l) (hl : l ≤ n) :
    absoluteSignSum (insert i (insert j V)) (insert i (insert j S)) /
        ((2 * (n : ℝ) + 2) * 2 ^ (2*n+2)) =
      (-1 : ℝ) ^ l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2 * (n : ℝ) + 2) * n.choose l) := by
  rw [absoluteSignSum_remove_pair V S i j hi hj hij n hV,
    signed_level_sum V S hS n, hV, hL]
  have hc := signed_middle_coefficient n l hl
  have hbin := central_choose_identity n l hl
  have hlarge : (0 : ℝ) < (2*n).choose (2*l) := by exact_mod_cast Nat.choose_pos (by omega : 2*l ≤ 2*n)
  have hchoose : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hl
  have hp : (2 : ℝ) ^ (2*n+2) = 4 * 4^l * 4^(n-l) := by
    rw [show 2*n+2=2*(n+1) by omega, pow_mul, show (2 : ℝ)^2=4 by norm_num,
      pow_succ, mul_assoc 4, ← pow_add,
      show l + (n-l) = n by omega]
    ring
  rw [hp]
  unfold normalizedCentralBinom
  field_simp
  apply mul_left_cancel₀ hlarge.ne'
  linear_combination (n.choose l : ℝ) * hc + (-1 : ℝ)^l * hbin

theorem full_cube_coefficient (n l : ℕ) (S : Finset (Fin (2*n+2))) (hs : S.card = 2*l+2) :
    absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2)) =
      (-1 : ℝ)^l * normalizedCentralBinom l * normalizedCentralBinom (n-l) /
        ((2*(n:ℝ)+2)*n.choose l) := by
  classical
  have hcard : S.card ≤ 2*n+2 := by simpa using card_le_univ S
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let V := ((univ : Finset (Fin (2*n+2))).erase i).erase j
  let T := (S.erase i).erase j
  have hiV : i ∉ V := by simp [V]
  have hjV : j ∉ V := by simp [V]
  have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hjU : j ∈ (univ : Finset (Fin (2*n+2))).erase i := by simp [Ne.symm hij]
  have hV : V.card = 2*n := by
    simp [V, card_erase_of_mem hjU, card_erase_of_mem (mem_univ i)]
  have hT : T.card = 2*l := by simp [T, card_erase_of_mem hj', card_erase_of_mem hi, hs]
  have hTU : T ⊆ V := Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (subset_univ S))
  have h := absoluteSignSum_coefficient V T hTU i j hiV hjV hij n l hV hT (by omega)
  simpa only [V, T, insert_erase hjU, insert_erase (mem_univ i), insert_erase hj', insert_erase hi] using h

private theorem absoluteSignSum_le_constant {ι : Type*} [DecidableEq ι] (V S : Finset ι) :
    |absoluteSignSum V S| ≤ absoluteSignSum V ∅ := by
  unfold absoluteSignSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun T _ => by simp [abs_mul]

theorem full_cube_eigenvalue_lower (n : ℕ) (S : Finset (Fin (2*n+2))) (he : Even S.card) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |absoluteSignSum univ S / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
  classical
  have hnonempty (T : Finset (Fin (2*n+2))) (l : ℕ) (hT : T.card = 2*l+2) :
      1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
        |absoluteSignSum univ T / ((2*(n:ℝ)+2)*2^(2*n+2))| := by
    have hsize : T.card ≤ 2*n+2 := by simpa using card_le_univ T
    have h₁ := normalizedCentralBinom_pos l
    have h₂ := normalizedCentralBinom_pos (n-l)
    rw [full_cube_coefficient n l T hT, abs_div, abs_mul, abs_mul, abs_pow]
    simpa [abs_of_nonneg h₁.le, abs_of_nonneg h₂.le, abs_of_nonneg (by positivity :
      0 ≤ (2*(n:ℝ)+2) * n.choose l)] using projection_coefficient_lower n l (by omega)
  obtain ⟨m, hm⟩ := he
  cases m with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    let a : Fin (2*n+2) := ⟨0,by omega⟩
    let b : Fin (2*n+2) := ⟨1,by omega⟩
    have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change 0=1 at this; omega
    have h := hnonempty {a,b} 0 (by simp [hab])
    apply h.trans
    rw [hS, abs_div, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (absoluteSignSum_le_constant _ _).trans (le_abs_self _)
  | succ m => exact hnonempty S m (by omega)

def negativeCoords {d : ℕ} (s : PatternIndex d) : Finset (Fin d) :=
  univ.filter fun i => s i = true

private def negativeCoordsEquiv (d : ℕ) : PatternIndex d ≃ Finset (Fin d) where
  toFun := negativeCoords
  invFun S i := decide (i ∈ S)
  left_inv s := by funext i; simp [negativeCoords]
  right_inv S := by ext i; simp [negativeCoords]

private theorem signSum_eq_card {d : ℕ} (u : PatternIndex d) :
    (∑ i, walshBit true (u i)) = (d : ℝ) - 2 * (negativeCoords u).card := by
  have h (i : Fin d) : walshBit true (u i) =
      if i ∈ negativeCoords u then (-1:ℝ) else 1 := by
    cases hu : u i <;> simp [negativeCoords, hu, walshBit]
  simp_rw [h]
  rw [Finset.sum_ite]
  have hc : (negativeCoords u).card ≤ d := by simpa using card_le_univ (negativeCoords u)
  simp only [filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
    mul_one, mul_neg, card_sdiff_of_subset (subset_univ _), Nat.cast_sub hc, card_univ, Fintype.card_fin]
  ring

private theorem walshCharacter_eq_inter {d : ℕ} (s u : PatternIndex d) :
    walshCharacter s u = (-1 : ℝ)^((negativeCoords u ∩ negativeCoords s).card) := by
  have h (i : Fin d) : walshBit (s i) (u i) =
      if i ∈ negativeCoords u ∩ negativeCoords s then (-1:ℝ) else 1 := by
    cases hu : u i <;> cases hs : s i <;> simp [negativeCoords, hu, hs, walshBit]
  simp only [walshCharacter, h, Fintype.prod_ite_mem, Finset.prod_const]

theorem fullSignSum_walsh {d : ℕ} (s : PatternIndex d) :
    (∑ u : PatternIndex d, |∑ i, walshBit true (u i)| * walshCharacter s u) =
    absoluteSignSum univ (negativeCoords s) := by
  simp_rw [signSum_eq_card, walshCharacter_eq_inter]
  unfold absoluteSignSum
  rw [Finset.powerset_univ]
  simp only [card_univ, Fintype.card_fin]
  exact (negativeCoordsEquiv d).sum_comp (fun T : Finset (Fin d) =>
    |(d : ℝ) - 2 * T.card| * (-1 : ℝ)^(T ∩ negativeCoords s).card)

private def parityBit {r : ℕ} (s : PatternIndex r) : Bool :=
  if Even (negativeCoords s).card then false else true

private theorem extended_level_even {r : ℕ} (s : PatternIndex r) :
    Even (negativeCoords (Fin.cons (parityBit s) s)).card := by
  have hcard {k : ℕ} (u : PatternIndex k) :
      (negativeCoords u).card = ∑ i, (if u i = true then 1 else 0 : ℕ) := by
    simp [negativeCoords]
  rw [hcard, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← hcard]
  by_cases h : Even (negativeCoords s).card
  · simpa [parityBit, h]
  · simpa [parityBit, h, Nat.even_iff] using (show ((1 + (negativeCoords s).card) % 2 = 0) by
      rw [Nat.even_iff] at h; omega)

private theorem signSum_cons {r : ℕ} (a : Bool) (u : PatternIndex r) :
    (∑ i, walshBit true ((Fin.cons a u : PatternIndex (r+1)) i)) = walshBit true a + ∑ i, walshBit true (u i) := by
  rw [Fin.sum_univ_succ]
  simp

private theorem character_cons {r : ℕ} (a b : Bool) (s u : PatternIndex r) :
    walshCharacter (Fin.cons a s) (Fin.cons b u) = walshBit a b * walshCharacter s u := by
  simp [walshCharacter, Fin.prod_univ_succ]

private theorem antipodal_walsh_formula (r : ℕ) (s : PatternIndex r) :
    Even (negativeCoords (Fin.cons (parityBit s) s)).card ∧ ∀ F : ℝ → ℝ,
      (∑ u : PatternIndex (r+1), F |∑ i, walshBit true (u i)| * walshCharacter (Fin.cons (parityBit s) s) u) =
        2 * ∑ u : PatternIndex r, F |1 + ∑ i, walshBit true (u i)| * walshCharacter s u := by
  refine ⟨extended_level_even s, ?_⟩
  intro F
  let f (a : Bool) (u : PatternIndex r) :=
    F |walshBit true a + ∑ i, walshBit true (u i)| * (walshBit (parityBit s) a * walshCharacter s u)
  let ones : PatternIndex r := fun _ => true
  have hsum (u : PatternIndex r) : (∑ i, walshBit true ((cubeXor ones u) i)) =
      -(∑ i, walshBit true (u i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    cases h : u i <;> simp [cubeXor, ones, walshBit, h]
  have hsign : walshBit (parityBit s) true = walshCharacter s ones := by
    rw [walshCharacter_eq_inter]
    have hall : negativeCoords ones = univ := by ext i; simp [negativeCoords, ones]
    rw [hall, univ_inter, neg_one_pow_eq_ite]
    by_cases h : Even (negativeCoords s).card <;> simp [parityBit, h, walshBit]
  have hsquare : walshCharacter s ones ^ 2 = 1 := by
    rw [← hsign]; cases parityBit s <;> norm_num [walshBit]
  have hflip (u : PatternIndex r) : f true (cubeXor ones u) = f false u := by
    dsimp only [f]
    rw [hsum, walshCharacter_xor, hsign, show walshBit true true = -1 by rfl,
      show walshBit true false = 1 by rfl,
      show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]
    rw [show (-1 : ℝ) + -(∑ i, walshBit true (u i)) = -(1 + ∑ i, walshBit true (u i)) by ring, abs_neg]
    linear_combination F |1 + ∑ i, walshBit true (u i)| * walshCharacter s u * hsquare
  have heq : (∑ u, f true u) = ∑ u, f false u := by
    calc
      _ = ∑ u, f true (cubeXor ones u) := ((cubeXorEquiv ones).sum_comp (f true)).symm
      _ = _ := Finset.sum_congr rfl fun u _ => hflip u
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Bool)
  let g (u : PatternIndex (r+1)) := F |∑ i, walshBit true (u i)| *
    walshCharacter (Fin.cons (parityBit s) s) u
  have hcons (p : Bool × PatternIndex r) : g (e p) = f p.1 p.2 := by
    change F |∑ i, walshBit true ((Fin.cons p.1 p.2 : PatternIndex (r+1)) i)| *
      walshCharacter (Fin.cons (parityBit s) s) (Fin.cons p.1 p.2) = _
    rw [signSum_cons, character_cons]
  calc
    _ = ∑ p, g (e p) := (e.sum_comp g).symm
    _ = ∑ p : Bool × PatternIndex r, f p.1 p.2 := Finset.sum_congr rfl fun p _ => hcons p
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, heq, two_mul]
      simp only [f, show walshBit true false = 1 by rfl,
        show walshBit (parityBit s) false = 1 by cases parityBit s <;> rfl, one_mul]

theorem antipodal_walsh_extension (r : ℕ) (s : PatternIndex r) :
    ∃ t : PatternIndex (r+1), Even (negativeCoords t).card ∧ ∀ F : ℝ → ℝ,
      (∑ u : PatternIndex (r+1), F |∑ i, walshBit true (u i)| * walshCharacter t u) =
        2 * ∑ u : PatternIndex r, F |1 + ∑ i, walshBit true (u i)| * walshCharacter s u :=
  ⟨Fin.cons (parityBit s) s, antipodal_walsh_formula r s⟩

theorem projection_full_cube_sum (r : ℕ) (s : PatternIndex r) :
    absoluteSignSum univ (negativeCoords (Fin.cons (parityBit s) s)) =
      2 * ∑ u : PatternIndex r, |1 + ∑ i, walshBit true (u i)| * walshCharacter s u := by
  rw [← fullSignSum_walsh]
  exact (antipodal_walsh_formula r s).2 id

theorem projection_walsh_eigenvalue_lower (n : ℕ) (s : PatternIndex (2*n+1)) :
    1 / (4 * Real.sqrt ((2 : ℝ)^(2*n+1) * (2*(n:ℝ)+2)^3)) ≤
      |(∑ u : PatternIndex (2*n+1), projectionCubeKernel (2*n+1) u * walshCharacter s u) /
        (2:ℝ)^(2*n+1)| := by
  have h := full_cube_eigenvalue_lower n _ (extended_level_even s)
  rw [projection_full_cube_sum] at h
  have hd : (((2*n+1+1 : ℕ) : ℝ)) = 2*(n:ℝ)+2 := by push_cast; ring
  have hk (u : PatternIndex (2*n+1)) : projectionCubeKernel _ u =
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) := by
    rw [projectionCubeKernel, abs_div, hd, abs_of_pos (by positivity : 0 < 2*(n:ℝ)+2)]
  simp_rw [hk]
  have rearrange (u : PatternIndex (2*n+1)) :
      |1 + ∑ i, walshBit true (u i)| / (2*(n:ℝ)+2) * walshCharacter s u =
        (|1 + ∑ i, walshBit true (u i)| * walshCharacter s u) / (2*(n:ℝ)+2) := by ring
  simp_rw [rearrange]
  rw [← Finset.sum_div]
  have heq (a : ℝ) : a/(2*(n:ℝ)+2)/2^(2*n+1) =
      2*a/((2*(n:ℝ)+2)*2^(2*n+2)) := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, pow_succ]
    field_simp
    <;> ring
  rwa [heq]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
open Finset
namespace CapacitatedCoresets

private def affineSignSum {r : ℕ} (a : ℝ) (v : Fin r → ℝ) (u : PatternIndex r) :=
  a + ∑ i, cubeSign (u i) * v i

private theorem average_cons (r : ℕ) (f : PatternIndex (r+1) → ℝ) :
    average f = (average (fun u => f (Fin.cons false u)) +
      average (fun u => f (Fin.cons true u))) / 2 := by
  unfold average
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
  change ((∑ u, f (Fin.cons true u)) + ∑ u, f (Fin.cons false u)) / (2:ℝ)^(r+1) = _
  rw [pow_succ]
  field_simp
  <;> ring

private theorem affineSignSum_cons {r : ℕ} (a : ℝ) (v : Fin (r+1) → ℝ)
    (b : Bool) (u : PatternIndex r) :
    affineSignSum a v (Fin.cons b u) = affineSignSum (a + cubeSign b * v 0) (fun i => v i.succ) u := by
  unfold affineSignSum
  rw [Fin.sum_univ_succ]
  simp [add_assoc]

theorem sign_sum_second_moment (r : ℕ) (a : ℝ) (v : Fin r → ℝ) :
    average (fun u => (affineSignSum a v u)^2) = a^2 + normSq v := by
  induction r generalizing a with
  | zero => simp [affineSignSum, normSq, dot]
  | succ r ih =>
    rw [average_cons]
    simp_rw [affineSignSum_cons]
    rw [ih, ih]
    simp only [normSq, dot, Fin.sum_univ_succ (n := r) (fun i => v i * v i)]
    norm_num [cubeSign]
    <;> ring

theorem coordinate_abs_le_length {d : ℕ} (y : Euclidean d) (i : Fin d) :
    |y i| ≤ Real.sqrt (normSq y) := by
  apply (Real.le_sqrt (abs_nonneg _) (normSq_nonneg _)).2
  rw [sq_abs, pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)

theorem projection_grid_error {d : ℕ} (θ u v : Euclidean d) (δ : ℝ)
    (hθ : normSq θ = 1) (h : ∀ i, |u i-v i| ≤ δ) :
    |absProjection θ u - absProjection θ v| ≤ (d:ℝ)*δ := by
  have hdiff : dot θ u - dot θ v = ∑ i, θ i * (u i-v i) := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
  rw [hdiff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, 1*δ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [hθ] using coordinate_abs_le_length θ i) (h i)
        (abs_nonneg _) (by norm_num)
    _ = _ := by simp

def projectionSigma (r : ℕ) : ℝ := 1 / (4 * Real.sqrt ((2:ℝ)^r * ((r+1:ℕ):ℝ)^3))
def projectionPrecision (r : ℕ) : ℝ := projectionSigma r / 100

theorem projectionPrecision_pos (r : ℕ) : 0 < projectionPrecision r := by
  unfold projectionPrecision projectionSigma
  positivity

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Finset Set Matrix
namespace CapacitatedCoresets

private def errorBall {ι : Type*} [Fintype ι] (v : ι → ℝ) (r : ℝ) :=
  {x : ι → ℝ | average (fun i => |x i-v i|) ≤ r}

private theorem errorBall_volume_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    volume (errorBall v r) ≤ ENNReal.ofReal ((2 * Real.exp 1 * r)^Fintype.card ι) := by
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let B := {x : ι → ℝ | (∑ i, |x i|) ≤ r*N}
  have htrans : errorBall v r = (fun x => x + (-v)) ⁻¹' B := by
    ext x
    change (∑ i, |x i - v i|) / (N : ℝ) ≤ r ↔ ∑ i, |x i + -(v i)| ≤ r * N
    simp only [div_le_iff₀ hNR, sub_eq_add_neg]
  rw [htrans, measure_preimage_add_right]
  have hball := MeasureTheory.volume_sum_rpow_le (ι := ι) (p := 1) (by norm_num) (r*(N:ℝ))
  have hball' : volume B = (ENNReal.ofReal (r*N))^N * ENNReal.ofReal ((2:ℝ)^N / N.factorial) := by
    have hΓ : Real.Gamma (1+1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
    simpa [B, N, Real.Gamma_nat_eq_factorial, hΓ] using hball
  rw [hball', ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : (N:ℝ)^N ≤ (N.factorial:ℝ)*(Real.exp 1)^N := by
    have hh := (div_le_iff₀ (show 0 < (N.factorial : ℝ) by positivity)).1
      (Real.pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N)
    have hex : Real.exp (N:ℝ) = (Real.exp 1)^N := by simpa using Real.exp_nat_mul 1 N
    simpa only [hex, mul_comm] using hh
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))]
  calc
    _ = (2*r)^N * (N:ℝ)^N := by ring
    _ ≤ (2*r)^N * ((N.factorial:ℝ)*(Real.exp 1)^N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private def weightCube (ι : Type*) := Set.pi Set.univ (fun _ : ι => Set.Ioo (1:ℝ) 2)

private theorem weightCube_volume (ι : Type*) [Fintype ι] :
    volume (weightCube ι) = 1 := by
  rw [weightCube, Real.volume_pi_Ioo]
  norm_num

theorem rational_weights_avoid_net {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Z : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hratio : 8 * Real.exp 1 * ρ < σ)
    (hdet : σ^(Fintype.card ι) ≤ |LinearMap.det Z|)
    (net : Finset (ι → ℝ)) (hnet : net.card ≤ 2^Fintype.card ι) :
    ∃ w : ι → ℚ, (∀ i, 1 < (w i : ℝ) ∧ (w i : ℝ) < 2) ∧
      ∀ b ∈ net, 2*ρ < average (fun i => |Z (fun j => (w j : ℝ)) i - b i|) := by
  classical
  let N := Fintype.card ι
  let U := ⋃ b ∈ net, errorBall b (2*ρ)
  have hU : volume U ≤ ENNReal.ofReal ((8 * Real.exp 1 * ρ)^N) := by
    calc
      _ ≤ ∑ b ∈ net, volume (errorBall b (2*ρ)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ net, ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        exact Finset.sum_le_sum fun b _ => errorBall_volume_le b _ (by positivity)
      _ = (net.card : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by simp
      _ ≤ (2:ℝ≥0∞)^N * ENNReal.ofReal ((2 * Real.exp 1 * (2*ρ))^N) := by
        gcongr
        exact_mod_cast hnet
      _ = _ := by
        rw [show (2:ℝ≥0∞)^N = ENNReal.ofReal ((2:ℝ)^N) by simp,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        ring
  have hZ : volume (Z '' weightCube ι) = ENNReal.ofReal |LinearMap.det Z| := by
    rw [Measure.addHaar_image_linearMap, weightCube_volume, mul_one]
  have hlt : volume U < volume (Z '' weightCube ι) := by
    rw [hZ]
    apply hU.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (pow_pos hσ _) hdet)).2
    exact (pow_lt_pow_left₀ hratio (by positivity) (Fintype.card_ne_zero)).trans_le hdet
  have hn : ¬ Z '' weightCube ι ⊆ U := fun h => hlt.not_ge (measure_mono h)
  obtain ⟨_, ⟨w, hw, rfl⟩, hwU⟩ := Set.not_subset.mp hn
  let O := weightCube ι ∩ Z ⁻¹' Uᶜ
  have hopen : IsOpen O := by
    apply IsOpen.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    apply IsOpen.preimage Z.continuous_of_finiteDimensional
    apply isOpen_compl_iff.mpr
    apply net.finite_toSet.isClosed_biUnion
    intro b _
    apply isClosed_le _ continuous_const
    unfold average
    fun_prop
  have hd : DenseRange (fun w : ι → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨w', hw'⟩ := hd.exists_mem_open hopen (show O.Nonempty from ⟨w, hw, hwU⟩)
  refine ⟨w', fun i => hw'.1 i (Set.mem_univ i), ?_⟩
  intro b hb
  apply lt_of_not_ge
  intro h
  exact hw'.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, h⟩⟩)

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
open Finset Matrix
namespace CapacitatedCoresets

private def walshMatrix (r : ℕ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ s => walshCharacter s θ

theorem det_of_walsh_eigenvectors {r : ℕ} (M : Matrix (PatternIndex r) (PatternIndex r) ℝ)
    (e : PatternIndex r → ℝ) (hev : ∀ s θ, (∑ x, M θ x * walshCharacter s x) =
      walshCharacter s θ * e s) : M.det = ∏ s, e s := by
  classical
  let W := walshMatrix r
  have horth : W.transpose * W = Matrix.diagonal (fun _ : PatternIndex r => (2 : ℝ)^r) := by
    ext s t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, walshMatrix,
      walsh_orthogonality, Matrix.diagonal_apply]
  have hW : W.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, hz, mul_zero, Matrix.det_diagonal] at he
    exact (ne_of_gt (Finset.prod_pos (fun _ _ => pow_pos (by norm_num : (0:ℝ)<2) r))) he.symm
  have heigen : M * W = W * Matrix.diagonal e := by
    ext θ s
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact hev s θ
  have he := congrArg Matrix.det heigen
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (Matrix.det W)] at he
  exact mul_right_cancel₀ hW he

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.CellSpectrum
open Finset Real

private def bit (b : Bool) : ℝ := walshBit true b

private theorem bit_sq (b : Bool) : bit b ^ 2 = 1 := by cases b <;> norm_num [bit,walshBit]

def signMean {d : ℕ} (x : PatternIndex d) : ℝ := (∑ i, bit (x i)) / d

def character {d : ℕ} (S : Finset (Fin d)) (x : PatternIndex d) : ℝ := ∏ i ∈ S, bit (x i)

def coefficient {d : ℕ} (f : PatternIndex d → ℝ) (S : Finset (Fin d)) : ℝ :=
  average (fun x => f x * character S x)

def toggle {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :=
  if i∈S then S.erase i else insert i S

theorem character_toggle {d : ℕ} (S : Finset (Fin d)) (i : Fin d) (x : PatternIndex d) :
    character (toggle S i) x = bit (x i)*character S x := by
  classical
  by_cases hi : i∈S
  · rw [toggle,if_pos hi]
    have h : character (S.erase i) x * bit (x i)=character S x := Finset.prod_erase_mul _ _ hi
    rw [← h, ← mul_assoc, mul_comm _ (character (S.erase i) x), mul_assoc, ← sq, bit_sq, mul_one]
  · simp [toggle,hi,character]

theorem abs_character {d : ℕ} (S : Finset (Fin d)) (x : PatternIndex d) : |character S x|=1 := by
  have h (i) : |bit (x i)|=1 := by cases h : x i <;> simp [bit,walshBit]
  simp [character, Finset.abs_prod,h]

theorem abs_signMean_le_one {d : ℕ} (x : PatternIndex d) : |signMean x|≤1 := by
  have h (i) : |bit (x i)|=1 := by cases h : x i <;> simp [bit,walshBit]
  by_cases hd : d=0
  · simp [signMean,hd]
  · rw [signMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),div_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [h])

private theorem character_eq_walsh {d : ℕ} (S : Finset (Fin d)) (x : PatternIndex d) :
    walshCharacter (fun i => decide (i∈S)) x=character S x := by
  classical
  have h (i : Fin d) : walshBit (decide (i∈S)) (x i) = if i∈S then bit (x i) else 1 := by
    by_cases hi : i∈S <;> cases hx : x i <;> simp [hi,bit,walshBit]
  simp [walshCharacter,character,h]

theorem coefficient_abs_signMean {d : ℕ} (S : Finset (Fin d)) :
    coefficient (d:=d) (fun x => |signMean x|) S =
      absoluteSignSum univ S / ((d:ℝ)*2^d) := by
  classical
  let s (i : Fin d) := decide (i∈S)
  have hn : negativeCoords s = S := by ext; simp [s,negativeCoords]
  have h := fullSignSum_walsh s
  rw [hn] at h
  have hb (b : Bool) : walshBit true b=bit b := by cases b <;> rfl
  simp only [hb,s,character_eq_walsh] at h
  unfold coefficient average signMean
  simp only [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),div_mul_eq_mul_div, ← Finset.sum_div]
  rw [h,pattern_card,Nat.cast_pow,Nat.cast_ofNat,div_div]

theorem coefficient_mean_mul {d : ℕ} (f : PatternIndex d → ℝ) (S : Finset (Fin d)) :
    coefficient (fun x => signMean x*f x) S = (∑ i, coefficient f (toggle S i))/d := by
  unfold coefficient average signMean
  simp_rw [character_toggle]
  simp only [Finset.sum_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_div, div_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  · ring

theorem mean_square {d : ℕ} : average (fun x : PatternIndex d => signMean x ^ 2) = 1/d := by
  have he (b : Bool) : cubeSign b * (-1) = bit b := by cases b <;> norm_num [cubeSign,bit,walshBit]
  have h := sign_sum_second_moment d 0 (fun _ => -1)
  change average (fun s : PatternIndex d => ((0:ℝ)+∑ i, cubeSign (s i)*(-1))^2) =
    (0:ℝ)^2+normSq (fun _ : Fin d => (-1:ℝ)) at h
  simp only [he,neg_mul_neg,mul_one,zero_add,zero_pow (by decide : 2≠0),normSq,dot,Finset.sum_const,
    Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h
  unfold average signMean
  simp only [div_pow,← Finset.sum_div]
  unfold average at h
  rw [div_right_comm, h]
  by_cases hd : d=0
  · simp [hd]
  · field_simp

theorem even_coefficient_upper {d k : ℕ} (S : Finset (Fin d)) :
    |coefficient (fun x => signMean x^(k+2)) S| ≤ 1/d := by
  rw [← mean_square (d:=d),coefficient,average,average,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (PatternIndex d)))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul,abs_character,mul_one,abs_pow,pow_add,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_signMean_le_one x))

private theorem constant_coefficient {d : ℕ} (S : Finset (Fin d)) (hS : 0<S.card) :
    coefficient (fun _ => 1) S=0 := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hS
  let s (i : Fin d) := decide (i∈S)
  let z (_ : Fin d) := false
  have hs : s ≠ z := by intro hh; simpa [s,z,hi] using congrFun hh i
  have h := walsh_orthogonality s z
  rw [if_neg hs] at h
  have hz (x : PatternIndex d) : walshCharacter z x=1 := by simp [walshCharacter,z,walshBit]
  simp only [hz,mul_one,s,character_eq_walsh] at h
  simp [coefficient,average,h]

theorem coefficient_power_vanishes {d : ℕ} (k : ℕ) (S : Finset (Fin d)) (h : k<S.card) :
    coefficient (fun x => signMean x ^ k) S=0 := by
  induction k generalizing S with
  | zero => simpa using constant_coefficient S h
  | succ k ih =>
    simp_rw [pow_succ',coefficient_mean_mul]
    have hc (i : Fin d) : k<(toggle S i).card := by
      unfold toggle
      split_ifs with hi
      · rw [Finset.card_erase_of_mem hi]; omega
      · rw [Finset.card_insert_of_notMem hi]; omega
    simp [ih _ (hc _)]

theorem quotient_radial_coefficient (r : ℕ) (s : PatternIndex r) :
    ∃ S : Finset (Fin (r+1)), Even S.card ∧ ∀ F : ℝ → ℝ,
      coefficient (fun x => F |signMean x|) S =
        average (fun u => F (projectionCubeKernel r u) * walshCharacter s u) := by
  obtain ⟨t, he, ht⟩ := antipodal_walsh_extension r s
  refine ⟨negativeCoords t, he, fun F => ?_⟩
  have hc (u : PatternIndex (r+1)) : character (negativeCoords t) u = walshCharacter t u := by
    rw [← character_eq_walsh]
    congr 1
    funext i
    simp [negativeCoords]
  have h := ht (fun x => F (x / ((r+1:ℕ):ℝ)))
  unfold coefficient average signMean projectionCubeKernel
  simp only [hc, bit, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (r+1)), pattern_card,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [h, pow_succ]
  ring

end CapacitatedCoresets.CellSpectrum
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.CellSpectrum
open Finset Real

private def magnitude (n j : ℕ) : ℝ :=
  normalizedCentralBinom j * normalizedCentralBinom (n-j) /
    ((2*(n:ℝ)+2)*n.choose j)

private theorem magnitude_pos {n j : ℕ} (hj : j≤n) : 0<magnitude n j := by
  have hc : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  exact div_pos (mul_pos (normalizedCentralBinom_pos _) (normalizedCentralBinom_pos _))
    (mul_pos (by positivity) hc)

private theorem magnitude_succ {n j : ℕ} (hj : j<n) :
    (2*((n-j:ℕ):ℝ)-1)*magnitude n (j+1) = (2*(j:ℝ)+1)*magnitude n j := by
  let l := n-(j+1)
  have hl : n-j=l+1 := by dsimp [l]; omega
  have hc : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have hcs : 0 < (n.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hbin : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have hbin' : (n.choose (j+1):ℝ) = (n.choose j:ℝ)*((l:ℝ)+1)/((j:ℝ)+1) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [hl] using hbin
  have hj' : normalizedCentralBinom (j+1) =
      ((j:ℝ)+1/2)*normalizedCentralBinom j/((j:ℝ)+1) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using normalizedCentralBinom_recurrence j
  have hl' : normalizedCentralBinom (l+1) =
      ((l:ℝ)+1/2)*normalizedCentralBinom l/((l:ℝ)+1) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using normalizedCentralBinom_recurrence l
  unfold magnitude
  rw [hl,hj',hl',hbin']
  change (2*((l+1:ℕ):ℝ)-1)*(_*normalizedCentralBinom l/_) = _
  push_cast
  field_simp
  <;> ring

private theorem magnitude_neighbors {n j : ℕ} (hj : j<n) :
    magnitude n (j+1) ≤ (2*(n:ℝ)+2)*magnitude n j ∧
      magnitude n j ≤ (2*(n:ℝ)+2)*magnitude n (j+1) := by
  have h := magnitude_succ hj
  have hn : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1≤n by omega)
  rw [Nat.cast_sub hj.le] at h
  have h₀ := (magnitude_pos hj.le).le
  have h₁ := (magnitude_pos hj).le
  constructor
  · exact calc
      _ ≤ (2*((n:ℝ)-j)-1)*magnitude n (j+1) := le_mul_of_one_le_left h₁ (by linarith)
      _ = _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h₀
  · exact calc
      _ ≤ (2*(j:ℝ)+1)*magnitude n j := le_mul_of_one_le_left h₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = _ := h.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) j]) h₁

private theorem first_magnitude {n : ℕ} (hn : 4≤n) :
    1/(2*(n:ℝ)+2)^2 ≤ magnitude n 0 := by
  have hc : (4:ℝ)^n ≤ (n:ℝ)*n.centralBinom := by exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le
  have hpos : (0:ℝ)<4^n := by positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCB : (0:ℝ)≤n.centralBinom := by positivity
  simp only [magnitude,normalizedCentralBinom, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.centralBinom_zero, pow_zero, div_one, one_mul]
  field_simp
  nlinarith only [hc,mul_nonneg hCB (show 0≤(n:ℝ)+2 by positivity)]

private theorem magnitude_level {n j : ℕ} (S : Finset (Fin (2*n+2))) (hs : S.card=2*j+2) :
    |coefficient (fun x => |signMean x|) S|=magnitude n j := by
  rw [coefficient_abs_signMean]
  push_cast
  rw [full_cube_coefficient n j S hs, abs_div, abs_mul, abs_mul, abs_pow]
  simpa [magnitude, abs_of_nonneg (normalizedCentralBinom_pos _).le,
    abs_of_nonneg (show 0≤(2*(n:ℝ)+2)*n.choose j by positivity)]

theorem coefficient_abs_level_lower {n : ℕ} (hn : 4≤n) (S : Finset (Fin (2*n+2)))
    (hpos : 0<S.card) (he : Even S.card) :
    1/(2*(n:ℝ)+2)^S.card ≤ |coefficient (fun x => |signMean x|) S| := by
  obtain ⟨j,hj⟩ : ∃ j, S.card=2*j+2 := by obtain ⟨m,hm⟩ := he; exact ⟨m-1,by omega⟩
  have hSn : S.card≤2*n+2 := by simpa using card_le_univ S
  rw [magnitude_level S hj,hj]
  have hle : j≤n := by omega
  clear hj hSn hpos he S
  induction j with
  | zero => simpa using first_magnitude hn
  | succ j ih =>
    let D := 2*(n:ℝ)+2
    have hD : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hprev := ih (by omega)
    have hh := (magnitude_neighbors (show j<n by omega)).2
    have hs : 1/D^(2*j+2) ≤ D*magnitude n (j+1) := hprev.trans hh
    have ha : 1/D^(2*j+2) / D ≤ magnitude n (j+1) :=
      (div_le_iff₀ (by linarith : 0<D)).mpr (by simpa [mul_comm] using hs)
    apply le_trans _ ha
    rw [div_div,← pow_succ]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hD (by omega)

theorem coefficient_power_relative {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : Finset (Fin (2*n+2))) (hpos : 0 < S.card) (he : Even S.card) :
    |coefficient (fun x => signMean x ^ (k+2)) S| ≤
      (2*(n:ℝ)+2)^(k+1) * |coefficient (fun x => |signMean x|) S| := by
  let D : ℝ := 2*(n:ℝ)+2
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD₀ : 0 < D := by linarith
  by_cases hs : k+2 < S.card
  · rw [coefficient_power_vanishes _ _ hs, abs_zero]
    positivity
  have hlow := coefficient_abs_level_lower hn S hpos he
  change 1 / D^S.card ≤ _ at hlow
  have hle : 1/D^(k+2) ≤ 1/D^S.card :=
    one_div_le_one_div_of_le (pow_pos hD₀ _) (pow_le_pow_right₀ hD (by omega))
  have hupper := even_coefficient_upper (k := k) S
  push_cast at hupper
  apply hupper.trans
  change 1/D ≤ D^(k+1) * _
  calc
    1/D = D^(k+1) * (1/D^(k+2)) := by rw [pow_succ D (k+1)]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hle.trans hlow) (pow_nonneg hD₀.le _)

private theorem coefficient_dominated_by_mean {d : ℕ} (S : Finset (Fin d)) :
    |coefficient (fun x => |signMean x|) S| ≤ average (fun x : PatternIndex d => |signMean x|) := by
  unfold coefficient average
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_abs, abs_character, mul_one, le_refl]

theorem coefficient_neighbor_relative {n : ℕ} (hn : 4 ≤ n)
    (S T : Finset (Fin (2*n+2))) (hs : Even S.card) (ht : Even T.card)
    (hst : S.card ≤ T.card+2) (hts : T.card ≤ S.card+2) :
    |coefficient (fun x => |signMean x|) T| ≤
      (2*(n:ℝ)+2)^2 * |coefficient (fun x => |signMean x|) S| := by
  let D := 2*(n:ℝ)+2
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hD₂ : 1 ≤ D^2 := one_le_pow₀ hD
  have hDD : D ≤ D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (by linarith : 0 ≤ D)]
  have hDpos : 0 < D := by linarith
  change _ ≤ D^2 * _
  by_cases hS : S.card = 0
  · rw [card_eq_zero.mp hS]
    apply (coefficient_dominated_by_mean T).trans
    simp only [coefficient, character, prod_empty, mul_one]
    have h₀ := average_nonneg (fun x : PatternIndex (2*n+2) => abs_nonneg (signMean x))
    rw [abs_of_nonneg h₀]
    exact le_mul_of_one_le_left h₀ hD₂
  by_cases hT : T.card = 0
  · have htwo : S.card = 2 := by obtain ⟨j,hj⟩ := hs; omega
    have h := coefficient_abs_level_lower hn S (by omega) hs
    rw [htwo] at h
    have h₁ := (div_le_iff₀ (pow_pos hDpos 2)).mp h
    apply (coefficient_dominated_by_mean T).trans
    have hh := average_mono (fun x : PatternIndex (2*n+2) => abs_signMean_le_one x)
    rw [average_const] at hh
    exact hh.trans (by simpa only [mul_comm] using h₁)
  obtain ⟨j,hj⟩ : ∃ j, S.card=2*j+2 := by obtain ⟨a,ha⟩ := hs; exact ⟨a-1, by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, T.card=2*l+2 := by obtain ⟨a,ha⟩ := ht; exact ⟨a-1, by omega⟩
  rw [magnitude_level S hj, magnitude_level T hl]
  have hsmax : S.card ≤ 2*n+2 := by simpa using card_le_univ S
  have htmax : T.card ≤ 2*n+2 := by simpa using card_le_univ T
  have h₀ := (magnitude_pos (show j ≤ n by omega)).le
  rcases lt_trichotomy l j with h | h | h
  · obtain rfl : j=l+1 := by omega
    exact (magnitude_neighbors (show l<n by omega)).2.trans (mul_le_mul_of_nonneg_right hDD h₀)
  · subst l; exact le_mul_of_one_le_left h₀ hD₂
  · obtain rfl : l=j+1 := by omega
    exact (magnitude_neighbors (show j<n by omega)).1.trans (mul_le_mul_of_nonneg_right hDD h₀)

end CapacitatedCoresets.CellSpectrum
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.CellSpectrum
open Finset Real

private theorem toggle_card_cases {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    (toggle S i).card + 1 = S.card ∨ (toggle S i).card = S.card + 1 := by
  unfold toggle
  split_ifs with hi
  · left
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  · exact Or.inr (card_insert_of_notMem hi)

theorem coefficient_odd_power_relative {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    (S : Finset (Fin (2*n+2))) (hS : Even S.card) :
    |coefficient (fun x => |signMean x|^(2*j+1)) S| ≤
      (2*(n:ℝ)+2)^(2*j) * |coefficient (fun x => |signMean x|) S| := by
  let D := 2*(n:ℝ)+2
  have hD : 0 < D := by dsimp [D]; positivity
  have havg (v : Fin (2*n+2) → ℝ) {b : ℝ} (hv : ∀ i, |v i| ≤ b) :
      |(∑ i, v i)/((2*n+2:ℕ):ℝ)| ≤ b := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _), div_le_iff₀ (by positivity)]
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hv i)).trans _)
    simp [mul_comm]
  induction j generalizing S with
  | zero => simp
  | succ j ih =>
    let f (x : PatternIndex (2*n+2)) := |signMean x|^(2*j+1)
    have hfun (x : PatternIndex (2*n+2)) :
        |signMean x|^(2*(j+1)+1) = signMean x*(signMean x*f x) := by
      rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add, sq_abs]
      dsimp [f]
      ring
    simp_rw [hfun, coefficient_mean_mul]
    apply havg
    intro i
    apply havg
    intro l
    let T := toggle (toggle S i) l
    have h₁ := toggle_card_cases S i
    have h₂ := toggle_card_cases (toggle S i) l
    have ht : Even T.card := by
      dsimp [T]
      rw [Nat.even_iff] at hS ⊢
      omega
    have hnbr := coefficient_neighbor_relative hn S T hS ht
      (by dsimp [T]; omega) (by dsimp [T]; omega)
    change |coefficient f T| ≤ D^(2*(j+1)) * _
    calc
      _ ≤ D^(2*j) * |coefficient (fun x => |signMean x|) T| := ih T ht
      _ ≤ D^(2*j) * (D^2 * _) := mul_le_mul_of_nonneg_left hnbr (pow_nonneg hD.le _)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 2*j+2=2*(j+1) by omega]

theorem coefficient_abs_power_relative {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : Finset (Fin (2*n+2))) (hpos : 0 < S.card) (hS : Even S.card) :
    |coefficient (fun x => |signMean x|^(k+2)) S| ≤
      (2*(n:ℝ)+2)^(k+1) * |coefficient (fun x => |signMean x|) S| := by
  rcases Nat.even_or_odd (k+2) with he | ho
  · simp_rw [he.pow_abs]
    exact coefficient_power_relative hn k S hpos hS
  · obtain ⟨j,hj⟩ := ho
    have h : 2*j = k+1 := by omega
    simpa only [hj, h] using coefficient_odd_power_relative hn j S hS

end CapacitatedCoresets.CellSpectrum
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.CellSpectrum
open Finset Real

private theorem binomial_response_hasSum (α x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => Ring.choose α k * x^k) ((1+x)^α) := by
  have hball : x ∈ Metric.eball (0:ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hx
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum hball

private theorem binomial_coefficients_bound (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |Ring.choose α k| ≤ C * 2^k := by
  have hs := (binomial_response_hasSum α (1/2) (by norm_num)).summable.abs
  let C := ∑' k : ℕ, |Ring.choose α k * (1/2:ℝ)^k|
  have hb (k : ℕ) : |Ring.choose α k * (1/2:ℝ)^k| ≤ C :=
    hs.le_tsum k (fun j _ => abs_nonneg _)
  have h₁ := hb 0
  simp only [Ring.choose_zero_right, pow_zero, mul_one, abs_one] at h₁
  refine ⟨C, by linarith, fun k => ?_⟩
  have h := hb k
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^k), div_pow, one_pow,
    mul_one_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

private theorem coefficient_hasSum {d : ℕ} (S : Finset (Fin d))
    (f : ℕ → PatternIndex d → ℝ) (g : PatternIndex d → ℝ)
    (h : ∀ x, HasSum (fun k => f k x) (g x)) :
    HasSum (fun k => coefficient (f k) S) (coefficient g S) := by
  exact (hasSum_sum (s := univ) (fun x _ => (h x).mul_right (character S x))).div_const _

private theorem abs_power_all_levels {n : ℕ} (hn : 4 ≤ n) (k : ℕ)
    (S : Finset (Fin (2*n+2))) (he : Even S.card) :
    |coefficient (fun x => |signMean x|^(k+2)) S| ≤
      (2*(n:ℝ)+2)^(k+1) * |coefficient (fun x => |signMean x|) S| := by
  by_cases hs : 0 < S.card
  · exact coefficient_abs_power_relative hn k S hs he
  have hS : S = ∅ := card_eq_zero.mp (by omega)
  subst S
  simp only [coefficient, character, prod_empty, mul_one]
  rw [abs_of_nonneg (average_nonneg (fun _ => by positivity)),
    abs_of_nonneg (average_nonneg (fun _ => abs_nonneg _))]
  apply (average_mono (g := fun x => |signMean x|) _).trans
  · apply le_mul_of_one_le_left (average_nonneg (fun _ => abs_nonneg _))
    apply one_le_pow₀
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · intro x
    rw [pow_succ]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_signMean_le_one _))

private theorem coefficient_smul {d : ℕ} (a : ℝ) (f : PatternIndex d → ℝ) (S : Finset (Fin d)) :
    coefficient (fun x => a*f x) S = a*coefficient f S := by
  simp only [coefficient, average, mul_assoc, ← mul_sum, mul_div_assoc]

private theorem coefficient_sub {d : ℕ} (f g : PatternIndex d → ℝ) (S : Finset (Fin d)) :
    coefficient (fun x => f x-g x) S = coefficient f S - coefficient g S := by
  simp only [coefficient, average, sub_mul, sum_sub_distrib, sub_div]

theorem real_power_spectral_stability (α : ℝ) (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 4 ≤ n → ∀ θ : ℝ, 0 < θ →
      θ*(2*(n:ℝ)+2) ≤ κ → ∀ S : Finset (Fin (2*n+2)), Even S.card →
      α*θ/2 * |coefficient (fun x => |signMean x|) S| ≤
        |coefficient (fun x => 1-(1-θ*|signMean x|)^α) S| := by
  obtain ⟨C,hC,hchoose⟩ := binomial_coefficients_bound α
  refine ⟨min (1/4) (α/(16*C)), lt_min (by norm_num) (by positivity), ?_⟩
  intro n hn θ hθ hscale S he
  let D := 2*(n:ℝ)+2
  let a (x : PatternIndex (2*n+2)) := |signMean x|
  let f (x : PatternIndex (2*n+2)) := 1-(1-θ*a x)^α
  let c (k : ℕ) := Ring.choose α (k+2)*(-θ)^(k+2)
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hq : θ*D ≤ 1/4 := hscale.trans (min_le_left _ _)
  have hsmall : θ*D*(16*C) ≤ α := (le_div_iff₀ (by positivity)).mp (hscale.trans (min_le_right _ _))
  have hθ₁ : θ < 1 := by linarith [mul_le_mul_of_nonneg_left hD hθ.le]
  have hseries (x : PatternIndex (2*n+2)) :
      HasSum (fun k => c k * a x^(k+2)) (α*θ*a x - f x) := by
    have hx : |(-θ)*a x| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hθ, abs_of_nonneg (abs_nonneg (signMean x))]
      exact (mul_le_of_le_one_right hθ.le (abs_signMean_le_one x)).trans_lt hθ₁
    have hh := (hasSum_nat_add_iff' 2).mpr (binomial_response_hasSum α _ hx)
    have hid : ((1 + -θ*a x)^α - ∑ i ∈ range 2, Ring.choose α i*((-θ)*a x)^i) =
        α*θ*a x-f x := by
      simp only [sum_range_succ, sum_range_zero, Ring.choose_zero_right, Ring.choose_one_right,
        pow_zero, pow_one, mul_one, zero_add, neg_mul, ← sub_eq_add_neg, f]
      ring
    rw [hid] at hh
    simpa only [c, mul_pow, mul_assoc] using hh
  have hsum := coefficient_hasSum S _ _ hseries
  simp_rw [coefficient_sub, coefficient_smul] at hsum
  let V := 4*C*θ^2*D*|coefficient a S|
  have hterm (k : ℕ) :
      |c k * coefficient (fun x => a x^(k+2)) S| ≤ V*(1/2:ℝ)^k := by
    have hc : |c k| ≤ (C*2^(k+2))*θ^(k+2) := by
      dsimp only [c]
      rw [abs_mul, abs_pow, abs_neg, abs_of_pos hθ]
      exact mul_le_mul_of_nonneg_right (hchoose _) (by positivity)
    have ha := abs_power_all_levels hn k S he
    rw [abs_mul]
    apply (mul_le_mul hc ha (abs_nonneg _) (by positivity)).trans
    have hrat : 2*θ*D ≤ 1/2 := by linarith
    calc
      _ = V * (2*θ*D)^k := by dsimp only [V,D,a]; rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 2*θ*D) hrat k) (by dsimp [V,D]; positivity)
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left V
  norm_num at hgeom
  have hu := hasSum_le (fun i => (le_abs_self _).trans (hterm i)) hsum hgeom
  have hl := hasSum_le (fun i => (neg_le_abs _).trans (hterm i)) hsum.neg hgeom
  have htail : |α*θ*coefficient a S - coefficient f S| ≤ V*2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hab := abs_sub_abs_le_abs_sub (α*θ*coefficient a S) (coefficient f S)
  rw [abs_mul, abs_of_pos (mul_pos hα hθ)] at hab
  have hbudget := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hθ.le (abs_nonneg (coefficient a S)))
  change _ ≤ |coefficient f S|
  dsimp only [V] at htail
  linarith

end CapacitatedCoresets.CellSpectrum
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets.CellSpectrum
open Finset Real Matrix

def responseMatrix (r : ℕ) (F : ℝ → ℝ) : Matrix (PatternIndex r) (PatternIndex r) ℝ :=
  fun θ x => F (absProjection (cubeRep r θ) (cubeRep r x)) / (2:ℝ)^r

theorem responseMatrix_det (r : ℕ) (F : ℝ → ℝ) :
    (responseMatrix r F).det =
      ∏ s, average (fun u => F (projectionCubeKernel r u) * walshCharacter s u) := by
  apply det_of_walsh_eigenvectors
  intro s θ
  have hk (x : PatternIndex r) :
      absProjection (cubeRep r θ) (cubeRep r x) = projectionCubeKernel r (cubeXor θ x) := by
    rw [absProjection, cubeRep_dot_xor]; rfl
  simp only [responseMatrix, hk, div_mul_eq_mul_div, ← sum_div, average, pattern_card,
    Nat.cast_pow, Nat.cast_ofNat]
  have h := walsh_convolution_diagonalization (fun x => F (projectionCubeKernel r x)) s θ
  rw [h, mul_div_assoc]

theorem responseMatrix_real_power_det_lower (α : ℝ) (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 4 ≤ n → ∀ θ : ℝ, 0 < θ →
      θ*(2*(n:ℝ)+2) ≤ κ →
      (α*θ/2 * projectionSigma (2*n+1))^(2^(2*n+1)) ≤
        |(responseMatrix (2*n+1) (fun t => 1-(1-θ*t)^α)).det| := by
  obtain ⟨κ,hκ,hstab⟩ := real_power_spectral_stability α hα
  refine ⟨κ,hκ,fun n hn θ hθ hscale => ?_⟩
  let r := 2*n+1
  let F (t : ℝ) := 1-(1-θ*t)^α
  have heig (s : PatternIndex r) :
      α*θ/2 * projectionSigma r ≤ |average (fun u => F (projectionCubeKernel r u)*walshCharacter s u)| := by
    obtain ⟨S,he,hS⟩ := quotient_radial_coefficient r s
    have ha := hS id
    have h := hstab n hn θ hθ hscale S he
    rw [← hS F]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show coefficient (fun x => |signMean x|) S =
      average (fun u => projectionCubeKernel r u * walshCharacter s u) from ha]
    unfold average
    simpa [projectionSigma,r,pattern_card,add_assoc] using projection_walsh_eigenvalue_lower n s
  rw [responseMatrix_det, abs_prod]
  have h := prod_le_prod (s := (univ : Finset (PatternIndex r)))
    (f := fun _ => α*θ/2 * projectionSigma r)
    (fun _ _ => by unfold projectionSigma; positivity) (fun s _ => heig s)
  simpa only [prod_const, card_univ, pattern_card, r, F] using h

theorem real_power_cell_avoids_net (α : ℝ) (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 4 ≤ n → ∀ θ : ℝ, 0 < θ →
      θ*(2*(n:ℝ)+2) ≤ κ →
      ∀ net : Finset (PatternIndex (2*n+1) → ℝ), net.card ≤ 2^(2^(2*n+1)) →
      ∃ w : PatternIndex (2*n+1) → ℚ, (∀ i, 1 < (w i:ℝ) ∧ (w i:ℝ) < 2) ∧
        ∀ v ∈ net, α*θ*projectionPrecision (2*n+1) <
          average (fun i => |(responseMatrix (2*n+1) (fun t => 1-(1-θ*t)^α)).mulVec
            (fun j => (w j:ℝ)) i - v i|) := by
  obtain ⟨κ,hκ,hdet⟩ := responseMatrix_real_power_det_lower α hα
  refine ⟨κ,hκ,fun n hn θ hθ hscale net hnet => ?_⟩
  let r := 2*n+1
  let M := responseMatrix r (fun t => 1-(1-θ*t)^α)
  let σ := α*θ/2 * projectionSigma r
  have hσ : 0 < σ := by dsimp [σ,projectionSigma]; positivity
  have hd : σ^Fintype.card (PatternIndex r) ≤ |LinearMap.det M.toLin'| := by
    rw [LinearMap.det_toLin', pattern_card]
    exact hdet n hn θ hθ hscale
  have hratio : 8*Real.exp 1*(σ/100) < σ := by
    have hh := mul_lt_mul_of_pos_right Real.exp_one_lt_three hσ
    linarith
  obtain ⟨w,hw,hv⟩ := rational_weights_avoid_net M.toLin' σ (σ/100) hσ (by positivity)
    hratio hd net (by simpa only [pattern_card] using hnet)
  refine ⟨w,hw,fun v hmem => ?_⟩
  have h := hv v hmem
  rw [show 2*(σ/100) = α*θ*projectionPrecision r by dsimp [σ,projectionPrecision]; ring] at h
  exact h

end CapacitatedCoresets.CellSpectrum
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real Set

private theorem cell_power_lipschitz (p : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ Icc (1/2 : ℝ) 9, ∀ y ∈ Icc (1/2 : ℝ) 9,
      |x^p-y^p| ≤ L * |x-y| := by
  let B := max ((1/2:ℝ)^(p-1)) ((9:ℝ)^(p-1))
  have hB : 0 ≤ B := (Real.rpow_nonneg (by norm_num : 0 ≤ (9:ℝ)) _).trans (le_max_right _ _)
  refine ⟨1+|p| *B, by positivity, ?_⟩
  intro x hx y hy
  have hd (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) : HasDerivAt (fun t : ℝ => t^p) (p*u^(p-1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hu.1)))
  have hb (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) : u^(p-1) ≤ B := by
    rcases le_total 0 (p-1) with h | h
    · exact (Real.rpow_le_rpow (by linarith [hu.1]) hu.2 h).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 h).trans (le_max_left _ _)
  have hder (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) 9) :
      ‖deriv (fun t : ℝ => t^p) u‖ ≤ 1+|p| *B := by
    rw [(hd u hu).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
    linarith [mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg p)]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hder (convex_Icc (1/2 : ℝ) 9) hy hx

theorem cell_increment_base_lipschitz (α : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1/2 →
      ∀ a ∈ Icc (1:ℝ) 8, ∀ b ∈ Icc (1:ℝ) 8,
        |(a^α-(a-h)^α) - (b^α-(b-h)^α)| ≤ L*h*|a-b| := by
  obtain ⟨K,hK,hpow⟩ := cell_power_lipschitz (α-1)
  let F (h x : ℝ) := x^α - (x-h)^α
  refine ⟨1+|α| *K, by positivity, ?_⟩
  intro h hh hh₁ a ha b hb
  have hd (u : ℝ) (hu : u ∈ Icc (1:ℝ) 8) :
      HasDerivAt (F h) (α*(u^(α-1)-(u-h)^(α-1))) u := by
    have hu' : u ≠ 0 := by linarith [hu.1]
    have hv : u-h ≠ 0 := by linarith [hu.1]
    have h₁ := Real.hasDerivAt_rpow_const (p := α) (Or.inl hu')
    have h₂ := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hv)).comp u ((hasDerivAt_id u).sub_const h)
    simpa [F, Function.comp_def, mul_sub] using h₁.fun_sub h₂
  have hder (u : ℝ) (hu : u ∈ Icc (1:ℝ) 8) :
      ‖deriv (F h) u‖ ≤ (1+|α| *K)*h := by
    rw [(hd u hu).deriv, Real.norm_eq_abs, abs_mul]
    have hbnd := hpow u ⟨by linarith [hu.1],by linarith [hu.2]⟩
      (u-h) ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [sub_sub_cancel, abs_of_nonneg hh] at hbnd
    linarith [mul_le_mul_of_nonneg_left hbnd (abs_nonneg α)]
  simpa only [F, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hder (convex_Icc 1 8) hb ha

theorem cell_scaled_increment_lipschitz (α : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 2 ≤ R →
      ∀ a ∈ Icc (1:ℝ) 8, ∀ b ∈ Icc (1:ℝ) 8,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      |R*(a^α-(a-t/R)^α) - R*(b^α-(b-u/R)^α)| ≤ L*(|a-b|+|t-u|) := by
  obtain ⟨A,hA,hbase⟩ := cell_increment_base_lipschitz α
  obtain ⟨B,hB,hpow⟩ := cell_power_lipschitz α
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  intro R hR a ha b hb t ht u hu
  have hR₀ : 0 < R := by linarith
  have hhalf (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : v/R ≤ 1/2 :=
    (div_le_iff₀ hR₀).mpr (by linarith [hv.2])
  have ht₀ := div_nonneg ht.1 hR₀.le
  have hu₀ := div_nonneg hu.1 hR₀.le
  have h₁ := hbase (t/R) ht₀ (hhalf t ht) a ha b hb
  have h₂ := hpow (b-u/R) ⟨by linarith [hb.1,hhalf u hu],by linarith [hb.2]⟩
    (b-t/R) ⟨by linarith [hb.1,hhalf t ht],by linarith [hb.2]⟩
  rw [show b-u/R-(b-t/R) = (t-u)/R by ring, abs_div, abs_of_pos hR₀] at h₂
  rw [← mul_sub, abs_mul, abs_of_pos hR₀]
  have hid : a^α-(a-t/R)^α-(b^α-(b-u/R)^α) =
      (a^α-(a-t/R)^α-(b^α-(b-t/R)^α)) + ((b-u/R)^α-(b-t/R)^α) := by ring
  rw [hid]
  apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hR₀.le).trans
  calc
    _ = A*t*|a-b| + B*|t-u| := by field_simp
    _ ≤ max A B * |a-b| + max A B * |t-u| := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact (mul_le_of_le_one_right hA.le ht.2).trans (le_max_left _ _)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    _ = _ := by ring

end CapacitatedCoresets
end
end

section
noncomputable section
attribute [local instance] Classical.propDecidable

open scoped BigOperators

namespace CapacitatedCoresets

def Lemma11_3GeneralStatement : Prop :=
  ∀ z : ℝ, 1 ≤ z → ∃ c₀ κ C ell₀ : ℝ,
    0 < c₀ ∧ c₀ < 1 / 64 ∧ 0 < κ ∧ 2 ≤ C ∧ 4 ≤ ell₀ ∧
    ∃ d₀ : ℕ, 8 ≤ d₀ ∧ ∀ r : ℕ, Even (r + 1) → d₀ ≤ r + 1 →
    ∀ ell δ A : ℝ, ell₀ ≤ ell → 0 < δ → δ ≤ κ / (r + 1 : ℕ) →
    2 * ell ^ 2 ≤ A → A ≤ 4 * ell ^ 2 → ∀ J : ℕ, 1 ≤ J →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧
      CellHardness r (z / 2) ell c₀ (4 * J * Fintype.card (PatternIndex r))
        (cellForcedError r (z / 2) ell δ A) (cellThreshold C J r δ)
        (cellTarget r (z / 2) ell δ A w)

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}
theorem measurement_dot_bound {V : Type*} [Fintype V] (x y : V → ℝ) {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : normSq x ≤ R^2) (hy : normSq y ≤ S^2) :
    |dot x y| ≤ R*S := by
  have hc : (dot x y)^2 ≤ normSq x*normSq y := by
    simpa only [dot,normSq,← sq] using sum_mul_sq_le_sq_mul_sq (univ : Finset V) x y
  have h := hc.trans (mul_le_mul hx hy (normSq_nonneg y) (sq_nonneg R))
  have hr := mul_nonneg hR hS
  rw [← mul_pow] at h
  exact le_of_sq_le_sq (by simpa [sq_abs] using h) hr

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q D r s : ℕ}

end CapacitatedCoresets
namespace CapacitatedCoresets
open Finset
variable {B q : ℕ}

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

theorem bounded_parameter_net {X I T : Type*} [Fintype I] (param : X → I → ℝ)
    (response : X → T → ℝ) {B η ρ : ℝ} (_hB : 0 ≤ B) (hη : 0 < η)
    (hp : ∀ x i, |param x i| ≤ B)
    (hclose : ∀ x y, (∀ i, |param x i-param y i| ≤ η) →
      ∀ t, |response x t-response y t| ≤ ρ) :
    ∃ net : Finset (T → ℝ), net.card ≤ (⌊2*B/η⌋₊+1)^Fintype.card I ∧
      ∀ x, ∃ v ∈ net, ∀ t, |response x t-v t| ≤ ρ := by
  classical
  let L := ⌊2*B/η⌋₊+1
  let code (x : X) (i : I) : Fin L :=
    ⟨⌊(param x i+B)/η⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hp x i)).2]) hη.le))⟩
  let rep (q : I → Fin L) : T → ℝ :=
    if h : ∃ x, code x = q then response h.choose else 0
  refine ⟨univ.image rep, ?_, fun x => ⟨rep (code x), mem_image_of_mem _ (mem_univ _), ?_⟩⟩
  · simpa [L, Fintype.card_fun] using card_image_le (s := univ) (f := rep)
  · have hex : ∃ y, code y = code x := ⟨x,rfl⟩
    dsimp only [rep]
    rw [dif_pos hex]
    apply hclose
    intro i
    have hbounds (y : X) :
        ((code y i).val:ℝ)*η ≤ param y i+B ∧
        param y i+B < (((code y i).val:ℝ)+1)*η := by
      have h := (abs_le.mp (hp y i)).1
      exact ⟨(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (by linarith) hη.le)),
        (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)⟩
    have h := hbounds hex.choose
    rw [hex.choose_spec] at h
    obtain ⟨hlo,hhi⟩ := hbounds x
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

structure CellNetAtom (r : ℕ) where
  w : ℝ
  b : ℝ
  u : Euclidean (r+1)
  weight_mem : w ∈ Set.Icc (0:ℝ) 1
  base_mem : b ∈ Set.Icc (1:ℝ) 8
  vector_bound : normSq u ≤ (1/2:ℝ)^2

def CellNetAtom.response {r : ℕ} (p : CellNetAtom r) (α R : ℝ) (v : PatternIndex r) : ℝ :=
  p.w * (R * (p.b^α-(p.b-2*absProjection (cubeRep r v) p.u / R)^α))

theorem cell_list_net (α : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r m : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ η : ℝ, 0 < η →
      ∃ net : Finset (PatternIndex r → ℝ),
        net.card ≤ (⌊16/η⌋₊+1)^((r+3)*m) ∧
        ∀ p : Fin m → CellNetAtom r, ∃ v ∈ net, ∀ s,
          |(∑ i, (p i).response α R s)-v s| ≤ m*L*(2+2*((r+1:ℕ):ℝ))*η := by
  obtain ⟨L,hL,hreg⟩ := cell_scaled_increment_lipschitz α
  refine ⟨L,hL,fun r m R hR η hη => ?_⟩
  let param (p : Fin m → CellNetAtom r) (i : Fin m × (Bool ⊕ Fin (r+1))) : ℝ :=
    match i.2 with
    | .inl false => (p i.1).w
    | .inl true => (p i.1).b
    | .inr a => (p i.1).u a
  let H (b t : ℝ) := R*(b^α-(b-t/R)^α)
  let t (p : CellNetAtom r) (s : PatternIndex r) := 2*absProjection (cubeRep r s) p.u
  have ht (p : CellNetAtom r) (s : PatternIndex r) : t p s ∈ Set.Icc (0:ℝ) 1 := by
    have h := measurement_dot_bound (cubeRep r s) p.u (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 1/2) (by simp [cubeRep_normSq]) p.vector_bound
    exact ⟨by dsimp [t,absProjection]; positivity, by dsimp [t,absProjection]; linarith⟩
  have hmag (p : CellNetAtom r) (s : PatternIndex r) : |H p.b (t p s)| ≤ L := by
    have h := hreg R hR p.b p.base_mem p.b p.base_mem (t p s) (ht p s) 0 (by constructor <;> norm_num)
    simp only [sub_self, abs_zero, zero_add, zero_div, sub_zero, mul_zero,
      abs_of_nonneg (ht p s).1] at h
    exact h.trans (mul_le_of_le_one_right hL.le (ht p s).2)
  have hparam (p : Fin m → CellNetAtom r) (i : Fin m × (Bool ⊕ Fin (r+1))) :
      |param p i| ≤ 8 := by
    rcases i with ⟨j,b|a⟩
    · cases b
      · exact (abs_le.mpr ⟨by linarith [(p j).weight_mem.1], by linarith [(p j).weight_mem.2]⟩)
      · exact abs_le.mpr ⟨by linarith [(p j).base_mem.1], (p j).base_mem.2⟩
    · change |(p j).u a| ≤ 8
      apply (coordinate_abs_le_length _ _).trans
      exact (sqrt_le_iff).mpr ⟨by norm_num, (p j).vector_bound.trans (by norm_num)⟩
  obtain ⟨net,hcard,hnet⟩ := bounded_parameter_net (ρ := (m:ℝ)*L*(2+2*((r+1:ℕ):ℝ))*η) param
    (fun p s => ∑ i, (p i).response α R s) (by norm_num : (0:ℝ) ≤ 8) hη hparam (by
      intro p q hall s
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i : Fin m, L*(2+2*((r+1:ℕ):ℝ))*η := by
          apply sum_le_sum
          intro i _
          have hw := hall (i, Sum.inl false)
          have hb := hall (i, Sum.inl true)
          change |(p i).w-(q i).w| ≤ η at hw
          change |(p i).b-(q i).b| ≤ η at hb
          have hu := projection_grid_error (cubeRep r s) (p i).u (q i).u η (cubeRep_normSq r s)
            (fun a => hall (i,Sum.inr a))
          have hdelta : |t (p i) s-t (q i) s| ≤ 2*((r+1:ℕ):ℝ)*η := by
            dsimp only [t]; rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
            linarith
          have hdiff := hreg R hR _ (p i).base_mem _ (q i).base_mem _ (ht (p i) s) _ (ht (q i) s)
          change |H _ _-H _ _| ≤ _ at hdiff
          change |(p i).w*H (p i).b (t (p i) s)-(q i).w*H (q i).b (t (q i) s)| ≤ _
          rw [show (p i).w*H (p i).b (t (p i) s)-(q i).w*H (q i).b (t (q i) s) =
            ((p i).w-(q i).w)*H (p i).b (t (p i) s) +
            (q i).w*(H (p i).b (t (p i) s)-H (q i).b (t (q i) s)) by ring]
          apply (abs_add_le _ _).trans
          rw [abs_mul ((p i).w-(q i).w), abs_mul (q i).w, abs_of_nonneg (q i).weight_mem.1]
          have h₁ := mul_le_mul hw (hmag (p i) s) (abs_nonneg _) hη.le
          have h₂ := mul_le_of_le_one_left (abs_nonneg (H (p i).b (t (p i) s)-H (q i).b (t (q i) s))) (q i).weight_mem.2
          linarith [mul_le_mul_of_nonneg_left (add_le_add hb hdelta) hL.le]
        _ = _ := by simp; ring)
  refine ⟨net, ?_, hnet⟩
  norm_num [Fintype.card_prod, Fintype.card_sum, Nat.mul_comm m, Nat.add_comm, Nat.add_assoc] at hcard ⊢
  exact hcard

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real Matrix

theorem cellTarget_responseMatrix (r : ℕ) (α R δ A : ℝ) (hA : 0 < A)
    (hθ : 0 ≤ 2*R*δ/A) (hθ₁ : 2*R*δ/A ≤ 1) (w : PatternIndex r → ℚ) (s : PatternIndex r) :
    cellTarget r α R δ A w (cubeRep r s) = (2:ℝ)^r*A^α/2 *
      (CellSpectrum.responseMatrix r (fun t => 1-(1-(2*R*δ/A)*t)^α)).mulVec
        (fun i => (w i:ℝ)) s := by
  let θ := 2*R*δ/A
  have hAθ : A*θ = 2*R*δ := by dsimp [θ]; field_simp
  unfold cellTarget Matrix.mulVec dotProduct CellSpectrum.responseMatrix
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  let t := absProjection (cubeRep r s) (cubeRep r x)
  have hcomm : absProjection (cubeRep r x) (cubeRep r s) = t := congrArg abs (dot_comm _ _)
  have ht : t ≤ 1 := by
    have h := measurement_dot_bound (cubeRep r s) (cubeRep r x) (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 1) (by simp [cubeRep_normSq]) (by simp [cubeRep_normSq])
    simpa only [t, absProjection, mul_one] using h
  have hbase : 0 ≤ 1-θ*t := sub_nonneg.mpr ((mul_le_of_le_one_right hθ ht).trans hθ₁)
  rw [hcomm, show A-2*R*δ*t = A*(1-θ*t) by rw [mul_sub, ← mul_assoc, hAθ]; ring,
    Real.mul_rpow hA.le hbase]
  change _ = _ * (((1-(1-θ*t)^α)/(2:ℝ)^r)*(w x:ℝ))
  field_simp

theorem cell_representative_list {r m : ℕ} {α R W : ℝ} (hR : 2 ≤ R) (hW : 0 < W)
    (Y : Type) [Fintype Y] (hm : Fintype.card Y ≤ m) (weight β : Y → ℝ)
    (u : Y → Euclidean (r+1)) (hw : ∀ y, 0 ≤ weight y) (htot : ∑ y, weight y ≤ W)
    (had : ∀ y, CellAdmissible r R (1/128) (β y) (u y)) :
    ∃ p : Fin m → CellNetAtom r, ∀ s,
      (∑ y, weight y * evenKernel α R (β y) (u y) (cubeRep r s)) =
        (W*(R^2)^α/(2*R)) * ∑ i, (p i).response α R s := by
  classical
  have hR₀ : 0 < R := by linarith
  let a (y : Y) : CellNetAtom r := {
    w := weight y / W
    b := β y / R^2
    u := u y
    weight_mem := ⟨div_nonneg (hw _) hW.le, (div_le_one hW).mpr
      ((single_le_sum (fun i _ => hw i) (mem_univ y)).trans htot)⟩
    base_mem := ⟨(one_le_div (by positivity)).mpr (had y).1,
      (div_le_iff₀ (by positivity)).mpr (had y).2.1⟩
    vector_bound := (had y).2.2.trans (by norm_num) }
  let z : CellNetAtom r := ⟨0,1,0, by constructor <;> norm_num, by constructor <;> norm_num,
    by simp [normSq,dot]⟩
  let e := Fintype.equivFin Y
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Fin.addCases (fun i => a (e.symm i)) (fun _ : Fin j => z), fun s => ?_⟩
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  have hz : z.response α R s = 0 := by simp [z,CellNetAtom.response]
  rw [hz,sum_const_zero,add_zero,← e.sum_comp (fun i => (a (e.symm i)).response α R s),mul_sum]
  apply sum_congr rfl
  intro y _
  rw [Equiv.symm_apply_apply]
  let t := 2*absProjection (cubeRep r s) (u y)
  have ht : t ≤ 1 := by
    have h := measurement_dot_bound (cubeRep r s) (u y) (by norm_num : (0:ℝ) ≤ 1)
      (by norm_num : (0:ℝ) ≤ 1/2) (by simp [cubeRep_normSq]) (a y).vector_bound
    dsimp [t,absProjection]; linarith
  have htn : 0 ≤ β y/R^2 - t/R := by
    have h := (a y).base_mem.1
    change 1 ≤ β y/R^2 at h
    have hh : t/R ≤ 1 := (div_le_one hR₀).mpr (by linarith)
    linarith
  have heq : β y - 2*R*|dot (u y) (cubeRep r s)| = R^2*(β y/R^2-t/R) := by
    dsimp [t,absProjection]
    rw [dot_comm (u y)]
    field_simp
  change weight y * ((β y^α - (β y-2*R*|dot (u y) (cubeRep r s)|)^α)/2) =
    _ * ((weight y/W)*(R*((β y/R^2)^α-(β y/R^2-t/R)^α)))
  rw [heq,Real.mul_rpow (sq_nonneg R) htn,
    Real.div_rpow ((sq_nonneg R).trans (had y).1) (sq_nonneg R)]
  have hp : 0 < (R^2)^α := Real.rpow_pos_of_pos (by positivity) _
  field_simp

end CapacitatedCoresets
end
end

section
noncomputable section
namespace CapacitatedCoresets
open Real

theorem cell_net_entropy (r J : ℕ) {δ C : ℝ} (hδ : 0 < δ)
    (hQ : 2 ≤ C*J*(2:ℝ)^r*((r+1:ℕ):ℝ)/δ) :
    let Q := C*J*(2:ℝ)^r*((r+1:ℕ):ℝ)/δ
    let M := cellThreshold C J r δ
    (M:ℝ) ≤ (2:ℝ)^r ∧
      (⌊16/(1/Q^8)⌋₊+1)^((r+3)*M) ≤ 2^(2^r) := by
  intro Q M
  let d : ℝ := (r+1:ℕ)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.le_add_left 1 r
  have hQ₀ : 0 < Q := by change 2 ≤ Q at hQ; linarith
  have hlog : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
  have hlog₂ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog₀ : 0 < Real.log Q := by linarith
  have hden : 1 ≤ 100*d*Real.log Q := by
    nlinarith [mul_le_mul hd (show 1/2 ≤ Real.log Q by linarith) (by norm_num) (by linarith : 0 ≤ d)]
  have hm : (M:ℝ) ≤ (2:ℝ)^r/(100*d*Real.log Q) := by
    unfold M cellThreshold cellLog
    rw [pattern_card, Nat.cast_pow, Nat.cast_ofNat]
    exact Nat.floor_le (by apply div_nonneg (by positivity); change 0 ≤ 100*d*Real.log Q; linarith)
  have hbudget := (le_div_iff₀ (by linarith : 0 < 100*d*Real.log Q)).mp hm
  refine ⟨hm.trans (div_le_self (by positivity) hden), ?_⟩
  let L := ⌊16/(1/Q^8)⌋₊+1
  have hL : (L:ℝ) ≤ Q^13 := by
    have hf := Nat.floor_le (show 0 ≤ 16/(1/Q^8) by positivity)
    rw [div_div_eq_mul_div, div_one] at hf
    have h₅ : (2:ℝ)^5 ≤ Q^5 := pow_le_pow_left₀ (by norm_num) hQ 5
    have h₈ : 1 ≤ Q^8 := one_le_pow₀ (by linarith : 1 ≤ Q)
    have hprod := mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ Q^8)
    dsimp [L]; push_cast
    rw [div_div_eq_mul_div, div_one]
    rw [show (13:ℕ)=5+8 by decide, pow_add]
    linarith
  have hL₀ : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hl := Real.log_le_log hL₀ hL
  rw [Real.log_pow] at hl
  have hd₃ : ((r+3:ℕ):ℝ) ≤ 3*d := by dsimp [d]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) r]
  change L^((r+3)*M) ≤ 2^(2^r)
  have hreal : (L:ℝ)^((r+3)*M) ≤ (2:ℝ)^(2^r:ℕ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h₁ := mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (r+3)) (Nat.cast_nonneg M))
    have h₂ := mul_le_mul_of_nonneg_right hd₃ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hlog₀.le)
    have h₃ := mul_le_mul_of_nonneg_left hlog₂ (by positivity : 0 ≤ (2:ℝ)^r)
    norm_num only [Nat.cast_ofNat] at h₁
    calc
      _ ≤ ((r+3:ℕ):ℝ)*M*(13*Real.log Q) := h₁
      _ ≤ 39*(d*(M*Real.log Q)) := by linarith only [h₂]
      _ ≤ (2:ℝ)^r*(1/2) := by
        have hpos := mul_nonneg (by linarith : 0 ≤ d) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hlog₀.le)
        linarith only [hpos,hbudget]
      _ ≤ _ := h₃
  exact_mod_cast hreal

theorem cell_net_accuracy (r J m : ℕ) {α δ L C : ℝ} (hα : 0 < α)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 < L) (hC : 2 ≤ C)
    (hK : 25600*L ≤ C*α) (hJ : 1 ≤ J) (hm : (m:ℝ) ≤ (2:ℝ)^r) :
    let d : ℝ := (r+1:ℕ)
    let Q := C*J*(2:ℝ)^r*d/δ
    (m:ℝ)*L*(2+2*d)*(1/Q^8) * (16*J) ≤ α*δ*projectionPrecision r := by
  intro d Q
  let N : ℝ := 2^r
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Nat.le_add_left 1 r
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hCQ : C*J*N*d ≤ Q := by
    apply (le_div_iff₀ hδ).mpr
    exact mul_le_of_le_one_right (by dsimp [N,d]; positivity) hδ₁
  have hQN : N ≤ Q := le_trans (by
    calc N = 1*1*N*1 := by ring
         _ ≤ C*J*N*d := by gcongr <;> linarith) hCQ
  have hQd : d ≤ Q := le_trans (by
    calc d = 1*1*1*d := by ring
         _ ≤ C*J*N*d := by gcongr <;> linarith) hCQ
  have hQ : 1 ≤ Q := hN.trans hQN
  have hs : sqrt (N*d^3) ≤ N*d^2 := by
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    have hmul : 1 ≤ N*d := one_le_mul_of_one_le_of_one_le hN hd
    have h := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ N*d^3)
    linarith
  have hsmall : N*d^2 ≤ Q^7 := by
    calc
      _ ≤ Q*Q^2 := by gcongr
      _ = Q^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hQ (by decide)
  have heq : δ*Q=C*J*N*d := by dsimp [Q,N,d]; field_simp
  have hprod := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ α*δ*Q)
  have hcap := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (J:ℝ)*N^2*d^3)
  have hpre : ((m:ℝ)*L*(2+2*d)*(16*J))*(400*sqrt (N*d^3)) ≤
      (N*L*(4*d)*(16*J))*(400*(N*d^2)) := by
    change (m:ℝ) ≤ N at hm
    gcongr
    linarith
  have hfinal : ((m:ℝ)*L*(2+2*d)*(16*J))*(400*sqrt (N*d^3)) ≤ α*δ*Q^8 := by
    apply hpre.trans
    calc
      _ ≤ α*δ*Q*(N*d^2) := by rw [mul_assoc α δ Q, heq]; linarith only [hcap]
      _ ≤ _ := by linarith only [hprod]
  have hroot : 0 < sqrt (N*d^3) := by positivity
  change _ ≤ α*δ*(1/(4*sqrt (N*d^3))/100)
  have hQ₀ : 0 < Q := by linarith
  field_simp
  rw [mul_comm N (d^3)] at hfinal
  linarith only [hfinal]

end CapacitatedCoresets
end
end

section
noncomputable section
open scoped BigOperators
namespace CapacitatedCoresets
open Finset Real

private theorem cell_forced_error_scale (r : ℕ) (hd : 10 ≤ r+1) {α R δ A : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hδ : 0 < δ) (hA : 0 < A) :
    cellForcedError r α R δ A ≤
      ((2:ℝ)^r*A^α/2) * (α*(2*R*δ/A)*projectionPrecision r/2) := by
  let d : ℝ := (r+1:ℕ)
  let N : ℝ := 2^r
  have hN : 0 < N := by dsimp [N]; positivity
  have hd' : 10 ≤ d := by dsimp only [d]; exact_mod_cast hd
  have hd₃ : 8 ≤ sqrt (d^3) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ (by norm_num) hd' 3]
  have hsN := Real.sqrt_pos.mpr hN
  have hsd : 0 < sqrt (d^3) := by linarith
  have hσ : sqrt N/(100*d^3) ≤ N*(1/(4*sqrt (N*d^3))/100)/2 := by
    rw [Real.sqrt_mul hN.le, ← Real.sq_sqrt (show 0 ≤ d^3 by positivity), ← Real.sq_sqrt hN.le]
    simp only [Real.sqrt_sq hsN.le, Real.sqrt_sq hsd.le]
    field_simp
    linarith only [hd₃]
  have hsignal : 0 ≤ cellSignal α R δ A := by unfold cellSignal; positivity
  have h := mul_le_mul_of_nonneg_left hσ hsignal
  unfold cellSignal at h
  rw [Real.rpow_sub hA,Real.rpow_one] at h
  simp only [cellForcedError, cellSignal, Real.rpow_sub hA, Real.rpow_one, pattern_card,
    Nat.cast_pow, Nat.cast_ofNat, projectionPrecision, projectionSigma]
  change α*R*δ*(A^α/A)*sqrt N/(100*d^3) ≤ N*A^α/2*(α*(2*R*δ/A)*(1/(4*sqrt (N*d^3))/100)/2)
  calc
    _ = α*R*δ*(A^α/A)*(sqrt N/(100*d^3)) := by ring
    _ ≤ α*R*δ*(A^α/A)*(N*(1/(4*sqrt (N*d^3))/100)/2) := h
    _ = _ := by ring

private theorem cell_scale_budget {R δ A α N J : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hA : 0 < A) (hα : 0 < α) (hN : 0 < N) (hJ : 0 < J)
    (hl : R^2 ≤ A) (hu : A ≤ 4*R^2) :
    (4*J*N*(R^2)^α/(2*R)) * δ ≤ (N*A^α/2)*(2*R*δ/A)*(8*J) := by
  have hpow := Real.rpow_le_rpow (sq_nonneg R) hl hα.le
  field_simp
  have hAα := Real.rpow_pos_of_pos hA α
  have hh := mul_le_mul hu hpow (Real.rpow_nonneg (sq_nonneg R) α) (by positivity)
  linarith only [hh]

private theorem cell_error_triangle {I : Type*} [Fintype I] [Nonempty I]
    (x y v : I → ℝ) {gap e : ℝ} (hsep : gap < average (fun i => |x i-v i|))
    (hclose : ∀ i, |y i-v i| ≤ e) (he : e ≤ gap/2) :
    gap/2 < average (fun i => |x i-y i|) := by
  have h := average_mono (f := fun i => |x i-v i|) (g := fun i => |x i-y i|+e) (by
    intro i
    have h := abs_add_le (x i-y i) (y i-v i)
    rw [sub_add_sub_cancel] at h
    linarith [hclose i])
  rw [average_add,average_const] at h
  linarith

theorem lemma11_3_general : Lemma11_3GeneralStatement := by
  classical
  intro z hz
  let α := z/2
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨κ₀,hκ₀,hseparate⟩ := CellSpectrum.real_power_cell_avoids_net α hα
  obtain ⟨L,hL,hcover⟩ := cell_list_net α
  let C := max 2 (25600*L/α)
  have hC : 2 ≤ C := le_max_left _ _
  have hK : 25600*L ≤ C*α := (div_le_iff₀ hα).mp (le_max_right _ _)
  refine ⟨1/128,min 1 κ₀,C,4,by norm_num,by norm_num,lt_min zero_lt_one hκ₀,hC,le_rfl,
    10,by decide,?_⟩
  intro r he hd R δ A hR hδ hδub hAl hAu J hJ
  obtain ⟨k,hk⟩ := he
  let n := k-1
  have hr : r=2*n+1 := by dsimp [n]; omega
  subst r
  let r := 2*n+1
  let d : ℝ := (r+1:ℕ)
  let N : ℝ := 2^r
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hd' : 10 ≤ d := by dsimp only [d]; exact_mod_cast hd
  have hR₀ : 0 < R := by linarith
  have hA : 0 < A := by linarith [sq_pos_of_pos hR₀]
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hd₀ : 0 < d := by linarith
  have hδd : δ*d ≤ min 1 κ₀ := (le_div_iff₀ hd₀).mp hδub
  have hδ₁ : δ ≤ 1 := by
    have h := hδd.trans (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ d by linarith) hδ.le]
  let θ := 2*R*δ/A
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθδ : θ ≤ δ := by
    apply (div_le_iff₀ hA).mpr
    have hh : 2*R ≤ A := by nlinarith only [hAl,mul_nonneg hR₀.le (show 0 ≤ R-1 by linarith)]
    linarith [mul_le_mul_of_nonneg_right hh hδ.le]
  have hscale : θ*(2*(n:ℝ)+2) ≤ κ₀ := by
    have hdEq : d = 2*(n:ℝ)+2 := by dsimp [d,r]; push_cast; ring
    rw [← hdEq]
    exact (mul_le_mul_of_nonneg_right hθδ hd₀.le).trans (hδd.trans (min_le_right _ _))
  let Q := C*J*N*d/δ
  let M := cellThreshold C J r δ
  have hQ : 2 ≤ Q := by
    apply (le_div_iff₀ hδ).mpr
    calc
      2*δ ≤ 2*1*1*1 := by linarith
      _ ≤ C*J*N*d := by gcongr <;> linarith
  have hQ₀ : 0 < Q := by linarith
  let η := 1/Q^8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨hm,hcard⟩ := cell_net_entropy r J hδ hQ
  obtain ⟨net,hncard,hnet⟩ := hcover r M R (by linarith) η hη
  have hacc := cell_net_accuracy r J M hα hδ hδ₁ hL hC hK hJ hm
  let T := N*A^α/2
  let W := 4*(J:ℝ)*N
  let U := W*(R^2)^α/(2*R)
  have hW : 0 < W := by dsimp [W]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  let B := U/T
  have hB : 0 < B := div_pos hU hT
  let net' := net.image (fun v s => B*v s)
  have hncard' : net'.card ≤ 2^(2^r) :=
    (card_image_le (f := fun v s => B*v s)).trans (hncard.trans hcard)
  obtain ⟨w,hw,hgap⟩ := hseparate n (by dsimp [n]; omega) θ hθ hscale net' hncard'
  refine ⟨w,hw,?_⟩
  intro Y inst hsize weight β u hw₀ htot had
  change Fintype.card Y ≤ M at hsize
  have htot' : ∑ i, weight i ≤ W := by
    simpa only [W,N,r,pattern_card,Nat.cast_pow,Nat.cast_ofNat] using htot
  obtain ⟨p,hp⟩ := cell_representative_list (α := α) (by linarith : 2 ≤ R)
    hW Y hsize weight β u hw₀ htot' had
  obtain ⟨v,hv,hvclose⟩ := hnet p
  let X := (CellSpectrum.responseMatrix r (fun t => 1-(1-θ*t)^α)).mulVec (fun i => (w i:ℝ))
  let Y' (s : PatternIndex r) := B*(∑ i, (p i).response α R s)
  let E := (M:ℝ)*L*(2+2*d)*η
  have hclose (s : PatternIndex r) : |Y' s-B*v s| ≤ B*E := by
    change |B*_-B*_| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (hvclose s) hB.le
  have hbound : B*E ≤ (α*θ*projectionPrecision r)/2 := by
    have hρ := projectionPrecision_pos r
    have h := cell_scale_budget hR₀ hδ hA hα (show 0 < N by linarith)
      (show 0 < (J:ℝ) by linarith) (show R^2 ≤ A by linarith [sq_nonneg R]) hAu
    change U*δ ≤ T*θ*(8*J) at h
    change E*(16*J) ≤ α*δ*projectionPrecision r at hacc
    have h₁ := mul_le_mul_of_nonneg_left hacc hU.le
    have h₂ := mul_le_mul_of_nonneg_right h (mul_nonneg hα.le hρ.le)
    have hh : (U*E)*(16*J) ≤ (T*(α*θ*projectionPrecision r)/2)*(16*J) := by
      linarith only [h₁,h₂]
    have hh' := le_of_mul_le_mul_right hh (by positivity : (0:ℝ) < 16*J)
    change U/T*E ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    linarith only [hh']
  have hsep := cell_error_triangle X Y' (fun s => B*v s)
    (hgap _ (mem_image_of_mem _ hv)) hclose hbound
  have htarget := cellTarget_responseMatrix r α R δ A hA hθ.le (hθδ.trans hδ₁) w
  have herr (s : PatternIndex r) :
      |(∑ i, weight i * evenKernel α R (β i) (u i) (cubeRep r s)) -
        cellTarget r α R δ A w (cubeRep r s)| = T*|X s-Y' s| := by
    rw [hp, htarget, abs_sub_comm]
    change |T*X s - U*(∑ i, (p i).response α R s)| = _
    have hid : U*(∑ i, (p i).response α R s) = T*Y' s := by
      dsimp [Y',B]; field_simp
    rw [hid,← mul_sub,abs_mul,abs_of_pos hT]
  have havg : average (fun s => T*|X s-Y' s|) = T*average (fun s => |X s-Y' s|) := by
    simp only [average,← mul_sum,mul_div_assoc]
  calc
    _ ≤ T*(α*θ*projectionPrecision r/2) := cell_forced_error_scale r hd hα hR₀ hδ hA
    _ < T*average (fun s => |X s-Y' s|) := mul_lt_mul_of_pos_left hsep hT
    _ = _ := havg.symm.trans (congrArg average (funext herr)).symm

end CapacitatedCoresets
end
end

open CapacitatedCoresets
theorem solution : ∀ z : ℝ, 1 ≤ z → ∃ c₀ κ C ell₀ : ℝ,
    0 < c₀ ∧ c₀ < 1 / 64 ∧ 0 < κ ∧ 2 ≤ C ∧ 4 ≤ ell₀ ∧
    ∃ d₀ : ℕ, 8 ≤ d₀ ∧ ∀ r : ℕ, Even (r + 1) → d₀ ≤ r + 1 →
    ∀ ell δ A : ℝ, ell₀ ≤ ell → 0 < δ → δ ≤ κ / (r + 1 : ℕ) →
    2 * ell ^ 2 ≤ A → A ≤ 4 * ell ^ 2 → ∀ J : ℕ, 1 ≤ J →
    ∃ w : PatternIndex r → ℚ,
      (∀ x, 1 < (w x : ℝ) ∧ (w x : ℝ) < 2) ∧
      CellHardness r (z / 2) ell c₀ (4 * J * Fintype.card (PatternIndex r))
        (cellForcedError r (z / 2) ell δ A) (cellThreshold C J r δ)
        (cellTarget r (z / 2) ell δ A w) :=
  CapacitatedCoresets.lemma11_3_general
