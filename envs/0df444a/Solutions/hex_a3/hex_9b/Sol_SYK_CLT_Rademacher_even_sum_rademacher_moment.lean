-- Prove2me | solution 1 for SYK.CLT.Rademacher.even_sum_rademacher_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:58.818159+00:00
-- url     : https://prove2.me/submissions/47bc1ee4-7e4f-4142-b007-52c34e8f94b2

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Theorems.hex_d5.hex_48.Thm_SYK_CLT_Rademacher_radE_const_mul
public import Theorems.hex_fc.hex_5d.Thm_SYK_CLT_Rademacher_radE_sum
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open Finset Real
open SYK.GaussianChaos
namespace SYK.CLT.Rademacher
private lemma rad_pow (b : Bool) (j : ℕ) : rad b ^ j = if Even j then 1 else rad b := by
  have h2 : rad b ^ 2 = 1 := by cases b <;> simp [rad]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos ⟨m, rfl⟩, ← two_mul, pow_mul, h2, one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), pow_succ, pow_mul, h2, one_pow, one_mul]
private lemma chaos_eq_sum_interactionIndex (N q : ℕ) (ε : Fin N → Bool) :
    chaos N q ε =
      ∑ I : InteractionIndex N q, ∏ x ∈ I.1, rad (ε x) := by
  classical
  unfold chaos
  simpa only [InteractionIndex] using
    (Finset.sum_subtype ((Finset.univ : Finset (Fin N)).powersetCard q)
      (fun I => by simp) (fun I => ∏ x ∈ I, rad (ε x)))
private lemma interactionMonomial_eq_vertexProduct (N q : ℕ)
    (α : InteractionIndex N q → ℕ) (ε : Fin N → Bool) :
    (∏ I : InteractionIndex N q,
        (∏ x ∈ I.1, rad (ε x)) ^ α I) =
      ∏ x : Fin N, rad (ε x) ^ (∑ I with x ∈ I.1, α I) := by
  classical
  calc
    (∏ I : InteractionIndex N q,
        (∏ x ∈ I.1, rad (ε x)) ^ α I) =
        ∏ I : InteractionIndex N q,
          ∏ x : Fin N, if x ∈ I.1 then rad (ε x) ^ α I else 1 := by
            apply Finset.prod_congr rfl
            intro I _
            rw [← Finset.prod_filter]
            simp_rw [← Finset.prod_pow]
            simp
    _ = ∏ x : Fin N,
          ∏ I : InteractionIndex N q,
            if x ∈ I.1 then rad (ε x) ^ α I else 1 := by
          rw [Finset.prod_comm]
    _ = ∏ x : Fin N, rad (ε x) ^ (∑ I with x ∈ I.1, α I) := by
          apply Finset.prod_congr rfl
          intro x _
          rw [← Finset.prod_filter]
          simp only [← Finset.prod_pow_eq_pow_sum]
private lemma radE_vertexProduct (N : ℕ) (m : Fin N → ℕ) :
    radE N (fun ε => ∏ x, rad (ε x) ^ m x) =
      if ∀ x, Even (m x) then 1 else 0 := by
  classical
  unfold radE
  rw [← Fintype.prod_sum (fun x b => rad b ^ m x)]
  by_cases h : ∀ x, Even (m x)
  · rw [if_pos h]
    have hs : ∀ x : Fin N, ∑ b : Bool, rad b ^ m x = 2 := by
      intro x
      rw [show ∑ b : Bool, rad b ^ m x = (2 : ℝ) by
        simp [rad_pow, h x]]
    simp_rw [hs]
    simp [Finset.prod_const]
  · rw [if_neg h]
    push Not at h
    obtain ⟨x, hx⟩ := h
    have hodd : Odd (m x) := Nat.not_even_iff_odd.mp hx
    have hz : ∑ b : Bool, rad b ^ m x = 0 := by
      simp [rad, hodd.neg_one_pow]
    rw [Finset.prod_eq_zero (Finset.mem_univ x) hz, mul_zero]
open scoped Classical in
/-- The expectation of an interaction monomial is one exactly for the even
multi-indices selected by the Clifford sign rule, and zero otherwise. -/
private lemma radE_interactionMonomial (N q : ℕ)
    (α : InteractionIndex N q → ℕ) :
    radE N (fun ε =>
      ∏ I : InteractionIndex N q,
        (∏ x ∈ I.1, rad (ε x)) ^ α I) =
      if IsEvenMultiIndex α then 1 else 0 := by
  classical
  have hfun : (fun ε : Fin N → Bool => ∏ I : InteractionIndex N q,
      (∏ x ∈ I.1, rad (ε x)) ^ α I) =
      fun ε => ∏ x : Fin N, rad (ε x) ^ (∑ I with x ∈ I.1, α I) := by
    funext ε
    exact interactionMonomial_eq_vertexProduct N q α ε
  rw [hfun]
  have h := radE_vertexProduct N (fun x => ∑ I with x ∈ I.1, α I)
  by_cases he : IsEvenMultiIndex α
  · have he' : ∀ x : Fin N, Even (∑ I with x ∈ I.1, α I) := he
    simpa [he, he'] using h
  · have he' : ¬ ∀ x : Fin N, Even (∑ I with x ∈ I.1, α I) := he
    simpa [he, he'] using h
open scoped Classical in
/-- Multinomial expansion of the `r`-th moment, with the Rademacher
orthogonality rule already applied. -/
private theorem radE_chaos_pow_eq_sum_multinomial_even (N q r : ℕ) :
    radE N (fun ε => chaos N q ε ^ r) =
      ∑ α ∈ (multiIndicesOfDegree (ι := InteractionIndex N q) r).filter IsEvenMultiIndex,
        (Nat.multinomial Finset.univ α : ℝ) := by
  classical
  let w : (Fin N → Bool) → InteractionIndex N q → ℝ :=
    fun ε I => ∏ x ∈ I.1, rad (ε x)
  have hindices :
      Finset.piAntidiag (Finset.univ : Finset (InteractionIndex N q)) r =
        multiIndicesOfDegree (ι := InteractionIndex N q) r := by
    ext α
    rw [Finset.mem_piAntidiag, mem_multiIndicesOfDegree]
    constructor
    · intro h
      simpa using h.1
    · intro h
      exact ⟨by simpa using h, by simp⟩
  have hexpand (ε : Fin N → Bool) :
      chaos N q ε ^ r =
        ∑ α ∈ multiIndicesOfDegree (ι := InteractionIndex N q) r,
          (Nat.multinomial Finset.univ α : ℝ) * ∏ I, w ε I ^ α I := by
    rw [chaos_eq_sum_interactionIndex]
    have h := Finset.sum_pow_eq_sum_piAntidiag
      (Finset.univ : Finset (InteractionIndex N q)) (w ε) r
    simpa only [hindices] using h
  rw [show (fun ε => chaos N q ε ^ r) = fun ε =>
      ∑ α ∈ multiIndicesOfDegree (ι := InteractionIndex N q) r,
        (Nat.multinomial Finset.univ α : ℝ) * ∏ I, w ε I ^ α I by
      funext ε
      exact hexpand ε]
  rw [radE_sum]
  simp_rw [radE_const_mul]
  dsimp [w]
  simp_rw [radE_interactionMonomial]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
end SYK.CLT.Rademacher
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher
open scoped Classical
namespace SYK.CLT.Rademacher
theorem _root_.solution (N q r : ℕ) :
    (∑ α ∈ (multiIndicesOfDegree (ι := InteractionIndex N q) r).filter IsEvenMultiIndex,
      (∏ I : InteractionIndex N q, ((α I).factorial : ℝ))⁻¹) =
      ((r.factorial : ℝ)⁻¹ * radE N (fun ε => chaos N q ε ^ r)) := by
  classical
  rw [radE_chaos_pow_eq_sum_multinomial_even, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [Finset.mem_filter, mem_multiIndicesOfDegree] at hα
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (InteractionIndex N q)) α
  rw [hα.1] at hspec
  have hspecR :
      (∏ I : InteractionIndex N q, ((α I).factorial : ℝ)) *
        (Nat.multinomial Finset.univ α : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast hspec
  have hprod : (∏ I : InteractionIndex N q, ((α I).factorial : ℝ)) ≠ 0 := by
    positivity
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith
end SYK.CLT.Rademacher
