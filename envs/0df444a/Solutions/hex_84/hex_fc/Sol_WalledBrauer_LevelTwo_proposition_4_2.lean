-- Prove2me | solution 1 for WalledBrauer.LevelTwo.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:47:54.77299+00:00
-- url     : https://prove2.me/submissions/aba0971c-4cd9-4d13-b0b9-cf08cfca96b2

import Mathlib
import Definitions.hex_cb.hex_0f.Def_WalledBrauer_LevelTwo_Setting

namespace P2M_84fc51d4

open Polynomial
open scoped IsMulCommutative

theorem root_eig {B : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B] (x₀ : B) (a : ℂ)
    (ha : (minpoly ℂ x₀).IsRoot a) : ∃ v : B, v ≠ 0 ∧ x₀ * v = a • v := by
  have hint : IsIntegral ℂ x₀ := IsIntegral.of_finite ℂ x₀
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hmon : r.Monic := (monic_X_sub_C a).of_mul_monic_left (hr ▸ minpoly.monic hint)
  refine ⟨aeval x₀ r, ?_, ?_⟩
  · exact minpoly.aeval_ne_zero_of_dvdNotUnit_minpoly hint hmon
      ⟨hmon.ne_zero, X - C a, not_isUnit_X_sub_C a, by rw [hr, mul_comm]⟩
  · have h := minpoly.aeval ℂ x₀
    rw [hr, map_mul] at h
    simp only [map_sub, aeval_X, aeval_C] at h
    rw [sub_mul, sub_eq_zero] at h
    rw [h, Algebra.smul_def]

theorem unit_of {B : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B] (x₀ : B) (f : ℂ[X])
    (hf : ∀ a : ℂ, (minpoly ℂ x₀).IsRoot a → f.eval a ≠ 0) :
    ∃ z ∈ Algebra.adjoin ℂ {x₀}, z * aeval x₀ f = 1 ∧ aeval x₀ f * z = 1 := by
  have hcop : IsCoprime f (minpoly ℂ x₀) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    by_cases h : (minpoly ℂ x₀).IsRoot a
    · left
      rw [coe_aeval_eq_eval]
      exact hf a h
    · right
      rw [coe_aeval_eq_eval]
      exact h
  obtain ⟨u, w, huw⟩ := hcop
  have key : aeval x₀ u * aeval x₀ f = 1 := by
    have := congrArg (aeval x₀) huw
    rw [map_add, map_mul, map_mul, minpoly.aeval, mul_zero, add_zero, map_one] at this
    exact this
  refine ⟨aeval x₀ u, aeval_mem_adjoin_singleton ℂ x₀, key, ?_⟩
  rw [← map_mul, mul_comm, map_mul, key]

theorem sqrt_part {B : Type*} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B] (x₀ : B)
    (p : ℂ[X]) (hp : ∀ a : ℂ, (minpoly ℂ x₀).IsRoot a → p.eval a ≠ 0) :
    ∃ z ∈ Algebra.adjoin ℂ {x₀}, z * z = aeval x₀ p := by
  have hint : IsIntegral ℂ x₀ := IsIntegral.of_finite ℂ x₀
  have hμ0 : minpoly ℂ x₀ ≠ 0 := minpoly.ne_zero hint
  let S : Finset ℂ := (minpoly ℂ x₀).roots.toFinset
  let r : ℂ → ℂ := fun a => Classical.choose (IsAlgClosed.exists_eq_mul_self (p.eval a))
  have hr : ∀ a, p.eval a = r a * r a := fun a =>
    Classical.choose_spec (IsAlgClosed.exists_eq_mul_self (p.eval a))
  let q : ℂ[X] := Lagrange.interpolate S id r
  have hq : ∀ a ∈ S, q.eval a = r a := fun a ha => by
    exact Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) ha
  have hroot : ∀ a, (minpoly ℂ x₀).IsRoot a → a ∈ S := fun a ha => by
    simp only [S, Multiset.mem_toFinset, mem_roots hμ0]
    exact ha
  have hdvd : minpoly ℂ x₀ ∣ (q ^ 2 - p) ^ (minpoly ℂ x₀).roots.card := by
    have hprod : ((minpoly ℂ x₀).roots.map fun a => X - C a).prod = minpoly ℂ x₀ :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (minpoly.monic hint)
        IsAlgClosed.card_roots_eq_natDegree
    have hpow : (q ^ 2 - p) ^ (minpoly ℂ x₀).roots.card =
        ((minpoly ℂ x₀).roots.map fun _ => q ^ 2 - p).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate]
    rw [hpow]
    conv_lhs => rw [← hprod]
    apply Multiset.prod_dvd_prod_of_dvd
    intro a ha
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, hq a (hroot a ((mem_roots hμ0).mp ha)), hr a]
    ring
  let A := Algebra.adjoin ℂ ({x₀} : Set B)
  let x : A := ⟨aeval x₀ q, aeval_mem_adjoin_singleton ℂ x₀⟩
  let u : A := ⟨aeval x₀ p, aeval_mem_adjoin_singleton ℂ x₀⟩
  let P : A[X] := X ^ 2 - C u
  have hnil : IsNilpotent (aeval x P) := by
    refine ⟨(minpoly ℂ x₀).roots.card, ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    have h1 : aeval x₀ ((q ^ 2 - p) ^ (minpoly ℂ x₀).roots.card) = 0 := by
      rw [hk, map_mul, minpoly.aeval, zero_mul]
    apply Subtype.ext
    simp only [P, map_sub, map_pow, aeval_X, aeval_C] at h1 ⊢
    simpa [x, u] using h1
  have hunit : IsUnit (aeval x (derivative P)) := by
    obtain ⟨z, hz, h1, h2⟩ := unit_of x₀ (q + q) (fun a ha => by
      rw [eval_add, hq a (hroot a ha), ← two_mul]
      have : r a ≠ 0 := by
        intro h0; apply hp a ha; rw [hr a, h0, mul_zero]
      exact mul_ne_zero two_ne_zero this)
    have hd : aeval x (derivative P) = ⟨aeval x₀ (q + q), aeval_mem_adjoin_singleton ℂ x₀⟩ := by
      apply Subtype.ext
      simp [P, x]
      rw [add_mul, one_mul]
    rw [hd]
    exact ⟨⟨_, ⟨z, hz⟩, Subtype.ext h2, Subtype.ext h1⟩, rfl⟩
  obtain ⟨s, ⟨-, hs⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hnil hunit
  refine ⟨(s : B), s.2, ?_⟩
  have hsu : s * s = u := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hs
    rw [← pow_two]
    simpa using hs
  have := congrArg Subtype.val hsu
  simpa [u] using this

end P2M_84fc51d4

open WalledBrauer.LevelTwo

/-- Proposition 4.2, p. 8. An eigenvalue of left multiplication on the regular
module is equivalently a generalized eigenvalue in finite dimension. -/
theorem solution {B : Type*} [Ring B] [Algebra ℂ B]
    [FiniteDimensional ℂ B] (p : Polynomial ℂ) (x₀ : B)
    (h : ∀ a : ℂ, (∃ v : B, v ≠ 0 ∧ x₀ * v = a • v) → p.eval a ≠ 0) :
    (∃ z : B,
      z * p.eval₂ (algebraMap ℂ B) x₀ = 1 ∧
      p.eval₂ (algebraMap ℂ B) x₀ * z = 1) ∧
    (∃ z : B, z ∈ Algebra.adjoin ℂ {x₀} ∧
      z * z = p.eval₂ (algebraMap ℂ B) x₀) := by
  have hp : ∀ a : ℂ, (minpoly ℂ x₀).IsRoot a → p.eval a ≠ 0 :=
    fun a ha => h a (P2M_84fc51d4.root_eig x₀ a ha)
  simp only [← Polynomial.aeval_def]
  refine ⟨?_, ?_⟩
  · obtain ⟨z, -, h1, h2⟩ := P2M_84fc51d4.unit_of x₀ p hp
    exact ⟨z, h1, h2⟩
  · exact P2M_84fc51d4.sqrt_part x₀ p hp
