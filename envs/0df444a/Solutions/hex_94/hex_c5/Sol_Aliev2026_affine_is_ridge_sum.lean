-- Prove2me | solution 1 for Aliev2026.affine_is_ridge_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:23:04.115244+00:00
-- url     : https://prove2.me/submissions/73ed18bf-ae85-455d-87c4-2ec2881b68b2

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
open Aliev2026

theorem solution (t : Fin 7 → ℝ) (ht : Function.Injective t) (c₀ c₁ c₂ c₃ : ℝ) :
    IsRidgeSum t (fun g => ∃ β γ : ℝ, ∀ u, g u = β * u + γ)
      (fun x => c₀ + c₁ * x 0 + c₂ * x 1 + c₃ * x 2) := by
  classical
  set s : Finset (Fin 7) := {0, 1, 2} with hsdef
  have hs : s.card = 3 := by rw [hsdef]; rfl
  have hinj : Set.InjOn t s := fun a _ b _ h => ht h
  let Λ : Polynomial ℝ →ₗ[ℝ] ℝ :=
    c₁ • Polynomial.lcoeff ℝ 0 + c₂ • Polynomial.lcoeff ℝ 1 + c₃ • Polynomial.lcoeff ℝ 2
  have hmom : ∀ r < 3, ∑ k ∈ s, t k ^ r * Λ (Lagrange.basis s t k) = Λ (Polynomial.X ^ r) := by
    intro r hr
    have hdeg : (Polynomial.X ^ r : Polynomial ℝ).degree < s.card := by
      rw [Polynomial.degree_X_pow, hs]; exact_mod_cast hr
    conv_rhs => rw [Lagrange.eq_interpolate hinj hdeg]
    rw [Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.C_mul', map_smul, Polynomial.eval_X_pow, smul_eq_mul]
  have h0 : Λ (Polynomial.X ^ 0) = c₁ := by simp [Λ, Polynomial.coeff_one]
  have h1 : Λ (Polynomial.X ^ 1) = c₂ := by simp [Λ, Polynomial.coeff_X]
  have h2 : Λ (Polynomial.X ^ 2) = c₃ := by simp [Λ, Polynomial.coeff_X_pow]
  refine ⟨fun k u => (if k ∈ s then Λ (Lagrange.basis s t k) else 0) * u + (if k = 0 then c₀ else 0),
    fun k => ⟨_, _, fun u => rfl⟩, ?_⟩
  intro x
  simp only [ridgeArg]
  have e : ∀ k : Fin 7, (if k ∈ s then Λ (Lagrange.basis s t k) else 0) * (x 0 + t k * x 1 + t k ^ 2 * x 2)
      + (if k = 0 then c₀ else 0) =
      (if k = 0 then c₀ else 0) + x 0 * (if k ∈ s then t k ^ 0 * Λ (Lagrange.basis s t k) else 0)
      + x 1 * (if k ∈ s then t k ^ 1 * Λ (Lagrange.basis s t k) else 0)
      + x 2 * (if k ∈ s then t k ^ 2 * Λ (Lagrange.basis s t k) else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    hmom 0 (by norm_num), hmom 1 (by norm_num), hmom 2 (by norm_num), h0, h1, h2,
    Finset.sum_ite_eq']
  simp
  ring


