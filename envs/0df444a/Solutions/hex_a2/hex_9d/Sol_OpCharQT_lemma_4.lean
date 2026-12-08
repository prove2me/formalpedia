-- Prove2me | solution 1 for OpCharQT.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:57:11.109299+00:00
-- url     : https://prove2.me/submissions/bbab1e5f-224a-4fef-9ee5-a3726f9055c8

import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Mathlib

/- Solution for OpCharQT.lemma_4 (Dmello, Xu, Renou, Gross, arXiv:2610.03694v2, Lemma 4). -/

namespace OpCharQT

lemma oc4_C00 (θ : ℝ) : C θ 0 0 = Matrix.diagonal ![1, -1, 1, 1] := by
  simp [C, K, M, M0]

theorem oc4 {VA W : Type*} [AddCommGroup VA] [Module ℝ VA] [AddCommGroup W] [Module ℝ W]
    (θ : ℝ) (ρ : VA →ₗ[ℝ] W) (A : Fin 4 → VA) (B : Fin 4 → Module.Dual ℝ W)
    (h : ∀ ν α : Fin 4, B α (ρ (A ν)) = C θ 0 0 ν α) :
    LinearIndependent ℝ A ∧ LinearIndependent ℝ B := by
  have hs : ∀ ν α : Fin 4, B α (ρ (A ν)) = if ν = α then ![1, -1, 1, 1] ν else 0 := by
    intro ν α; rw [h, oc4_C00, Matrix.diagonal_apply]
  have hne : ∀ ν : Fin 4, ![(1:ℝ), -1, 1, 1] ν ≠ 0 := by intro ν; fin_cases ν <;> norm_num
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg α
    have := congrArg (fun v => B α (ρ v)) hg
    simp only [map_sum, map_smul, smul_eq_mul, hs, map_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (hne α)
  · rw [Fintype.linearIndependent_iff]
    intro g hg ν
    have := congrArg (fun f : Module.Dual ℝ W => f (ρ (A ν))) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hs,
      LinearMap.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact (mul_eq_zero.1 this).resolve_right (hne ν)

end OpCharQT

theorem solution {VA W : Type*} [AddCommGroup VA] [Module ℝ VA] [AddCommGroup W] [Module ℝ W]
    (θ : ℝ) (ρ : VA →ₗ[ℝ] W) (A : Fin 4 → VA) (B : Fin 4 → Module.Dual ℝ W)
    (h : ∀ ν α : Fin 4, B α (ρ (A ν)) = OpCharQT.C θ 0 0 ν α) :
    LinearIndependent ℝ A ∧ LinearIndependent ℝ B :=
  OpCharQT.oc4 θ ρ A B h
