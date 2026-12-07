-- Prove2me | solution 1 for QKPSDP.lemma_4_8_eq35
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:47:26.897001+00:00
-- url     : https://prove2.me/submissions/7af5c7e4-64ec-4309-b1f7-d8c4062689de

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_79.hex_c1.Def_QKPSDP_K
import Definitions.hex_a8.hex_ca.Def_QKPSDP_IsRegular
import Definitions.hex_03.hex_d5.Def_QKPSDP_KKT1
import Definitions.hex_fe.hex_f7.Def_QKPSDP_KKT2

open Matrix

theorem qkpsdp_exists_kernel_vec {n r : ℕ} [NeZero r] (R : Matrix (Fin n) (Fin r) ℝ)
    (hrank : R.rank + 2 ≤ r) : ∃ b : Fin r → ℝ, b ≠ 0 ∧ b 0 = 0 ∧ R *ᵥ b = 0 := by
  let f : (Fin r → ℝ) →ₗ[ℝ] (LinearMap.range R.mulVecLin) × ℝ :=
    R.mulVecLin.rangeRestrict.prod (LinearMap.proj 0)
  have hlt : Module.finrank ℝ ((LinearMap.range R.mulVecLin) × ℝ) <
      Module.finrank ℝ (Fin r → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    have : R.rank = Module.finrank ℝ (LinearMap.range R.mulVecLin) := rfl
    omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  rw [LinearMap.mem_ker] at hb
  refine ⟨b, hb0, ?_, ?_⟩
  · simpa [f] using congrArg Prod.snd hb
  · have := congrArg (fun p => (p.1 : Fin n → ℝ)) hb
    simpa [f] using this

theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (a : Fin n → ℝ) (τ : ℝ) (ha : QKPSDP.Assumption1 a τ) (hr : 3 ≤ r)
    (R : Matrix (Fin n) (Fin r) ℝ) (hR : R ∈ QKPSDP.K a τ) (hreg : QKPSDP.IsRegular a τ R)
    (μ : Fin n → ℝ) (lam : ℝ) (h32 : QKPSDP.KKT1 C a τ R μ lam)
    (h33 : QKPSDP.KKT2 C a τ R μ lam) (hrank : R.rank + 2 ≤ r) :
    (-(2 : ℝ) • C - (2 : ℝ) • diagonal μ - (2 * lam) • vecMulVec a a).PosSemidef := by
  obtain ⟨b, hb, hb0, hRb⟩ := qkpsdp_exists_kernel_vec R hrank
  set M := -(2 : ℝ) • C - (2 : ℝ) • diagonal μ - (2 * lam) • vecMulVec a a with hM
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hM]
    ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, vecMulVec_apply,
      hC.apply i j, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; ring
    · rw [if_neg hij, if_neg (Ne.symm hij)]; ring
  · intro d
    have hHe : vecMulVec d b *ᵥ QKPSDP.e1 r = 0 := by
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, QKPSDP.e1, Pi.single_apply, hb0]
    have hRH : R * (vecMulVec d b)ᵀ = 0 := by
      rw [transpose_vecMulVec, mul_vecMulVec, hRb, zero_vecMulVec]
    have hH : vecMulVec d b ∈ QKPSDP.TangentSpace a τ R := by
      refine ⟨?_, ?_⟩
      · rw [hHe, Matrix.mul_assoc, hRH]; simp
      · rw [hHe, hRH]; simp
    have h := h33 _ hH
    have hbb : 0 < b ⬝ᵥ b := by
      refine lt_of_le_of_ne ?_ (fun h' => hb (dotProduct_self_eq_zero.mp h'.symm))
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)
    have key : (M * (vecMulVec d b * (vecMulVec d b)ᵀ)ᵀ).trace = (b ⬝ᵥ b) * (d ⬝ᵥ (M *ᵥ d)) := by
      rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, transpose_vecMulVec, mul_vecMulVec,
        trace_vecMulVec, mulVec_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (M *ᵥ d)]
    rw [key] at h
    simpa using nonneg_of_mul_nonneg_right h hbb
