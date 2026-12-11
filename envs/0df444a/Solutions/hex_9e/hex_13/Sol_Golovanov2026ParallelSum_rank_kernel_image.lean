-- Prove2me | solution 1 for Golovanov2026ParallelSum.rank_kernel_image
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:33:53.620165+00:00
-- url     : https://prove2.me/submissions/0053e405-e354-40c3-843f-ca93eacbe78b

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

open Matrix Golovanov2026ParallelSum

namespace Golovanov2026ParallelSum.RKI

variable {F : Type*} [Field F] {m : ℕ}

/-- The parallel sum is symmetric: `N S⁻¹ C = C S⁻¹ N` for `S = N + C`. -/
theorem par_comm (N C S Si : Matrix (Fin m) (Fin m) F) (hS : S = N + C) (h1 : S * Si = 1)
    (h2 : Si * S = 1) : N * Si * C = C * Si * N := by
  have hC : C = S - N := by rw [hS]; abel
  calc N * Si * C = N * Si * (S - N) := by rw [← hC]
    _ = N * (Si * S) - N * Si * N := by noncomm_ring
    _ = N - N * Si * N := by rw [h2, mul_one]
    _ = (S * Si) * N - N * Si * N := by rw [h1, one_mul]
    _ = (S - N) * Si * N := by noncomm_ring
    _ = C * Si * N := by rw [← hC]

/-- Kernel, image and rank of `N Si C`, where `Si` is a two-sided inverse of `N + C`. -/
theorem main_aux (N C Si : Matrix (Fin m) (Fin m) F) (h1 : (N + C) * Si = 1)
    (h2 : Si * (N + C) = 1) :
    LinearMap.ker (N * Si * C).mulVecLin = LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin ∧
      Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) ∧
      LinearMap.range (N * Si * C).mulVecLin =
        LinearMap.range N.mulVecLin ⊓ LinearMap.range C.mulVecLin ∧
      (N * Si * C).rank + m = N.rank + C.rank := by
  have hcomm : N * Si * C = C * Si * N := par_comm N C (N + C) Si rfl h1 h2
  have hker : LinearMap.ker (N * Si * C).mulVecLin
      = LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      rw [Submodule.mem_sup]
      refine ⟨(Si * C) *ᵥ v, ?_, (Si * N) *ᵥ v, ?_, ?_⟩
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mul_assoc]
        exact hv
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mul_assoc,
          ← hcomm]
        exact hv
      · rw [← Matrix.add_mulVec, ← mul_add, add_comm C N, h2, Matrix.one_mulVec]
    · rw [sup_le_iff]
      constructor
      · intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      · intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hdisj : Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro v hN hC
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hN hC
    have h0 : (N + C) *ᵥ v = 0 := by rw [Matrix.add_mulVec, hN, hC, add_zero]
    calc v = (Si * (N + C)) *ᵥ v := by rw [h2, Matrix.one_mulVec]
      _ = Si *ᵥ ((N + C) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  refine ⟨hker, hdisj, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨⟨(Si * C) *ᵥ v, ?_⟩, ⟨(Si * N) *ᵥ v, ?_⟩⟩
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_assoc]
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
        rw [hcomm, mul_assoc]
    · rintro y ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a + b, ?_⟩
      simp only [Matrix.mulVecLin_apply] at ha hb ⊢
      have e1 : (N * Si * C) *ᵥ a = (C * Si) *ᵥ y := by
        rw [hcomm, ← ha, Matrix.mulVec_mulVec]
      have e2 : (N * Si * C) *ᵥ b = (N * Si) *ᵥ y := by
        rw [← hb, Matrix.mulVec_mulVec]
      rw [Matrix.mulVec_add, e1, e2, ← Matrix.add_mulVec, ← add_mul, add_comm C N, h1,
        Matrix.one_mulVec]
  · have r1 := LinearMap.finrank_range_add_finrank_ker (N * Si * C).mulVecLin
    have r2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have r3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    have r4 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker N.mulVecLin)
      (LinearMap.ker C.mulVecLin)
    rw [disjoint_iff.1 hdisj, finrank_bot, ← hker] at r4
    rw [Module.finrank_fin_fun] at r1 r2 r3
    have d1 : (N * Si * C).rank = Module.finrank F (LinearMap.range (N * Si * C).mulVecLin) := rfl
    have d2 : N.rank = Module.finrank F (LinearMap.range N.mulVecLin) := rfl
    have d3 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega

/-- A nilpotent matrix of positive size has a nontrivial kernel. -/
theorem ker_pos_of_nilpotent (hm : 0 < m) (N : Matrix (Fin m) (Fin m) F) (hN : IsNilpotent N) :
    0 < Module.finrank F (LinearMap.ker N.mulVecLin) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k, hk⟩ := hN
  have hdet : N.det = 0 := by
    have h : N.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
    exact isNilpotent_iff_eq_zero.1 ⟨k, h⟩
  obtain ⟨v, hv, hNv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨v, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hNv
  · intro h
    exact hv (congrArg Subtype.val h)

end Golovanov2026ParallelSum.RKI

open Golovanov2026ParallelSum.RKI

theorem solution {F : Type*} [Field F] {m : ℕ} (N C : Matrix (Fin m) (Fin m) F) (hS : IsUnit (N + C)) :
    LinearMap.ker (parallelSum N C).mulVecLin =
        LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin ∧
      Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) ∧
      LinearMap.range (parallelSum N C).mulVecLin =
        LinearMap.range N.mulVecLin ⊓ LinearMap.range C.mulVecLin ∧
      (parallelSum N C).rank + m = N.rank + C.rank ∧
      (IsNilpotent N → IsNilpotent C → (parallelSum N C).rank ≤ m - 2) := by
  have hdet : IsUnit (N + C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have h1 : (N + C) * (N + C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : (N + C)⁻¹ * (N + C) = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨hker, hdisj, hrange, hrank⟩ := main_aux N C (N + C)⁻¹ h1 h2
  have hpar : parallelSum N C = N * (N + C)⁻¹ * C := rfl
  rw [hpar]
  refine ⟨hker, hdisj, hrange, hrank, fun hN hC => ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have := Matrix.rank_le_width (N * (N + C)⁻¹ * C)
    omega
  · have k1 := ker_pos_of_nilpotent hm N hN
    have k2 := ker_pos_of_nilpotent hm C hC
    have r2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    have r3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rw [Module.finrank_fin_fun] at r2 r3
    have d2 : N.rank = Module.finrank F (LinearMap.range N.mulVecLin) := rfl
    have d3 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
    omega
