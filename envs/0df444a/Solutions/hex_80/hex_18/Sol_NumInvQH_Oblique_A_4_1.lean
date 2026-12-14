-- Prove2me | solution 1 for NumInvQH.Oblique.A_4_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:35:44.229486+00:00
-- url     : https://prove2.me/submissions/279b2915-0794-4a5a-969e-90ac9b578cb4

import Mathlib
import Definitions.hex_5a.hex_4a.Def_LocalDistanceNetwork_GLS
import Definitions.hex_69.hex_cd.Def_NumInvQH_Oblique_Basic

open Matrix

open NumInvQH.Oblique

namespace P2M_8018c0a7

lemma transpose_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) : Cᵀ = C := by
  have h := hC.isHermitian
  unfold Matrix.IsHermitian at h
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma symm_dot {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : Cᵀ = C) (x y : Fin n → ℝ) :
    x ⬝ᵥ (C *ᵥ y) = y ⬝ᵥ (C *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC, dotProduct_comm]

lemma psd_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (C *ᵥ x) := by
  have := hC.dotProduct_mulVec_nonneg x
  simpa using this

end P2M_8018c0a7

open P2M_8018c0a7 in
theorem solution {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (hb : b ∈ LinearMap.range (Matrix.toLin' A))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosSemidef)
    (F : Fin n → ℝ) :
    BddBelow (quadraticForm C F '' {x : Fin n → ℝ | A *ᵥ x = b}) ↔
      F ∈ LinearMap.range (Matrix.toLin' Aᵀ) ⊔ LinearMap.range (Matrix.toLin' C) := by
  have hCt := transpose_eq hC
  constructor
  · intro hbdd
    by_contra hF
    obtain ⟨f, hfF, hle⟩ := Submodule.exists_le_ker_of_notMem hF
    set z : Fin n → ℝ := fun i => f (fun j => if i = j then 1 else 0) with hz
    have hf : ∀ v, f v = z ⬝ᵥ v := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [hz, mul_comm]
    have hAz : A *ᵥ z = 0 := by
      have h : ∀ l, f (Aᵀ *ᵥ l) = 0 := by
        intro l
        have : Aᵀ *ᵥ l ∈ LinearMap.range (Matrix.toLin' Aᵀ) ⊔ LinearMap.range (Matrix.toLin' C) :=
          Submodule.mem_sup_left ⟨l, by simp [Matrix.toLin'_apply]⟩
        exact hle this
      have := h (A *ᵥ z)
      rw [hf, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at this
      exact dotProduct_self_eq_zero.mp this
    have hCw : ∀ w, z ⬝ᵥ (C *ᵥ w) = 0 := by
      intro w
      have : C *ᵥ w ∈ LinearMap.range (Matrix.toLin' Aᵀ) ⊔ LinearMap.range (Matrix.toLin' C) :=
        Submodule.mem_sup_right ⟨w, by simp [Matrix.toLin'_apply]⟩
      have h := hle this
      rw [LinearMap.mem_ker, hf] at h
      exact h
    have hCz : C *ᵥ z = 0 := by
      have := hCw (C *ᵥ z)
      rw [symm_dot hCt] at this
      exact dotProduct_self_eq_zero.mp this
    obtain ⟨x₀, hx₀⟩ := hb
    rw [Matrix.toLin'_apply] at hx₀
    have hs : z ⬝ᵥ F ≠ 0 := by rw [← hf]; exact hfF
    have hq : ∀ t : ℝ, quadraticForm C F (x₀ + t • z) =
        quadraticForm C F x₀ - 2 * t * (z ⬝ᵥ F) := by
      intro t
      unfold quadraticForm
      have h0 := hCw x₀
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hCz, smul_zero, add_zero, add_dotProduct,
        smul_dotProduct, h0, add_dotProduct, smul_dotProduct]
      simp only [smul_eq_mul]
      ring
    obtain ⟨L, hL⟩ := hbdd
    set t : ℝ := (quadraticForm C F x₀ - L + 1) / (2 * (z ⬝ᵥ F)) with ht
    have hmem : quadraticForm C F (x₀ + t • z) ∈
        quadraticForm C F '' {x : Fin n → ℝ | A *ᵥ x = b} := by
      refine ⟨x₀ + t • z, ?_, rfl⟩
      show A *ᵥ (x₀ + t • z) = b
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAz, smul_zero, add_zero, hx₀]
    have hLe := hL hmem
    rw [hq] at hLe
    have : 2 * t * (z ⬝ᵥ F) = quadraticForm C F x₀ - L + 1 := by
      rw [ht]
      field_simp
    linarith
  · intro hF
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hF
    obtain ⟨l, rfl⟩ := hu
    obtain ⟨m, rfl⟩ := hv
    simp only [Matrix.toLin'_apply] at huv
    refine ⟨-(m ⬝ᵥ (C *ᵥ m)) - 2 * (b ⬝ᵥ l), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx
    unfold quadraticForm
    have h1 : x ⬝ᵥ (Aᵀ *ᵥ l) = b ⬝ᵥ l := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hx]
    have h2 := psd_nonneg hC (x - m)
    have h3 := symm_dot hCt x m
    rw [← huv, dotProduct_add, h1]
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct] at h2
    linarith
