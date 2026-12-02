-- Prove2me | solution 1 for RobustQueueRatio.SPStability.theorem_5_i
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:39:14.330154+00:00
-- url     : https://prove2.me/submissions/10090415-951e-4ca3-9074-6ddc58de9ca7

import Mathlib
import Definitions.hex_43.hex_f7.Def_RobustQueueRatio_SPStability_Network
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_03.hex_95.Def_RobustQueueRatio_SPStability_RatioMatrix
import Theorems.hex_a4.hex_8b.Thm_RobustQueueRatio_SPStability_theorem_6
import Theorems.hex_a6.hex_e0.Thm_RobustQueueRatio_SPStability_lemma_4
import Theorems.hex_34.hex_98.Thm_RobustQueueRatio_SPStability_completelyS_rank_one_segment

open Matrix RobustQueueRatio.SPStability

lemma cs_diag_pos {J : ℕ} (R : Matrix (Fin J) (Fin J) ℝ) (h : IsCompletelyS R) (k : Fin J) :
    0 < R k k := by
  obtain ⟨u, hu, hRu⟩ := h {k} (Finset.singleton_nonempty k)
  have h1 := hRu ⟨k, Finset.mem_singleton_self k⟩
  have h2 := hu ⟨k, Finset.mem_singleton_self k⟩
  have e : ((R.submatrix (Subtype.val : ({k} : Finset (Fin J)) → Fin J) Subtype.val) *ᵥ u)
      ⟨k, Finset.mem_singleton_self k⟩ = R k k * u ⟨k, Finset.mem_singleton_self k⟩ := by
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [Fintype.sum_eq_single ⟨k, Finset.mem_singleton_self k⟩]
    intro x hx
    exfalso; apply hx
    exact Subtype.ext (Finset.mem_singleton.mp x.2)
  rw [e] at h1
  exact pos_of_mul_pos_left h1 h2.le

/-- Two matrices whose difference vanishes off column `k` differ by an outer product. -/
lemma diff_rank_one {J : ℕ} (R₁ R₂ B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (h₁ : R₁ * B₁ = 1) (h₂ : B₂ * R₂ = 1) (hcol : ∀ i j, j ≠ k → B₂ i j = B₁ i j) :
    ∃ d w : Fin J → ℝ, R₁ = R₂ + vecMulVec d w := by
  set u : Fin J → ℝ := fun i => B₂ i k - B₁ i k
  have hB : B₂ - B₁ = vecMulVec u (Pi.single k 1) := by
    ext i j
    simp only [Matrix.sub_apply, vecMulVec_apply, u, Pi.single_apply]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, hcol i j hj]
  refine ⟨R₁ *ᵥ u, Pi.single k 1 ᵥ* R₂, ?_⟩
  have : R₁ - R₂ = R₁ * (B₂ - B₁) * R₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h₂, Matrix.mul_one, h₁, Matrix.one_mul]
  rw [hB, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at this
  rw [← this]; abel

theorem solution {J K : ℕ} (N : Network J K) (Δ₁ Δ₂ : Matrix (Fin K) (Fin J) ℝ) (lam : ℝ)
    (hΔ₁ : IsRatioMatrix N Δ₁) (hΔ₂ : IsRatioMatrix N Δ₂) (hnb : AreNeighbors ![Δ₁, Δ₂])
    (hlam₀ : 0 < lam) (hlam₁ : lam < 1)
    (h₁ : IsUnit (reflInv N Δ₁).det) (h₂ : IsUnit (reflInv N Δ₂).det)
    (h₃ : IsUnit (reflInv N (lam • Δ₁ + (1 - lam) • Δ₂)).det) :
    AreNeighbors ![Δ₁, Δ₂, lam • Δ₁ + (1 - lam) • Δ₂] ∧
      (IsCompletelyS (refl N Δ₁) → IsCompletelyS (refl N Δ₂) →
        IsCompletelyS (refl N (lam • Δ₁ + (1 - lam) • Δ₂))) := by
  have h6 := theorem_6 N Δ₁ Δ₂ lam hΔ₁ hΔ₂ hnb hlam₀ hlam₁ h₁ h₂ h₃
  dsimp only at h6
  refine ⟨h6.1, fun hcs1 hcs2 => ?_⟩
  by_cases hex : ∃ j, ∃ i, Δ₁ i j ≠ Δ₂ i j
  swap
  · push Not at hex
    have hΔ : Δ₁ = Δ₂ := by ext i j; exact hex j i
    have : lam • Δ₁ + (1 - lam) • Δ₂ = Δ₁ := by
      rw [← hΔ, ← add_smul]; simp
    rw [this]; exact hcs1
  obtain ⟨k, i₀, hk₀⟩ := hex
  have hk : ∀ i j, j ≠ k → Δ₁ i j = Δ₂ i j := by
    intro i j hj
    by_contra hne
    apply hj
    apply hnb
    · exact ⟨0, 1, i, by simpa using hne⟩
    · exact ⟨0, 1, i₀, by simpa using hk₀⟩
  have h4 := lemma_4 N Δ₁ Δ₂ k lam hΔ₁ hΔ₂ hk hlam₀ hlam₁ h₁ h₂ h₃
  dsimp only at h4
  have hrow := congrFun h4.2.1 k
  simp only [Pi.smul_apply, smul_eq_mul] at hrow
  have hd1 := cs_diag_pos _ hcs1 k
  have hd2 := cs_diag_pos _ hcs2 k
  have hdet1 : (reflInv N Δ₁).det ≠ 0 := h₁.ne_zero
  have hdet2 : (reflInv N Δ₂).det ≠ 0 := h₂.ne_zero
  have hratio : 0 < (reflInv N Δ₂).det / (reflInv N Δ₁).det := by
    rw [hrow] at hd1
    exact pos_of_mul_pos_left hd1 hd2.le
  have hsignB : 0 < (reflInv N Δ₁).det * (reflInv N Δ₂).det := by
    have : (reflInv N Δ₁).det * (reflInv N Δ₂).det =
        (reflInv N Δ₂).det / (reflInv N Δ₁).det * ((reflInv N Δ₁).det * (reflInv N Δ₁).det) := by
      field_simp
    rw [this]; exact mul_pos hratio (mul_self_pos.mpr hdet1)
  have hsignR : 0 < (refl N Δ₁).det * (refl N Δ₂).det := by
    have e1 : ∀ Δ, (refl N Δ).det = ((reflInv N Δ).det)⁻¹ := by
      intro Δ; unfold RobustQueueRatio.SPStability.refl; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [e1, e1, ← mul_inv]; exact inv_pos.mpr hsignB
  obtain ⟨hβ0, hβ1⟩ := h6.2.2.2 hsignR
  obtain ⟨d, w, hdw⟩ := diff_rank_one (refl N Δ₁) (refl N Δ₂) (reflInv N Δ₁) (reflInv N Δ₂) k
    (Matrix.nonsing_inv_mul _ h₁) (Matrix.mul_nonsing_inv _ h₂) (by
      intro i j hj
      simp only [reflInv, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [hk l j hj])
  rw [h6.2.1]
  set β := lam * (refl N Δ₂).det / (lam * (refl N Δ₂).det + (1 - lam) * (refl N Δ₁).det)
  have e : β • refl N Δ₁ + (1 - β) • refl N Δ₂ = refl N Δ₂ + β • vecMulVec d w := by
    rw [hdw, smul_add]; module
  rw [e]
  exact completelyS_rank_one_segment (refl N Δ₂) d w hcs2 (hdw ▸ hcs1) β hβ0.le hβ1.le
