-- Prove2me | solution 1 for RobustQueueRatio.SPStability.theorem_6_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:06:54.814161+00:00
-- url     : https://prove2.me/submissions/5feb6e2d-bb4b-40ea-adbd-ab506f3e5f7c

import Mathlib
open Matrix

namespace AdjSeg

theorem det_seg {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).det = t * B₁.det + (1 - t) * B₂.det := by
  have h1 : t • B₁ + (1 - t) • B₂ =
      B₂.updateCol k (t • (fun r => B₁ r k) + (1 - t) • (fun r => B₂ r k)) := by
    ext r c
    by_cases hc : c = k
    · subst hc; simp
    · simp [hc, hcol r c hc]; ring
  have h2 : B₂.updateCol k (fun r => B₁ r k) = B₁ := by
    ext r c
    by_cases hc : c = k
    · subst hc; simp
    · simp [hc, hcol r c hc]
  rw [h1, det_updateCol_add, det_updateCol_smul, det_updateCol_smul, h2, updateCol_eq_self]

theorem adj_seg {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) :
    (t • B₁ + (1 - t) • B₂).adjugate = t • B₁.adjugate + (1 - t) • B₂.adjugate := by
  ext i j
  simp only [adjugate_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hc' : ∀ r c, c ≠ k → (B₁.updateRow j (Pi.single i 1)) r c =
      (B₂.updateRow j (Pi.single i 1)) r c := by
    intro r c hc
    by_cases hr : r = j
    · subst hr; simp
    · simp [hr, hcol r c hc]
  have h1 : (t • B₁ + (1 - t) • B₂).updateRow j (Pi.single i 1) =
      t • (B₁.updateRow j (Pi.single i 1)) + (1 - t) • (B₂.updateRow j (Pi.single i 1)) := by
    ext r c
    by_cases hr : r = j
    · subst hr; simp; ring
    · simp [hr]
  rw [h1, det_seg _ _ k hc' t]

end AdjSeg

theorem solution {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ)
    (h₁ : B₁.det ≠ 0) (h₂ : B₂.det ≠ 0) (ht : (t • B₁ + (1 - t) • B₂).det ≠ 0) :
    (t • B₁ + (1 - t) • B₂)⁻¹ =
      (t * B₁.det / (t • B₁ + (1 - t) • B₂).det) • B₁⁻¹ +
        (1 - t * B₁.det / (t • B₁ + (1 - t) • B₂).det) • B₂⁻¹ := by
  have hd := AdjSeg.det_seg B₁ B₂ k hcol t
  rw [inv_def, inv_def B₁, inv_def B₂, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    Ring.inverse_eq_inv, AdjSeg.adj_seg B₁ B₂ k hcol t]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hd] at ht ⊢
  field_simp
  ring
