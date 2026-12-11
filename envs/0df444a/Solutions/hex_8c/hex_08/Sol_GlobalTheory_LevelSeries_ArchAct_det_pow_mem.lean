-- Prove2me | solution 1 for GlobalTheory.LevelSeries.ArchAct.det_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:26:44.666053+00:00
-- url     : https://prove2.me/submissions/8a0f02be-a736-420c-8441-b8a5af5952a4

import Mathlib

theorem solution {n : ℕ} (O : Subring ℂ) (z : ℂ) (g : GL (Fin n) ℂ)
    (h1 : ∀ x y, z * (g : Matrix (Fin n) (Fin n) ℂ) x y ∈ O)
    (h2 : ∀ x y, z * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) x y ∈ O) (k : ℤ) :
    z ^ (n * k.natAbs) * (g : Matrix (Fin n) (Fin n) ℂ).det ^ k ∈ O := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ x y, z * M x y ∈ O) → z ^ n * M.det ∈ O := by
    intro M hM
    let M' : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨z * M i j, hM i j⟩
    have : O.subtype.mapMatrix M' = z • M := by
      ext i j; simp [M', Matrix.smul_apply]
    have hd := RingHom.map_det O.subtype M'
    have h3 : (O.subtype.mapMatrix M').det = z ^ n * M.det := by
      rw [this, Matrix.det_smul]; simp
    rw [← h3, ← hd]
    exact (M'.det).2
  have hA := key _ h1
  have hB := key _ h2
  have hdet : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det = ((g : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
    have := Matrix.det_mul (g : Matrix (Fin n) (Fin n) ℂ) ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one] at this
    exact eq_inv_of_mul_eq_one_right (by rw [← this])
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.natAbs_natCast, zpow_natCast]
    rw [mul_comm n m, pow_mul', ← mul_pow]
    exact O.pow_mem hA m
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hk.le
    subst hm
    simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rw [← inv_pow, ← hdet, mul_comm n m, pow_mul', ← mul_pow]
    exact O.pow_mem hB m
