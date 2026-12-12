-- Prove2me | solution 1 for GlobalTheory.CechPic.sqZero_root_correction_mul_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:21:29.366959+00:00
-- url     : https://prove2.me/submissions/2c3421f0-6dd0-4c79-ad51-8ea9b3ff114b

import Mathlib

theorem solution {A : Type*} [CommRing A] {G Sa Sb Na Nb H M : A} (k : ℕ)
    (hS : Sa = G ^ (k + 1) * Sb) (hNa : Na = Sa - 1) (hNb : Nb = Sb - 1) (hNa2 : Na * Na = 0)
    (hNb2 : Nb * Nb = 0) (hH : ((k + 1 : ℕ) : A) * H = 1) (hM : M = (1 + Na * H) - G * (1 + Nb * H))
    (hM2 : M * M = 0) : M * (G * (1 + Nb * H)) ^ k = 0 := by
  have pw : ∀ (v N : A), N * N = 0 → ∀ j : ℕ, (v + N) ^ (j + 1) = v ^ (j + 1) + (j + 1) * N * v ^ j := by
    intro v N hN j
    induction j with
    | zero => simp
    | succ n ih =>
      have h : (v + N) ^ (n + 1 + 1) = (v + N) * (v + N) ^ (n + 1) := by ring
      rw [h, ih]
      push_cast
      linear_combination ((n:A) + 1) * v ^ n * hN
  have hH' : ((k : A) + 1) * H = 1 := by exact_mod_cast hH
  have h1 : (1 + Na * H) ^ (k + 1) = 1 + Na := by
    have := pw 1 (Na * H) (by linear_combination H * H * hNa2) k
    rw [this]; simp
    linear_combination Na * hH'
  have h2 : (G * (1 + Nb * H)) ^ (k + 1) = 1 + Na := by
    have := pw 1 (Nb * H) (by linear_combination H * H * hNb2) k
    rw [mul_pow, this]; simp
    have : Na = G ^ (k + 1) * Sb - 1 := by rw [hNa, hS]
    rw [this]
    have hNb' : Sb = Nb + 1 := by rw [hNb]; ring
    rw [hNb']
    linear_combination G ^ (k+1) * Nb * hH'
  have h3 := pw (G * (1 + Nb * H)) M hM2 k
  have h4 : (G * (1 + Nb * H) + M) = 1 + Na * H := by rw [hM]; ring
  rw [h4, h1, h2] at h3
  have h5 : ((k : A) + 1) * (M * (G * (1 + Nb * H)) ^ k) = 0 := by
    linear_combination -h3 + 0
  calc M * (G * (1 + Nb * H)) ^ k = H * (((k : A) + 1) * (M * (G * (1 + Nb * H)) ^ k)) := by
        linear_combination (-(M * (G * (1 + Nb * H)) ^ k)) * hH'
    _ = 0 := by rw [h5]; simp
