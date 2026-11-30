-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.binary_tower_consequences
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:47:31.226415+00:00
-- url     : https://prove2.me/submissions/03e04ea3-cb41-4e89-9153-1ea52cc5e470

import Mathlib

namespace RLT136SP
open Matrix

/-- Pullback along a label-preserving cover intertwines adjacency (8.1) and preserves
eigenvectors (§8.2); a two-sheeted pullback doubles sums, so mean-zero is preserved. -/
theorem cover_pullback {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W)
    (ρ : W → V) (hρ : ∀ j v, ρ (g j v) = f j (ρ v)) (h : V → ℂ) :
    (∀ v, ∑ j, h (ρ (g j v)) = ∑ j, h (f j (ρ v))) ∧
    (∀ lam : ℂ, (∀ t, ∑ j, h (f j t) = lam * h t) →
      ∀ v, ∑ j, h (ρ (g j v)) = lam * h (ρ v)) := by
  refine ⟨fun v => by simp [hρ], fun lam hl v => by simp only [hρ]; exact hl (ρ v)⟩

theorem two_sheeted_sum {V : Type} [Fintype V] (h : V → ℂ) :
    ∑ x : V × Bool, h x.1 = 2 * ∑ t, h t := by
  rw [Fintype.sum_prod_type]; simp [two_mul, Finset.sum_add_distrib]

/-- Complete-graph sparsifier (8.2). -/
theorem sparsifier {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (hL : Lᵀ = L)
    (h1 : L *ᵥ (fun _ => 1) = 0) (d σ : ℝ) (hd : 0 < d)
    (hspec : ∀ w : Fin N → ℝ, ∑ i, w i = 0 →
      (d - σ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L *ᵥ w) ∧ w ⬝ᵥ (L *ᵥ w) ≤ (d + σ) * (w ⬝ᵥ w))
    (v : Fin N → ℝ) :
    let LK : Matrix (Fin N) (Fin N) ℝ := (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of (fun _ _ => 1)
    (1 - σ / d) * (v ⬝ᵥ (LK *ᵥ v)) ≤ (N / d) * (v ⬝ᵥ (L *ᵥ v)) ∧
    (N / d) * (v ⬝ᵥ (L *ᵥ v)) ≤ (1 + σ / d) * (v ⬝ᵥ (LK *ᵥ v)) := by
  intro LK
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [dotProduct]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set c : ℝ := (∑ i, v i) / N
  set w : Fin N → ℝ := fun i => v i - c
  have hw0 : ∑ i, w i = 0 := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, c]
    field_simp; ring
  have hv : v = w + c • (fun _ => (1 : ℝ)) := by ext i; simp [w]
  have hLc : L *ᵥ (c • (fun _ => (1 : ℝ))) = 0 := by rw [Matrix.mulVec_smul, h1, smul_zero]
  have hcross : (c • (fun _ => (1 : ℝ))) ⬝ᵥ (L *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, hLc, zero_dotProduct]
  have hquad : v ⬝ᵥ (L *ᵥ v) = w ⬝ᵥ (L *ᵥ w) := by
    rw [hv, Matrix.mulVec_add, hLc, add_zero, add_dotProduct, hcross, add_zero]
  have hK : v ⬝ᵥ (LK *ᵥ v) = N * (w ⬝ᵥ w) := by
    have e1 : v ⬝ᵥ (LK *ᵥ v) = N * (v ⬝ᵥ v) - (∑ i, v i) ^ 2 := by
      simp only [LK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have : v ⬝ᵥ ((Matrix.of fun (_ : Fin N) (_ : Fin N) => (1 : ℝ)) *ᵥ v) = (∑ i, v i) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [this]
    have e2 : w ⬝ᵥ w = v ⬝ᵥ v - N * c ^ 2 := by
      simp only [w, dotProduct, c]
      have : ∀ i, (v i - (∑ j, v j) / N) * (v i - (∑ j, v j) / N) =
          v i * v i - 2 * ((∑ j, v j) / N) * v i + ((∑ j, v j) / N) ^ 2 := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [e1, e2]; simp only [c]; field_simp
  obtain ⟨hlo, hhi⟩ := hspec w hw0
  rw [hquad, hK]
  have hww : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e3 : (1 - σ / d) * (N * (w ⬝ᵥ w)) = N / d * ((d - σ) * (w ⬝ᵥ w)) := by field_simp
  have e4 : (1 + σ / d) * (N * (w ⬝ᵥ w)) = N / d * ((d + σ) * (w ⬝ᵥ w)) := by field_simp
  have hNd : 0 ≤ (N : ℝ) / d := by positivity
  rw [e3, e4]
  exact ⟨mul_le_mul_of_nonneg_left hlo hNd, mul_le_mul_of_nonneg_left hhi hNd⟩

end RLT136SP

open Matrix

theorem solution :
    (∀ {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V),
      (∀ j v, ρ (g j v) = f j (ρ v)) → ∀ h : V → ℂ,
        (∀ v, ∑ j, h (ρ (g j v)) = ∑ j, h (f j (ρ v))) ∧
        (∀ lam : ℂ, (∀ t, ∑ j, h (f j t) = lam * h t) →
          ∀ v, ∑ j, h (ρ (g j v)) = lam * h (ρ v))) ∧
    (∀ {V : Type} [Fintype V] (h : V → ℂ), ∑ x : V × Bool, h x.1 = 2 * ∑ t, h t) ∧
    (∀ {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ), Lᵀ = L → L *ᵥ (fun _ => 1) = 0 →
      ∀ d σ : ℝ, 0 < d →
      (∀ w : Fin N → ℝ, ∑ i, w i = 0 →
        (d - σ) * (w ⬝ᵥ w) ≤ w ⬝ᵥ (L *ᵥ w) ∧ w ⬝ᵥ (L *ᵥ w) ≤ (d + σ) * (w ⬝ᵥ w)) →
      ∀ v : Fin N → ℝ,
        (1 - σ / d) * (v ⬝ᵥ (((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of (fun _ _ => 1)) *ᵥ v))
          ≤ (N / d) * (v ⬝ᵥ (L *ᵥ v)) ∧
        (N / d) * (v ⬝ᵥ (L *ᵥ v)) ≤
          (1 + σ / d) * (v ⬝ᵥ (((N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.of (fun _ _ => 1)) *ᵥ v))) :=
  ⟨fun f g ρ hρ h => RLT136SP.cover_pullback f g ρ hρ h, fun h => RLT136SP.two_sheeted_sum h,
    fun L hL h1 d σ hd hspec v => RLT136SP.sparsifier L hL h1 d σ hd hspec v⟩
