-- Prove2me | solution 1 for PinningSync.Tree.theta_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:48:16.702345+00:00
-- url     : https://prove2.me/submissions/6519fd20-9525-4647-928c-91070d9ad283

import Mathlib
import Definitions.hex_ba.hex_89.Def_PinningSync_Tree_Setting

open Matrix Kronecker Filter Topology

theorem solution {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (K Γ : Matrix (Fin n) (Fin n) ℝ) (hA1 : PinningSync.Strong.Assumption1 f K Γ) (hΓ : Γ.PosDef)
    (hKΓ : K * Γ = Γ * K) (θ : ℝ) (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) :
    ∀ t : ℝ, 0 ≤ t → ∀ x y : Fin n → ℝ,
      (x - y) ⬝ᵥ (f x t - f y t) ≤ θ * ((x - y) ⬝ᵥ (Γ *ᵥ (x - y))) := by
  intro t ht x y
  refine (hA1 t ht x y).trans ?_
  set u := x - y
  have hsa : IsSelfAdjoint Γ := hΓ.isHermitian
  set S : Matrix (Fin n) (Fin n) ℝ := cfc Real.sqrt Γ with hSdef
  have hSS : S * S = Γ := by
    rw [hSdef, ← cfc_mul (a := Γ) Real.sqrt Real.sqrt]
    conv_rhs => rw [← cfc_id' ℝ Γ]
    refine cfc_congr fun r hr => ?_
    have : 0 ≤ r := by
      obtain ⟨i, rfl⟩ := hΓ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hr
      exact (hΓ.eigenvalues_pos i).le
    simp [Real.mul_self_sqrt this]
  have hST : Sᵀ = S := by
    have : IsSelfAdjoint S := cfc_predicate _ _
    exact this
  have hKS : K * S = S * K := ((Commute.cfc_real (a := Γ) (b := K) hKΓ.symm) Real.sqrt).eq.symm
  set v := S *ᵥ u
  have h1 : u ⬝ᵥ ((K * Γ) *ᵥ u) = v ⬝ᵥ (K *ᵥ v) := by
    rw [← hSS, ← mul_assoc, hKS, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← hST, vecMul_transpose, hST]
  have h2 : u ⬝ᵥ (Γ *ᵥ u) = v ⬝ᵥ v := by
    rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec, ← hST, vecMul_transpose, hST]
  have h3 : v ⬝ᵥ (((1 / 2 : ℝ) • (K + Kᵀ)) *ᵥ v) = v ⬝ᵥ (K *ᵥ v) := by
    rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_mulVec v Kᵀ,
      vecMul_transpose, dotProduct_comm (K *ᵥ v) v, smul_eq_mul]
    ring
  rw [h1, h2, ← h3]
  exact hθ.1 v
