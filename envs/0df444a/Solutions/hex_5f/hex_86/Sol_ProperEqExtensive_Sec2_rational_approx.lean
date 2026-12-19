-- Prove2me | solution 1 for ProperEqExtensive.Sec2.rational_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:14:24.073177+00:00
-- url     : https://prove2.me/submissions/3cac3a4e-314f-442f-b1b9-b06ecf44af51

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem profDist_le_sum (Γ : EFG) (x y : Γ.Profile) :
    Γ.profDist x y ≤ ∑ i, ∑ σ, |x i σ - y i σ| := by
  unfold EFG.profDist
  rw [Real.sqrt_le_left]
  · calc ∑ i, ∑ σ, (x i σ - y i σ) ^ 2 = ∑ i, ∑ σ, |x i σ - y i σ| ^ 2 := by simp [sq_abs]
      _ ≤ (∑ i, ∑ σ, |x i σ - y i σ|) ^ 2 := by
        rw [← Fintype.sum_sigma (fun p : Σ i, Fin (Γ.T i).m => |x p.1 p.2 - y p.1 p.2| ^ 2),
          ← Fintype.sum_sigma (fun p : Σ i, Fin (Γ.T i).m => |x p.1 p.2 - y p.1 p.2|)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ => abs_nonneg _)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ => abs_nonneg _

theorem rational_approx' (Γ : EFG) (x : Γ.Profile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, Γ.profDist (Γ.ofRat q) x < δ := by
  set N : ℕ := ∑ i, (Γ.T i).m
  set η : ℝ := δ / (N + 1)
  have hη : 0 < η := by positivity
  have hq : ∀ i σ, ∃ r : ℚ, |(r : ℝ) - x i σ| < η := by
    intro i σ
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show x i σ < x i σ + η by linarith)
    exact ⟨r, by rw [abs_lt]; constructor <;> linarith⟩
  choose q hq using hq
  refine ⟨q, lt_of_le_of_lt (profDist_le_sum Γ _ x) ?_⟩
  calc ∑ i, ∑ σ, |Γ.ofRat q i σ - x i σ| ≤ ∑ i, ∑ σ : Fin (Γ.T i).m, η :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun σ _ => (hq i σ).le
    _ = N * η := by simp [N, Finset.sum_mul]
    _ < δ := by
        have hN : (N : ℝ) < N + 1 := by linarith
        calc (N : ℝ) * η < (N + 1) * η := by nlinarith
          _ = δ := by rw [show η = δ / (N + 1) from rfl]; field_simp

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, Γ.profDist (Γ.ofRat q) x < δ :=
  ProperEqExtensive.Sec2.rational_approx' Γ x δ hδ
