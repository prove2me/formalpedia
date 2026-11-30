-- Prove2me | solution 1 for FoundationsML.MultiClass.variant_l2_lipschitz_implies_linf_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:09:23.096323+00:00
-- url     : https://prove2.me/submissions/1fb35881-19da-4be5-bfe5-3e400fec2f56

import Mathlib

open Finset

theorem solution {c : ℕ} (hc : 1 ≤ c) (y : Fin c) (Ψ : (Fin c → ℝ) → ℝ) (L1 L2 : ℝ)
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hΨ : ∀ u v : Fin c → ℝ, |Ψ u - Ψ v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|) :
    (∀ t : Fin c → ℝ, Real.sqrt (∑ j, t j ^ 2) ≤
      Real.sqrt c * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |t j|)) ∧
    ∀ u v : Fin c → ℝ, |Ψ u - Ψ v| ≤
      (L1 * Real.sqrt c + L2) * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|) := by
  have key : ∀ t : Fin c → ℝ, Real.sqrt (∑ j, t j ^ 2) ≤
      Real.sqrt c * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |t j|) := by
    intro t
    set M := univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |t j|)
    have hM : 0 ≤ M := (abs_nonneg _).trans (le_sup' (fun j => |t j|) (mem_univ ⟨0, hc⟩))
    have hs : ∑ j, t j ^ 2 ≤ c * M ^ 2 := by
      calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin c, M ^ 2 := by
            apply sum_le_sum; intro j _
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_sup' (fun j => |t j|) (mem_univ j)) 2
        _ = c * M ^ 2 := by simp
    calc Real.sqrt (∑ j, t j ^ 2) ≤ Real.sqrt (c * M ^ 2) := Real.sqrt_le_sqrt hs
      _ = Real.sqrt c * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg c), Real.sqrt_sq hM]
  refine ⟨key, fun u v => ?_⟩
  set M := univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|)
  have h2 := key (fun j => u j - v j)
  have hy : |u y - v y| ≤ M := le_sup' (fun j => |u j - v j|) (mem_univ y)
  calc |Ψ u - Ψ v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y| := hΨ u v
    _ ≤ L1 * (Real.sqrt c * M) + L2 * M := by gcongr
    _ = (L1 * Real.sqrt c + L2) * M := by ring
