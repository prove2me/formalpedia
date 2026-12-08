-- Prove2me | solution 1 for Sabau2026.nonneg_invariant
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:14:54.558225+00:00
-- url     : https://prove2.me/submissions/0db1e999-724c-4723-951f-4d96d9511e2b

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsSolution W d x) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t := by
  intro i
  have hx0 : 0 ≤ x 0 i := hx.1 i
  have hlow : Real.exp (-t) * x 0 i ≤ x t i := by
    obtain ⟨h0, hd⟩ := hx
    have hdi : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp s * x s i)
        (Real.exp s * x s i + Real.exp s * field W d (x s) i) (Set.Ici 0) s := by
      intro s hs
      have h1 := (hasDerivWithinAt_pi.1 (hd s hs)) i
      have h2 := (Real.hasDerivAt_exp s).hasDerivWithinAt (s := Set.Ici 0)
      exact h2.mul h1
    have hmono : MonotoneOn (fun s => Real.exp s * x s i) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · intro s hs; exact (hdi s hs).continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        exact (hdi s (le_of_lt hs)).mono (by rw [interior_Ici]; exact Set.Ioi_subset_Ici_self)
      · intro s hs
        rw [interior_Ici] at hs
        have : Real.exp s * x s i + Real.exp s * field W d (x s) i
            = Real.exp s * relu (W.mulVec (x s) + d) i := by
          simp only [field, Pi.add_apply, Pi.neg_apply]; ring
        rw [this]
        exact mul_nonneg (Real.exp_pos s).le (le_max_right _ _)
    have key := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [Real.exp_zero, one_mul] at key
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos t)]
    exact key
  exact le_trans (mul_nonneg (Real.exp_pos _).le hx0) hlow


