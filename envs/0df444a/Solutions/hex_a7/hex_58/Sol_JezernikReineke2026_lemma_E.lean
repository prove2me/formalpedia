-- Prove2me | solution 1 for JezernikReineke2026.lemma_E
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:50:04.925526+00:00
-- url     : https://prove2.me/submissions/acbac620-0b17-4f37-8219-04a4b0ffbfb0

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026
open Module Filter Topology

theorem solution (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hr : 0 ≤ r) (hrd : r ≤ d) (hdn : 2 * d ≤ n) :
    Eform k n d (d + r) =
        -(epsOpt k * d - r) * (epsHat k * d - r) - (n - 2 * d) * (((k : ℝ) - 1) * d - r) ∧
      ∀ r' : ℝ, r ≤ r' → r' ≤ d →
        -(epsOpt k * d - r) * (epsHat k * d - r) ≤ -(epsOpt k * d - r') * (epsHat k * d - r') ∧
        -(n - 2 * d) * (((k : ℝ) - 1) * d - r) ≤ -(n - 2 * d) * (((k : ℝ) - 1) * d - r') := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 ≤ d := le_trans hr hrd
  have hs : Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) * Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5)
      = (k : ℝ) ^ 2 - 2 * k + 5 :=
    Real.mul_self_sqrt (by nlinarith [sq_nonneg ((k : ℝ) - 1)])
  -- Vieta: `epsOpt` and `epsHat` are the two roots of `x² - (k+1) x + (k-1)`.
  have hsum : epsOpt k + epsHat k = (k : ℝ) + 1 := by
    unfold epsHat; ring
  have hprod : epsOpt k * epsHat k = (k : ℝ) - 1 := by
    unfold epsHat epsOpt
    linear_combination (-1 / 4 : ℝ) * hs
  generalize epsOpt k = a at hsum hprod ⊢
  generalize epsHat k = b at hsum hprod ⊢
  have key : ∀ x : ℝ, -(a * d - x) * (b * d - x) = -((k : ℝ) - 1) * d ^ 2 + ((k : ℝ) + 1) * d * x - x ^ 2 := by
    intro x
    linear_combination (-(d ^ 2)) * hprod + (d * x) * hsum
  refine ⟨?_, ?_⟩
  · rw [key r]
    unfold Eform
    ring
  · intro r' hrr' hr'd
    refine ⟨?_, ?_⟩
    · rw [key r, key r']
      have h1 : 0 ≤ ((k : ℝ) - 2) * d := mul_nonneg (sub_nonneg.2 hk') hd
      have h2 : 0 ≤ (r' - r) * (((k : ℝ) + 1) * d - r' - r) :=
        mul_nonneg (sub_nonneg.2 hrr') (by nlinarith)
      nlinarith
    · have h3 : 0 ≤ (n - 2 * d) * (r' - r) :=
        mul_nonneg (sub_nonneg.2 hdn) (sub_nonneg.2 hrr')
      nlinarith
