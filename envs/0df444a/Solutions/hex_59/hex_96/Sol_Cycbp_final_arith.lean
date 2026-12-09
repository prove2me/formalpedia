-- Prove2me | solution 1 for Cycbp.final_arith
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:35:38.544458+00:00
-- url     : https://prove2.me/submissions/98d872de-3524-4daf-ab2b-663b73ab86b5

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Theorems.hex_af.hex_9b.Thm_Cycbp_not_inSig_Fp
import Mathlib.Tactic.LinearCombination

open Cycbp

theorem solution {k M lam bet : ℕ} {alp ell : ℤ} (hk : 4 ≤ k) (heven : Even k)
    (halp : -1 ≤ alp) (hlam : lam ≤ M)
    (hell : 2 * ell = ((k : ℤ) - 1) * (2 * M + 1) + 5 * k - 5 - (k : ℤ) ^ 2)
    (hrep : ell = lam * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - bet * k) : False := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = (M : ℤ) - lam := ⟨M - lam, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = alp + 1 := ⟨(alp + 1).toNat, by omega⟩
  -- F' = (L−1)b + (α+1)(k−2) + βk
  have hX : 2 * (((L : ℤ) - 1) * ((k : ℤ) - 1) + (A : ℤ) * ((k : ℤ) - 2) + (bet : ℤ) * k)
      = (k : ℤ) ^ 2 - 6 * k + 4 := by
    rw [hL, hA]
    linear_combination (-1 : ℤ) * hell + 2 * hrep
  obtain ⟨m, rfl⟩ := heven
  push_cast at hX ⊢
  -- parity: L is odd
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (L : ℤ) = 2 * Q + 1 := by
    have h2 : 2 * (L : ℤ) = 2 * (2 * ((L : ℤ) * m - ((m : ℤ) ^ 2 - 3 * m + 1) - m
        + (A : ℤ) * (m - 1) + (bet : ℤ) * m) + 1) := by
      linear_combination (-1 : ℤ) * hX
    have h : (L : ℤ) = 2 * ((L : ℤ) * m - ((m : ℤ) ^ 2 - 3 * m + 1) - m + (A : ℤ) * (m - 1)
        + (bet : ℤ) * m) + 1 := by
      linarith
    refine ⟨((L : ℤ) * m - ((m : ℤ) ^ 2 - 3 * m + 1) - m + (A : ℤ) * (m - 1)
        + (bet : ℤ) * m).toNat, ?_⟩
    omega
  refine not_inSig_Fp (k := m + m) hk ⟨m, rfl⟩ (X := ((L : ℤ) - 1) * (((m + m : ℕ) : ℤ) - 1)
    + (A : ℤ) * (((m + m : ℕ) : ℤ) - 2) + (bet : ℤ) * ((m + m : ℕ) : ℤ)) (by push_cast; exact hX)
    ⟨Q + A, Q + bet, ?_⟩
  push_cast
  rw [hQ]
  ring
