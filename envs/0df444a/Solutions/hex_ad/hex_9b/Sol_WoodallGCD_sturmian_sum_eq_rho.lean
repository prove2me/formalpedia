-- Prove2me | solution 1 for WoodallGCD.sturmian_sum_eq_rho
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:50:39.316422+00:00
-- url     : https://prove2.me/submissions/4919fdeb-3a58-456b-8e89-5b90c6ecc0e4

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_1e.hex_94.Thm_WoodallGCD_sturmian_prefix_sum

open WoodallGCD

theorem solution (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    sumNat τ (sturmD τ ρ) = ρ := by
  rw [sturmian_prefix_sum τ ρ τ hτ hρ]
  have hdiv : (τ * (ρ - ((ρ - 1) / τ) * τ)) / τ = ρ - ((ρ - 1) / τ) * τ :=
    Nat.mul_div_cancel_left _ (by omega)
  have hqr : ((ρ - 1) / τ) * τ ≤ ρ := by
    have : ((ρ - 1) / τ) * τ ≤ ρ - 1 := Nat.div_mul_le_self (ρ - 1) τ
    omega
  rw [hdiv, Nat.mul_comm τ ((ρ - 1) / τ)]
  omega
