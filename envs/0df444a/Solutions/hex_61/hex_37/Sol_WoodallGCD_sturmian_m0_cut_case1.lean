-- Prove2me | solution 1 for WoodallGCD.sturmian_m0_cut_case1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:51:24.236824+00:00
-- url     : https://prove2.me/submissions/3b30699f-08ab-4187-9fa5-75c1479e4913

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    2 * sturmM0 τ ρ ≥ ρ + 1 := by
  unfold sturmM0
  have h1 : τ * ((ρ - 1) / τ) ≤ ρ - 1 := Nat.mul_div_le (ρ - 1) τ
  have h2 : 3 * ((ρ - 1) / τ) ≤ τ * ((ρ - 1) / τ) := Nat.mul_le_mul_right _ hτ
  omega
