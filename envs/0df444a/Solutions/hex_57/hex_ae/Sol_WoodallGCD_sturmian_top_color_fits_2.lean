-- Prove2me | solution 2 for WoodallGCD.sturmian_top_color_fits
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:52:03.371397+00:00
-- url     : https://prove2.me/submissions/f34e558d-18e5-40fa-b34f-8b6b55ca64f1

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_c4.hex_c6.Thm_WoodallGCD_sturmian_last_eq_q_plus_1

open WoodallGCD

theorem solution (τ ρ : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    ρ ≤ τ * sturmD τ ρ (τ - 1) := by
  rw [sturmian_last_eq_q_plus_1 τ ρ hτ hρ]
  have hmod : (ρ - 1) % τ < τ := Nat.mod_lt (ρ - 1) (by omega)
  have hdm : τ * ((ρ - 1) / τ) + (ρ - 1) % τ = ρ - 1 := Nat.div_add_mod (ρ - 1) τ
  rw [Nat.mul_add, Nat.mul_one]
  omega
