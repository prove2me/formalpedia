-- Prove2me | solution 1 for WoodallGCD.sturmian_greedy_capacity_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:51:07.67722+00:00
-- url     : https://prove2.me/submissions/6aeaf967-ddaf-44a7-8e44-5e66fa44e8ac

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_1e.hex_94.Thm_WoodallGCD_sturmian_prefix_sum

open WoodallGCD

theorem solution (τ ρ c : Nat) (hτ : τ ≥ 3) (hρ : ρ ≥ 1) (hc : c ≤ τ - 3) :
    τ * (ρ - sumNat (c + 1) (sturmD τ ρ)) ≥ (τ - 1 - c) * ρ := by
  rw [sturmian_prefix_sum τ ρ (c + 1) hτ hρ]
  let q := (ρ - 1) / τ
  let r := ρ - q * τ
  change τ * (ρ - ((c + 1) * q + ((c + 1) * r) / τ)) ≥ (τ - 1 - c) * ρ
  have hqr : q * τ + r = ρ := by
    have : q * τ ≤ ρ - 1 := Nat.div_mul_le_self (ρ - 1) τ
    omega
  have hdiv_le : τ * (((c + 1) * r) / τ) ≤ (c + 1) * r := Nat.mul_div_le ((c + 1) * r) τ
  have hpref_le : τ * ((c + 1) * q + ((c + 1) * r) / τ) ≤ (c + 1) * ρ := by
    rw [Nat.mul_add]
    have h1 : τ * ((c + 1) * q) = (c + 1) * (q * τ) := by
      rw [← Nat.mul_assoc, Nat.mul_comm τ (c + 1), Nat.mul_assoc, Nat.mul_comm τ q]
    have h2 : (c + 1) * ρ = (c + 1) * (q * τ) + (c + 1) * r := by
      rw [← hqr, Nat.mul_add]
    omega
  have hsub : τ * ρ = (τ - 1 - c) * ρ + (c + 1) * ρ := by
    rw [← Nat.add_mul]
    have : (τ - 1 - c) + (c + 1) = τ := by omega
    rw [this]
  rw [Nat.mul_sub_left_distrib]
  omega
