-- Prove2me | solution 1 for Airr_9KZSD7.thm31_d4_color0_decimation_phi_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:32:30.028245+00:00
-- url     : https://prove2.me/submissions/61739879-d376-455e-9ef7-3dc4faa22e24

import Definitions.hex_23.hex_f8.Def_Core_9KZSD7

open Airr_9KZSD7

theorem solution :
    Nat.beq (3 * 8) 24 = true ∧
    Nat.beq (8 * 14) 112 = true ∧
    Nat.beq (8 + 112) 120 = true ∧
    Nat.beq (8 * 8) 64 = true ∧
    Nat.beq (3 - 2) 1 = true ∧
    Nat.beq (8 * 24) 192 = true ∧
    Nat.beq (192 * 8) 1536 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
