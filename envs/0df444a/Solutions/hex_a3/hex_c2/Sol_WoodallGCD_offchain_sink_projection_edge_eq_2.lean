-- Prove2me | solution 2 for WoodallGCD.offchain_sink_projection_edge_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:55:46.342205+00:00
-- url     : https://prove2.me/submissions/69e6085b-5f6d-431e-8a84-245e0226469d

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_c2.hex_25.Thm_WoodallGCD_leadOnes_ones_below
import Theorems.hex_cb.hex_26.Thm_WoodallGCD_leadOnes_zero_at

open WoodallGCD

theorem solution (n a : Nat) (y : Nat → Nat)
    (ha : a ≤ n) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    (∃ c, c < a ∧ y c = 0) ↔ a > leadOnes n y := by
  constructor
  · intro ⟨c, hca, hy0⟩
    by_cases hgt : a > leadOnes n y
    · exact hgt
    · have hcl : c < leadOnes n y := by omega
      have hy1 := leadOnes_ones_below n y c hcl
      omega
  · intro hgt
    have hlt : leadOnes n y < n := by omega
    exact ⟨leadOnes n y, hgt, leadOnes_zero_at n y hy hlt⟩
