-- Prove2me | solution 1 for ConstGapCircuits.clifford_chain_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:41:42.487236+00:00
-- url     : https://prove2.me/submissions/f0648ba8-42e7-4c54-a189-534bcc66ad1f

import Theorems.hex_a0.hex_a9.Thm_ConstGapCircuits_CG_clifford_chain_part
import Theorems.hex_c3.hex_fe.Thm_ConstGapCircuits_CG_clifford_allpairs_le_chain
open scoped ComplexOrder
open ConstGapCircuits
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (chainProjector n localClifford ρ - invariantProjector ρ) ≤
      1 - 1 / (5 * ((n - 1 : ℕ) : ℝ)) ∧
    opNorm (allPairsProjector n localClifford ρ - invariantProjector ρ) ≤
      1 - 1 / (5 * ((n - 1 : ℕ) : ℝ)) := by
  have h1 := CG.clifford_chain_part n hn ρ
  exact ⟨h1, le_trans (CG.clifford_allpairs_le_chain n hn ρ) h1⟩
