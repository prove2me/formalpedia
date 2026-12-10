-- Prove2me | solution 1 for seed_bb1_encoding_twin_h1_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:41:10.701367+00:00
-- url     : https://prove2.me/submissions/99675984-8500-43f1-b9ec-7904c1e5c84e

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1Encoding

theorem candidateCount_eq (X : Nat) :
    machineCount candidateBit X = SeedBB1Progress.candidateCount X := by
  rfl

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem twin_h1_iff :
    (∀ K : Nat, ∃ X : Nat, K ≤ machineCount candidateBit X) ↔
    (∀ K : Nat, ∃ X : Nat, K ≤ SeedBB1Progress.candidateCount X) := by
  simp only [candidateCount_eq]

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution :
    (∀ K : Nat, ∃ X : Nat, K ≤ machineCount candidateBit X) ↔
    (∀ K : Nat, ∃ X : Nat, K ≤ SeedBB1Progress.candidateCount X) := by
  exact SeedBB1Encoding.twin_h1_iff
