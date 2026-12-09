-- Prove2me | solution 1 for FrontierF133.chebV4_pair_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:28:58.356583+00:00
-- url     : https://prove2.me/submissions/cafd92ce-630b-4f94-aeb5-87dd395757a6

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (m : Nat) :
    chebV4 m % 2 = 1 ∧ chebV4 (m + 1) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hrec : chebV4 (k + 2) = 4 * chebV4 (k + 1) - chebV4 k := rfl
    have hkm : chebV4 k % 2 = 1 := ih.1
    exact ⟨ih.2, by rw [hrec]; omega⟩
