-- Prove2me | solution 1 for FrontierF133.crown_dist_tail_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:27:46.156454+00:00
-- url     : https://prove2.me/submissions/4763436d-c5d1-41fa-a378-89f390b5a523

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem solution (g q : Nat) (hg : g = 1 ∨ g = 3) :
    (2 * g) ∣ (6 * q) := by
  rcases hg with rfl | rfl
  · refine ⟨3 * q, ?_⟩; omega
  · refine ⟨q, ?_⟩; omega
