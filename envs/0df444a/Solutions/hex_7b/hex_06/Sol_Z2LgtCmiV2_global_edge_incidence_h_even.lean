-- Prove2me | solution 1 for Z2LgtCmiV2.global_edge_incidence_h_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:09:57.057707+00:00
-- url     : https://prove2.me/submissions/62370743-b1da-4336-9bb7-851849212cfa

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution (_nx _ny ex ey : Nat)
    (_hex : ex < _nx) (_hey : ey ≤ _ny) :
    starHitsH ex ey ex ey + starHitsH (ex + 1) ey ex ey = 2 := by
  unfold starHitsH
  simp
