-- Prove2me | solution 1 for SimplicialHodgeSNFCore.multipartite_k1_block_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:11:30.948747+00:00
-- url     : https://prove2.me/submissions/f91b5fe6-e677-49b0-9558-545e0d0be222

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE
import Theorems.hex_b0.hex_63.Thm_SimplicialHodgeSNFCore_mpoint_block_dim

open SimplicialHodgeSNFCore

theorem solution (m : Nat) (hm : 2 <= m) :
    m + (m - 2) * m + m = m * m :=
  mpoint_block_dim m m hm
