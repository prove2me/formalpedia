-- Prove2me | solution 1 for AlmostLinearSSSPCore.edge_relax_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:44:41.062714+00:00
-- url     : https://prove2.me/submissions/db58181c-3ebb-4fa2-b3b7-747bc37e8947

import Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF

open AlmostLinearSSSPCore

theorem solution (du dv optu optv w : Int)
    (hu : optu ≤ du) (hv : optv ≤ dv) (htri : optv ≤ optu + w) :
    let dv' := imin dv (du + w)
    optv ≤ dv' ∧ dv' ≤ dv ∧ dv' ≤ du + w := by
  dsimp only
  unfold imin
  split <;> omega
