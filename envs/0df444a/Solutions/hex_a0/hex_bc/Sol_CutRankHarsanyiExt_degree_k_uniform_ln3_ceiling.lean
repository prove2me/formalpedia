-- Prove2me | solution 1 for CutRankHarsanyiExt.degree_k_uniform_ln3_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:00:52.681714+00:00
-- url     : https://prove2.me/submissions/3f608bc5-cff1-40d9-a42c-bec1adb8b7ff

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution (rho kappa : Nat) (hrho : 1 ≤ rho) (hle : kappa ≤ rho + 2) :
    kappa ≤ 3 * rho := by
  omega
