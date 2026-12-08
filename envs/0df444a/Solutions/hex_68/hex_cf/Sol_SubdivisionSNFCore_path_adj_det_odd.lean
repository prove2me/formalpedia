-- Prove2me | solution 1 for SubdivisionSNFCore.path_adj_det_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:11:55.602141+00:00
-- url     : https://prove2.me/submissions/3fbc7c99-6465-4ae9-ba83-59a7c841b5c8

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (t : Nat) :
    pathAdjDet (2 * t + 1) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hstep, pathAdjDet, ih]
    rfl
