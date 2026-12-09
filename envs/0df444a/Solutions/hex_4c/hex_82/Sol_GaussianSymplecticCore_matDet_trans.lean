-- Prove2me | solution 1 for GaussianSymplecticCore.matDet_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:34:24.191338+00:00
-- url     : https://prove2.me/submissions/ade40030-9bf4-444e-9f1d-58ea5976d5eb

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution (X : Mat2) : matDet (matTrans X) = matDet X := by
  unfold matDet matTrans
  rw [Int.mul_comm X.c X.b]
