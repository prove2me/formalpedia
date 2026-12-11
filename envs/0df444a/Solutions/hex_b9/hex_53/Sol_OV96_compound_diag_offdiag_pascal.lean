-- Prove2me | solution 1 for OV96.compound_diag_offdiag_pascal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:16:53.817674+00:00
-- url     : https://prove2.me/submissions/c3b1465b-eafe-494a-8cac-03471d90e057

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (m r : Nat) :
    choose (m + 1) (r + 1) = choose m (r + 1) + choose m r := by
  simp only [choose]; omega
