-- Prove2me | solution 2 for YMStringTension.dual_column_loop_hits_once
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:53:40.351562+00:00
-- url     : https://prove2.me/submissions/6b91ab90-f6ad-403e-a7d3-d215253818a6

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (y0 j yT : Nat) (h0 : y0 <= j) (hT : j < yT) :
    (y0 <= j) ∧ ¬ (yT <= j) :=
  ⟨h0, Nat.not_le_of_gt hT⟩
