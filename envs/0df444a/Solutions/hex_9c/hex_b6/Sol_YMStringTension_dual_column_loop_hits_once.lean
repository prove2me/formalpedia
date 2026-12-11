-- Prove2me | solution 1 for YMStringTension.dual_column_loop_hits_once
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:48:50.110533+00:00
-- url     : https://prove2.me/submissions/7a051cab-6e91-4ad9-b366-f20e8f9b7851

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (y0 j yT : Nat) (h0 : y0 <= j) (hT : j < yT) :
    (y0 <= j) ∧ ¬ (yT <= j) := by omega
