-- Prove2me | solution 1 for DemandResponse.SecondBest.secondBest_value_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:23.733565+00:00
-- url     : https://prove2.me/submissions/ae494be4-bf4c-44cf-9fe2-6616a079927e

import Definitions.hex_d4.hex_c7.Def_DRSB_Main

open DemandResponse.SecondBest

theorem solution {N d : ℕ} (P : Params N d) (hcap : negp (delta P) * P.T ≤ P.Amax) :
    VSB P = ((Uprod P (v0 P - L0 P) : ℝ) : EReal) :=
  DRX.main P hcap
