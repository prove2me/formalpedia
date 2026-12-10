-- Prove2me | solution 1 for SinkhornTropicalCore.hierarchical_cut_balance_at_level
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:09:19.783897+00:00
-- url     : https://prove2.me/submissions/1835e896-216b-47ec-a9d5-f5f68a3d44d7

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (μ_l out_min in_min : Int)
    (hout_lb : μ_l ≤ out_min) (hout_ub : out_min ≤ μ_l)
    (hin_lb : μ_l ≤ in_min) (hin_ub : in_min ≤ μ_l) :
    out_min = μ_l ∧ in_min = μ_l ∧ out_min = in_min := by
  omega
