-- Prove2me | solution 1 for PermutohedronHallSharp.case_a_unconditional_farkas_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:30:50.421981+00:00
-- url     : https://prove2.me/submissions/fcbea561-ef8d-43d8-9cc6-db7826d0665a

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution
    (lamNum lamDen k11 k12 k13 k22 k44 : Int)
    (hk44 : k44 ≥ 0)
    (h11 : 2 * k11 ≤ 2 * lamDen - 2 * lamNum)
    (h12 : 2 * k12 ≤ (2 * k11) + 2 * lamDen - 3 * lamNum)
    (h13 : 2 * k13 ≤ (6 * k12) + 2 * lamDen - 4 * lamNum)
    (h22 : 2 * k22 ≤ 2 * (2 * k11) + 2 * lamDen - 4 * lamNum)
    (h44 : 2 * k44 ≤ 2 * (8 * k13 + 6 * k22) + 2 * lamDen - 8 * lamNum) :
    104 * lamNum ≤ 75 * lamDen := by
  omega
