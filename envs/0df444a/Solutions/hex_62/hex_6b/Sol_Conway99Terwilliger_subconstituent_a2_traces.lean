-- Prove2me | solution 1 for Conway99Terwilliger.subconstituent_a2_traces
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:18:55.195641+00:00
-- url     : https://prove2.me/submissions/b4e52034-276d-4274-88bf-91b63b1ad36c

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (12 : Int)^1 + 6 * (-2)^1 + 40 * 3^1 + 30 * (-4)^1 = 0 ∧
    (12 : Int)^2 + 6 * (-2)^2 + 40 * 3^2 + 30 * (-4)^2 = 1008 ∧
    (12 : Int)^3 + 6 * (-2)^3 + 40 * 3^3 + 30 * (-4)^3 = 840 ∧
    (12 : Int)^4 + 6 * (-2)^4 + 40 * 3^4 + 30 * (-4)^4 = 31752 ∧
    (12 : Int)^5 + 6 * (-2)^5 + 40 * 3^5 + 30 * (-4)^5 = 227640 ∧
    (12 : Int)^6 + 6 * (-2)^6 + 40 * 3^6 + 30 * (-4)^6 = 3138408 ∧
    (12 : Int)^7 + 6 * (-2)^7 + 40 * 3^7 + 30 * (-4)^7 = 35427000 := by decide
