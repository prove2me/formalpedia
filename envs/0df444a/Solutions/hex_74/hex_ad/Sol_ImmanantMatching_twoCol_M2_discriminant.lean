-- Prove2me | solution 1 for ImmanantMatching.twoCol_M2_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:59:09.466948+00:00
-- url     : https://prove2.me/submissions/36872637-7a29-41f0-affb-c562bbba56cf

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (n : Int) :
    (n - 4) ^ 2 * (n - 3) - n * ((n - 6) ^ 2 + (n - 4)) = 8 * (n - 6) := by ring
