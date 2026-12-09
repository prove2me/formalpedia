-- Prove2me | solution 1 for ProperDelayMajorization.slack_decomposition_signed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:17:38.492267+00:00
-- url     : https://prove2.me/submissions/1cd7f2b0-3de4-4838-907c-f9ce0a0e41ab

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (sprSum twoNu twoBeta : Int) :
    sprSum - twoBeta = (sprSum - twoNu) + (twoNu - twoBeta) := by
  omega
