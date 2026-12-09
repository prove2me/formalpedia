-- Prove2me | solution 1 for ProperDelayMajorization.slack_decomposition_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:17:55.263506+00:00
-- url     : https://prove2.me/submissions/3d0a35cb-9d06-47ff-be39-980b0dc8bd81

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (leadSum botSum twoNu twoBeta : Int) :
    leadSum - twoBeta = botSum + ((leadSum - botSum) - twoNu) + (twoNu - twoBeta) := by
  omega
