-- Prove2me | solution 1 for ProperDelayMajorization.near_rigidity_component_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:18:12.092742+00:00
-- url     : https://prove2.me/submissions/e5930099-e272-4248-8eca-197b1eb88d4f

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution
    {leadSum botSum twoNu twoBeta eps : Int}
    (hbot : 0 ≤ botSum)
    (hdelta : 0 ≤ (leadSum - botSum) - twoNu)
    (hdetour : 0 ≤ twoNu - twoBeta)
    (hsurplus : leadSum - twoBeta ≤ eps) :
    botSum ≤ eps ∧ ((leadSum - botSum) - twoNu) ≤ eps ∧ (twoNu - twoBeta) ≤ eps := by
  omega
