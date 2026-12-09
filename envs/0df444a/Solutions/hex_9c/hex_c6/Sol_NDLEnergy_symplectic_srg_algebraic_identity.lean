-- Prove2me | solution 1 for NDLEnergy.symplectic_srg_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:56.327882+00:00
-- url     : https://prove2.me/submissions/a76358ab-610a-4081-af71-d15531c830ec

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (q Q : Int) :
    q * (Q * Q) - (q - 1) * (Q * Q) = Q * Q ∧
      (q - 1) * (q * (Q * Q)) * (Q * Q - 1) =
        ((q - 1) * (Q * Q)) * (q * q * (Q * Q) - 1 - (q - 1) * (q * (Q * Q) + 1)) := by
  constructor <;> grind
