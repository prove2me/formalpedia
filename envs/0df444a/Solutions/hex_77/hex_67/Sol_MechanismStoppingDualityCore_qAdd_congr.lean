-- Prove2me | solution 1 for MechanismStoppingDualityCore.qAdd_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:07:16.571284+00:00
-- url     : https://prove2.me/submissions/c9361b68-44a1-4150-a665-0fe806452738

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  simp only [qEq, qAdd, Int.natCast_mul] at ha hb ⊢; grind
