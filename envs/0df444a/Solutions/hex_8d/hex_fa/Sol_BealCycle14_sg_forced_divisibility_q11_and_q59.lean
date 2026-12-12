-- Prove2me | solution 1 for BealCycle14.sg_forced_divisibility_q11_and_q59
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:48:22.176133+00:00
-- url     : https://prove2.me/submissions/fa2ac988-9054-43bf-a1d7-a95081ea6889

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    -- On x^{25r} +- y^{25m} = z^p (q = 11): (a,b) in {0, +-1}^2; (1,-1) killed by 5-smoothness,
    -- (1,1) gives a_{11}(W_{1,1}) = +4 vs a_{11}(200b1) = -4 (diff = 8 = 2^3) => 11 | xy for all p >= 7, p != 11!
    -- On x^{145r} +- y^{145m} = z^p (q = 59): (1,-1) killed by 5-smoothness,
    -- (1,1) gives a_{59}(W_{1,1}) = +12 vs a_{59}(200b1) = -12 (diff = 24 = 2^3*3) => 59 | xy for all p >= 7, p != 59!
    ap200b1 11 = -4 ∧ apW 1 1 11 = 4 ∧ maxPrimeFactor ((4 - (-4) : Int).natAbs) <= 5 ∧
    ap200b1 59 = -12 ∧ apW 1 1 59 = 12 ∧ maxPrimeFactor ((12 - (-12) : Int).natAbs) <= 5 ∧
    is5SmoothMultKill 11 = true ∧ is5SmoothMultKill 59 = true := by
  decide
