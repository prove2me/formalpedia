-- Prove2me | solution 1 for PlancherelHookResolventSharp.half_integer_r1_r2_vanishing_sums_and_indicial_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:13:30.057628+00:00
-- url     : https://prove2.me/submissions/1ecca7e7-1462-4676-be79-0493251a74fd

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (n : Int) :
    -- (a) L_{1/4} coefficient sum == 0 identically for all n
    ((2*n^3 + 12*n^2 + 22*n + 12)
     + (-8*n^3 - 29*n^2 + 7*n + 66)
     + (12*n^3 + 47*n^2 + 8*n - 75)
     + (-8*n^3 - 55*n^2 - 141*n - 147)
     + (2*n^3 + 25*n^2 + 104*n + 144) = 0) ∧
    -- (b) L_{9/4} coefficient sum == 0 identically for all n
    ((-2*n^3 - 12*n^2 - 22*n - 12)
     + (8*n^3 + 31*n^2 + 3*n - 54)
     + (-12*n^3 - 53*n^2 - 12*n + 117)
     + (8*n^3 + 61*n^2 + 151*n + 125)
     + (-2*n^3 - 27*n^2 - 120*n - 176) = 0) ∧
    -- (c) L_Delta coefficient sum == -8 identically for all n
    ((-n^2 - 3*n - 2) + (3*n^2 - 4*n - 20) + (-3*n^2 + n + 5) + (n^2 + 6*n + 9) = -8) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega
