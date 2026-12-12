-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.a3_octahedron_petersen_exact_spectra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:05:55.848937+00:00
-- url     : https://prove2.me/submissions/0384fadc-0b54-4231-b85b-a21d79582c82

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution :
    -- (1) A_3 Walsh-Hadamard eigenvalues of 48*M^(0)(A_3):
    ((49 - 35 + 13 - 11 : Int) = 16) ∧ (16 * 3 = 48) ∧       -- 1/3 (on 1, universal ceiling T/4 + 1/12!)
    ((49 - 35 - 13 + 11 : Int) = 12) ∧ (12 * 4 = 48) ∧       -- 1/4 (STRICTLY BELOW ceiling!)
    ((49 + 35 - 13 - 11 : Int) = 60) ∧ (60 * 4 = 5 * 48) ∧   -- 5/4
    ((49 + 35 + 13 + 11 : Int) = 108) ∧ (108 * 4 = 9 * 48) ∧ -- 9/4
    (12 < 16) ∧
    -- (2) Octahedron K_{2,2,2} C_4 Fourier eigenvalues of 24*M^(0) (diag: 24*(1+3/2+1/2-1/4-5/24)=67,
    --     edge: 24*(1/2-1-1/4-5/24)=-23? Check: 24*(1/2-1-1/4) - 5 = -18 - 5 = -23;
    --     non-edge: 24*(1/2-1/4) - 5 = 6 - 5 = 1; diag: 24*(1+3/2+1/2-1/4) - 5 = 66 - 5 = 61!):
    --     Check 24*M^(0) = circ(61, -23, 1, -23):
    --       on (1,1,1,1):   61 - 23 + 1 - 23 = 16  => 16/24 = 2/3!
    --       on (1,0,-1,0):  61 - 1 = 60            => 60/24 = 5/2 (mult 2)!
    --       on (1,-1,1,-1): 61 + 23 + 1 + 23 = 108 => 108/24 = 9/2!
    ((61 - 23 + 1 - 23 : Int) = 16) ∧ (16 * 3 = 2 * 24) ∧
    ((61 - 1 : Int) = 60) ∧ (60 * 2 = 5 * 24) ∧
    ((61 + 23 + 1 + 23 : Int) = 108) ∧ (108 * 2 = 9 * 24) ∧
    (16 < 60 ∧ 60 < 108) ∧
    -- (3) Petersen 10*M^(0) = -5*I_3 + 2*J_3 eigenvalues:
    ((-5 + 6 : Int) = 1) ∧ ((-5 : Int) * 2 = -10) := by
  decide
