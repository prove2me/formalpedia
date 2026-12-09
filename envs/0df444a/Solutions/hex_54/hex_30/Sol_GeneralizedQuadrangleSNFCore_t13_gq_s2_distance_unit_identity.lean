-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t13_gq_s2_distance_unit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:48:49.063921+00:00
-- url     : https://prove2.me/submissions/9007197f-6f5e-494f-be20-27dc7a8bf2ac

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s : Nat) :
    (2 : Nat) + (s - 1) - (s + 1) = 0 ∨ s = 0 := by omega
