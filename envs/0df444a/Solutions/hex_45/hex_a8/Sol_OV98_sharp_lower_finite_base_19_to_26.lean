-- Prove2me | solution 1 for OV98.sharp_lower_finite_base_19_to_26
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:58:15.538998+00:00
-- url     : https://prove2.me/submissions/f6c5a5e6-bbe2-4422-a1e6-329e7e658547

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    checkSharpLower 19 = true ∧ checkSharpLower 20 = true ∧ checkSharpLower 21 = true ∧
    checkSharpLower 22 = true ∧ checkSharpLower 23 = true ∧ checkSharpLower 24 = true ∧
    checkSharpLower 25 = true ∧ checkSharpLower 26 = true := by
  decide
