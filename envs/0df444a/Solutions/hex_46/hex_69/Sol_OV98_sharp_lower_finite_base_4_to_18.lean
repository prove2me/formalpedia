-- Prove2me | solution 1 for OV98.sharp_lower_finite_base_4_to_18
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:58:03.650181+00:00
-- url     : https://prove2.me/submissions/928329cc-f2ce-4ab9-9c3a-47deba1ae7e7

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    checkSharpLower 4 = true ∧ checkSharpLower 5 = true ∧ checkSharpLower 6 = true ∧
    checkSharpLower 7 = true ∧ checkSharpLower 8 = true ∧ checkSharpLower 9 = true ∧
    checkSharpLower 10 = true ∧ checkSharpLower 11 = true ∧ checkSharpLower 12 = true ∧
    checkSharpLower 13 = true ∧ checkSharpLower 14 = true ∧ checkSharpLower 15 = true ∧
    checkSharpLower 16 = true ∧ checkSharpLower 17 = true ∧ checkSharpLower 18 = true := by
  decide
