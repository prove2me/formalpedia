-- Prove2me | solution 1 for OV98.sharp_lower_finite_base_31_to_33
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:58:48.660193+00:00
-- url     : https://prove2.me/submissions/32a3d6a2-694d-4576-9401-12b5ce53fb2e

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    checkSharpLower 31 = true ∧ checkSharpLower 32 = true ∧
    checkSharpLower 33 = true := by
  decide
