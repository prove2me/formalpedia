-- Prove2me | solution 1 for PermutohedronHallSharp.window_compression_and_cascade_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:31:46.400794+00:00
-- url     : https://prove2.me/submissions/edb28520-4d7b-4bae-b006-8c2851c0562f

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem solution :
    (13 * 39 - 28 * 18 = 3 ∧ 18 * 39 = 3 * 234) ∧
    (277 * 104 - 75 * 384 = 8 ∧ 384 * 104 = 8 * 4992) ∧
    (4992 * 3 = 64 * 234) ∧
    (85993 * 104 - 75 * 119211 = 2447 ∧ 2447 * 21 < 12397944 / 234) ∧
    (721351194 * 9205241777 < 6640212152 * 1000000000) ∧
    (6640212152 * 715248 < 515945 * 9205241777) ∧
    (515945 * 71373 < 51485 * 715248) ∧
    (51485 * 119211 < 85993 * 71373) ∧
    (85993 * 384 < 277 * 119211) ∧
    (277 * 18 < 13 * 384) := by
  decide
