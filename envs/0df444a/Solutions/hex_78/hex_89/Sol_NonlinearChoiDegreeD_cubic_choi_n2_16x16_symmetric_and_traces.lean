-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_choi_n2_16x16_symmetric_and_traces
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:18:43.461169+00:00
-- url     : https://prove2.me/submissions/b4e42785-b981-4f26-b97b-88ca29218ef5

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    let M2 := mat16Mul cubicC3N2 cubicC3N2
    let M3 := mat16Mul M2 cubicC3N2
    (∀ r c : Fin 16, cubicC3N2 r c = cubicC3N2 c r) ∧
    mat16Tr cubicC3N2 = 12 ∧
    mat16Tr M2 = 216 ∧
    mat16Tr M3 = 1476 := by
  decide
