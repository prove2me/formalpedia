-- Prove2me | solution 1 for CommutatorMagic.kaneko_parameter_substitution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:35:57.919628+00:00
-- url     : https://prove2.me/submissions/6070f014-cfc1-4ec0-88a9-c2e5a2f4aa36

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (m r s j : Int) :
    let k := r - j - 1
    let c := s - r + 1
    let sp := m - 2 * r + 2
    k + 1 = r - j ∧
    k + c = s - j ∧
    k + sp - c = m - s - j ∧
    k + sp - 1 = m - r - j ∧
    2 * k + sp = m - 2 * j ∧
    2 * k + sp - 1 = m - 2 * j - 1 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
