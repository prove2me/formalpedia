-- Prove2me | solution 1 for RleRelaxationV3.simplex_attainment_and_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:59:21.182273+00:00
-- url     : https://prove2.me/submissions/bb93dbb2-3afc-40fc-9a7b-26b6910385ae

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let p0 : Q := ⟨9, 34, by decide⟩
    let pr : Q := ⟨25, 102, by decide⟩
    let lam : Q := ⟨27, 25, by decide⟩
    qEq (qAdd p0 (qMul (qOfInt 3) pr)) qOne ∧
    qEq (qMul pr lam) p0 ∧
    qEq (qSub qOne p0) ⟨25, 34, by decide⟩ ∧
    qEq (qSub ⟨73, 100, by decide⟩ ⟨2, 3, by decide⟩) ⟨19, 300, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨73, 100, by decide⟩) ⟨9, 1700, by decide⟩ ∧
    qEq (qSub ⟨25, 34, by decide⟩ ⟨2, 3, by decide⟩) ⟨7, 102, by decide⟩ ∧
    qEq (qSub ⟨3, 4, by decide⟩ ⟨25, 34, by decide⟩) ⟨1, 68, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
