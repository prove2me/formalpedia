-- Prove2me | solution 1 for RleRelaxationV3.geometric_vs_dynamical_reversal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:00:15.933879+00:00
-- url     : https://prove2.me/submissions/c95c428e-cde7-4f43-a1bb-ed487c7c75e1

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution :
    let uOpt : Q := ⟨7, 10, by decide⟩
    let uAlt : Q := ⟨139, 200, by decide⟩
    qEq (distPoly uOpt) ⟨6239, 6250, by decide⟩ ∧
    qEq (distPoly uAlt) ⟨748718513, 750000000, by decide⟩ ∧
    qEq (qSub (distPoly uAlt) (distPoly uOpt)) ⟨38513, 750000000, by decide⟩ ∧
    qEq (k1dPoly uAlt) ⟨-429, 5000, by decide⟩ ∧
    qEq (s0Poly uAlt) ⟨-421, 15000, by decide⟩ ∧
    qEq (qSub qOne (qMul ⟨1, 4, by decide⟩ (qSub qOne (k1dPoly uAlt)))) ⟨14571, 20000, by decide⟩ ∧
    qEq (qSub ⟨73, 100, by decide⟩ ⟨14571, 20000, by decide⟩) ⟨29, 20000, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
