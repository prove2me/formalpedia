-- Prove2me | solution 2 for WindTurbineReversalV2.sam_variance_envelope_shrinkage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:26:00.771472+00:00
-- url     : https://prove2.me/submissions/79cb1208-5d8a-4054-aef6-7225170aa136

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution :
    qLt ⟨35, 100, by decide⟩ (qSub ⟨1, 1, by decide⟩
      ⟨(qSub qNdDualUb qNdDualLb).num * ((qSub qNdHullHi qNdHullLo).den : Int),
       (qSub qNdDualUb qNdDualLb).den * Int.natAbs (qSub qNdHullHi qNdHullLo).num, by decide⟩) ∧
    qLt ⟨38, 100, by decide⟩ (qSub ⟨1, 1, by decide⟩
      ⟨(qSub qMnDualUb qMnDualLb).num * ((qSub qMnHullHi qMnHullLo).den : Int),
       (qSub qMnDualUb qMnDualLb).den * Int.natAbs (qSub qMnHullHi qMnHullLo).num, by decide⟩) := by
  exact ⟨by decide, by decide⟩
