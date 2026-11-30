-- Prove2me | solution 1 for PIW.MassDataColumns.idxTopStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:40:42.293751+00:00
-- url     : https://prove2.me/submissions/81d31769-3982-49f6-bf29-06271f6f2e3b

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Theorems.hex_69.hex_8d.Thm_PIW_MassDataColumns_sub_top_borel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
namespace PIW.MassDataColumns
theorem _root_.solution (h : OpenCompactStep) : IdxTopStep := by
  intro D X hb hK u hm hl
  obtain ⟨h1, h2⟩ := sub_top_borel X.B.I.cm.sig X.B.I.J (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))
  exact ⟨h1, h2, h X hb hK u hm hl⟩
end PIW.MassDataColumns
