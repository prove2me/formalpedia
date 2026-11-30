-- Prove2me | solution 1 for MassDataIdxSteps.imA_n_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:29:08.887362+00:00
-- url     : https://prove2.me/submissions/48038ac5-01f9-421a-a2c6-0544984e6221

import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix Pointwise
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution : 0 < X.B.I.n := by
  rw [X.n_eq]
  have := D.R.two_le_m
  unfold Formalism.BasicNotions.Ranks.r
  omega
end MassDataIdxSteps
