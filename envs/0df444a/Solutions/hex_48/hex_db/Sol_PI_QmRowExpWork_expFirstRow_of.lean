-- Prove2me | solution 1 for PI.QmRowExpWork.expFirstRow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T10:21:31.43387+00:00
-- url     : https://prove2.me/submissions/a20ece7d-a220-4344-a94b-f1f7ffdcb9dd

import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_97.hex_b1.Def_Formalism_PeriodIntegrals_QmRowForm
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_35.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RowExpansionMinor_FirstColumnSplitBijective
import Theorems.hex_56.hex_3a.Thm_PI_QmRowExpWork_rowFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PI PI.QmRowExpWork
open Formalism.REAL
namespace PI.QmRowExpWork
theorem _root_.solution (h : PI.RowForm) : PI.ExpFirstRow := by
  intro A _ _ n t E hE a b u
  rw [h A n (t + 1) E hE a b u, rowFirst]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h A n t E hE]
end PI.QmRowExpWork
