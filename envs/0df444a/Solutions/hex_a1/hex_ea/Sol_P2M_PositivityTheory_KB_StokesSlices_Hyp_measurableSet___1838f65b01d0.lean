-- Prove2me | solution 1 for P2M_PositivityTheory_KB_StokesSlices_Hyp_measurableSet___1838f65b01d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:15:24.80201+00:00
-- url     : https://prove2.me/submissions/edc1110e-a015-4d2f-87b4-dcfb55c3ba76

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
import Theorems.hex_9b.hex_ba.Thm_P2M_PositivityTheory_KB_StokesSlices_Hyp_isClosed___1e57074d3572

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
namespace PositivityTheory.KB.StokesSlices.Hyp
theorem _root_.solution (m : ℕ) : MeasurableSet (Δ m) := (isClosed_Δ m).measurableSet
end PositivityTheory.KB.StokesSlices.Hyp
