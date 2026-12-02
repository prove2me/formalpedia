-- Prove2me | solution 1 for MassDataIdxSteps.locOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:50.378166+00:00
-- url     : https://prove2.me/submissions/69e6c095-e31c-4cac-b330-24295332636c

import Definitions.hex_a7.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MassDataIndicesOfSteps
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_26.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageEveryPlace
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
import Definitions.hex_9f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsAdaptedColumn
import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Theorems.hex_c7.hex_fa.Thm_MassDataIdxSteps_embP_holds
import Theorems.hex_38.hex_47.Thm_MassDataIdxSteps_reduction_image_every_place
import Theorems.hex_89.hex_04.Thm_MassDataIdxSteps_stAdaptQ_holds
import Theorems.hex_72.hex_47.Thm_MassDataIdxSteps_stImA_of
import Theorems.hex_6d.hex_61.Thm_MassDataIdxSteps_stImB_of_adaptQ
import Theorems.hex_d2.hex_56.Thm_MassDataIdxSteps_stK_holds
import Theorems.hex_31.hex_93.Thm_MassDataIdxSteps_stRed_of_embP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MassDataIdxSteps
namespace MassDataIdxSteps
theorem _root_.solution : LocOpen := fun X hb _hK _ _ u _ _ p =>
  ⟨stK_holds X p, stRed_of_embP X p (embP_holds X p), stImA_of X hb p (reduction_image_every_place X hb p),
    stImB_of_adaptQ X u p (stAdaptQ_holds X hb u p)⟩
end MassDataIdxSteps
