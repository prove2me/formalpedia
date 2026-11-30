-- Prove2me | solution 1 for MassDataIdxSteps.parabolic_image_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:38.229588+00:00
-- url     : https://prove2.me/submissions/e32bfd76-067c-46cc-8afc-f2231beeb82e

import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
import Definitions.hex_c9.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplit
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_d3.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfResidueFrame
import Theorems.hex_f1.hex_f9.Thm_MassDataIdxSteps_parabolic_image_of_residue_frame
import Theorems.hex_1d.hex_53.Thm_MassDataIdxSteps_stResZ_holds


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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxStImB MassDataIdxRed
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (u : D.what₂.Word) (p : TypX X) (h : StFrameB X u p) : ParabolicReductionImage X u p :=
  parabolic_image_of_residue_frame X u p (stResZ_holds X p) h
end MassDataIdxSteps
