-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.hermFrame_of_locCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:48:54.524813+00:00
-- url     : https://prove2.me/submissions/3ee7725a-0da4-4bd2-ba91-f2ffa8e72b18

import Definitions.hex_eb.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Assembly
import Definitions.hex_71.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_AreaCmLNe
import Definitions.hex_f0.hex_ce.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_NormIntKur
import Definitions.hex_07.hex_19.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HermFrameOfLocCore
import Theorems.hex_19.hex_c5.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_frobStep
import Theorems.hex_66.hex_c9.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_hermFrame_of
import Theorems.hex_c7.hex_1b.Thm_Formalism_L2_Th1_Top_FrP_UnitaryGroupMassFormula_HermFrame_ratStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution (hL : LocCore) : Formalism.L2.Th1.Top.FrP.HermFrame := hermFrame_of frobStep ratStep hL
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
