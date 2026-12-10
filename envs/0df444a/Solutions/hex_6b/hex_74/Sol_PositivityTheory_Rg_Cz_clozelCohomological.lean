-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.clozelCohomological
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:18:19.625486+00:00
-- url     : https://prove2.me/submissions/20deebba-7e4f-41dd-b0c8-71a81f1a934b

import Definitions.hex_5f.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomologicalOfThree
import Definitions.hex_21.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_HasDerivAtDpsi
import Definitions.hex_4f.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CochainExpansions_CochainHolds
import Definitions.hex_a0.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KugaGlueHolds
import Definitions.hex_48.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ClozelCohomological
import Theorems.hex_60.hex_4a.Thm_PositivityTheory_Rg_Cz_Coch_cochain_holds
import Theorems.hex_f4.hex_fd.Thm_PositivityTheory_Rg_Cz_clozelCohomological_of_three
import Theorems.hex_3d.hex_39.Thm_PositivityTheory_Rg_Cz_kugaGlue_holds
import Theorems.hex_3b.hex_67.Thm_PositivityTheory_Rg_Cz_whitLie_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
namespace PositivityTheory.Rg.Cz
theorem _root_.solution : GlobalTheory.Published.ClozelCohomological :=
  clozelCohomological_of_three whitLie_holds kugaGlue_holds Coch.cochain_holds
end PositivityTheory.Rg.Cz
