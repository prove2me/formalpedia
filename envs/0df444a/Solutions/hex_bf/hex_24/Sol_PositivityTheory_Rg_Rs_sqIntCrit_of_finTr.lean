-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.sqIntCrit_of_finTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:49:08.897228+00:00
-- url     : https://prove2.me/submissions/21c2def5-b9de-40e3-badf-1f90304aa92a

import Definitions.hex_0c.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOf
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Definitions.hex_9f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_ExistsMeasureLeProd
import Definitions.hex_d6.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SqIntCritOfFinTr
import Theorems.hex_4c.hex_10.Thm_PositivityTheory_Rg_Rs_boxvol_holds
import Theorems.hex_22.hex_2b.Thm_PositivityTheory_Rg_Rs_initBnd_holds
import Theorems.hex_45.hex_2e.Thm_PositivityTheory_Rg_Rs_sqIntCrit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.Rs
theorem _root_.solution (h : FinTr) : SqIntCrit := sqIntCrit_of initBnd_holds h boxvol_holds
end PositivityTheory.Rg.Rs
