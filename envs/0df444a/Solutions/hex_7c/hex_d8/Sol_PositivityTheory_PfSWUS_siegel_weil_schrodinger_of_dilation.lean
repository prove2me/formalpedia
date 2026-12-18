-- Prove2me | solution 1 for PositivityTheory.PfSWUS.siegel_weil_schrodinger_of_dilation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:34:21.483639+00:00
-- url     : https://prove2.me/submissions/42d79b8e-18b5-424d-95c9-036ca56e34dc

import Definitions.hex_9c.hex_e7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfGeneration
import Definitions.hex_35.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_WhitGenLt
import Definitions.hex_ae.hex_f7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_SiegelWeilSchrodingerOfDilation
import Theorems.hex_56.hex_20.Thm_PositivityTheory_PfSWUS_siegel_weil_schrodinger_of_generation
import Theorems.hex_74.hex_fd.Thm_PositivityTheory_PfSWUS_whitGenLt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS
open PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.PfSWUS
theorem _root_.solution (hGA : GenA) (hId : GIdil) : GlobalTheory.Published.SiegelWeilUnitarySchrodingerLit :=
  siegel_weil_schrodinger_of_generation hGA hId whitGenLt
end PositivityTheory.PfSWUS
