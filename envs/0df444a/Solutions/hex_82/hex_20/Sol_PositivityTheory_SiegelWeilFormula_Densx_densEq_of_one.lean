-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.densEq_of_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:56.082486+00:00
-- url     : https://prove2.me/submissions/18d12554-86e1-4542-bc89-b5745042cc5b

import Definitions.hex_57.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_DensEqOfBase
import Definitions.hex_d4.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchTop
import Definitions.hex_a1.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_PlugInf
import Theorems.hex_2b.hex_ca.Thm_PositivityTheory_PfSWUS_SchInf_schwartzDensInf
import Theorems.hex_09.hex_78.Thm_PositivityTheory_SiegelWeilFormula_Densx_densEq_of_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution (hBase : BaseOne) (hO : MassOne) : PositivityTheory.SiegelWeilFormula.Gen.DensEq :=
  densEq_of_base PositivityTheory.PfSWUS.SchInf.schwartzDensInf hBase hO
end PositivityTheory.SiegelWeilFormula.Densx
