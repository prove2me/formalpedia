-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:35.216729+00:00
-- url     : https://prove2.me/submissions/bb4deb30-49bc-476d-9a20-7e24990fccc1

import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
import Definitions.hex_9d.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLocal
import Theorems.hex_7f.hex_40.Thm_PI_UnitaryGroupMassFormula_GsFr_gfBase
import Theorems.hex_ed.hex_a7.Thm_PI_UnitaryGroupMassFormula_GsFr_gfSat
import Theorems.hex_b9.hex_6b.Thm_PI_UnitaryGroupMassFormula_GsFr_gfStab
import Theorems.hex_ec.hex_5c.Thm_PI_UnitaryGroupMassFormula_GsFr_gsFrames_of_gf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hL : GfLocal) : GsFrames :=
  gsFrames_of_gf gfBase gfSat gfStab hL
end PI.UnitaryGroupMassFormula.GsFr
