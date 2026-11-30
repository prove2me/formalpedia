-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.surjStep_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:46:28.032184+00:00
-- url     : https://prove2.me/submissions/00a7d6cd-277d-47de-b81b-03666aa438e1

import Definitions.hex_a4.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_AlgebraMapIntIntAf
import Definitions.hex_5f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PPatchF
import Theorems.hex_94.hex_99.Thm_PI_UnitaryGroupMassFormula_UJClassMass_local_patching
import Theorems.hex_4e.hex_4a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_surjStep_of_patchF_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory IsDedekindDomain PI.UnitaryGroupMassFormula.UJClassFin
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem _root_.solution (hH : HermApprox) (hO : LSOne) : SurjStep :=
  surjStep_of_patchF_herm local_patching hH hO
end PI.UnitaryGroupMassFormula.UJClassMass
