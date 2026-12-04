-- Prove2me | solution 1 for PI.IntegralAtBasePointLattice.integral_at_t0_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:48.675496+00:00
-- url     : https://prove2.me/submissions/3c04533b-c324-4692-a042-0f6f63867726

import Definitions.hex_bf.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfAway
import Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
import Definitions.hex_dc.hex_2e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IntegralAtT0Lattice
import Theorems.hex_3a.hex_7f.Thm_PI_UnitaryGroupMassFormula_IAT_integrality_at_forms_of_away
import Theorems.hex_bd.hex_c9.Thm_PI_UnitaryGroupMassFormula_IAT_lattices_away_from_place


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.IntegralAtBasePointLattice
namespace PI.IntegralAtBasePointLattice
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (u : D.what₂.Word), Formalism.MainNotions.RT.IntegralityLevelZeroUnderForms D u :=
  PI.UnitaryGroupMassFormula.IAT.integrality_at_forms_of_away (fun _ _ T _ _ _ => PI.UnitaryGroupMassFormula.IAT.lattices_away_from_place T)
end PI.IntegralAtBasePointLattice
