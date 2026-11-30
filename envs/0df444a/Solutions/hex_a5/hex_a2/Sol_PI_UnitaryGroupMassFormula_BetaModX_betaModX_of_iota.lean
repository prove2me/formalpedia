-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.betaModX_of_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:28:09.169999+00:00
-- url     : https://prove2.me/submissions/44918bb0-c4b4-4a72-8d41-9ead080b785a

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_c1.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
import Definitions.hex_c2.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_ModLatticeAbsoluteValue
import Definitions.hex_32.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds
import Definitions.hex_1e.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_BetaModXOfIota
import Theorems.hex_31.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaModX_betaModX_of
import Theorems.hex_74.hex_8c.Thm_PI_UnitaryGroupMassFormula_BetaModX_lattice_sub_orthogonal_holds
import Theorems.hex_ff.hex_fc.Thm_PI_UnitaryGroupMassFormula_BetaModX_mod_lattice_absolute_value
import Theorems.hex_63.hex_12.Thm_PI_UnitaryGroupMassFormula_BetaModX_positive_weight_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution (h1 : IotaSurj) (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) :
    PI.ScalPairs.BetaL D u u' :=
  betaModX_of h1 lattice_sub_orthogonal_holds positive_weight_holds mod_lattice_absolute_value D u u'
end PI.UnitaryGroupMassFormula.BetaModX
