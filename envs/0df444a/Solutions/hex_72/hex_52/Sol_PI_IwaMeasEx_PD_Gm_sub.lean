-- Prove2me | solution 1 for PI.IwaMeasEx.PD.Gm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:35:28.678302+00:00
-- url     : https://prove2.me/submissions/e72d7ee0-95d3-44b1-81b6-3ea07a24e1d6

import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ
import Theorems.hex_df.hex_de.Thm_PI_IwaMeasEx_PD_cT_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J)
namespace PI.IwaMeasEx.PD
theorem _root_.solution : (Gm Fr).submatrix (eW Fr) (eW Fr) = wittJ (J := J) Fr.J0 := by
  ext r s
  have := Fr.gram r s
  rw [cT_eq] at this
  exact this
end PI.IwaMeasEx.PD
