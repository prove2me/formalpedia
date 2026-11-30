-- Prove2me | solution 1 for divided_power_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T16:01:06.882252+00:00
-- url     : https://prove2.me/submissions/5400de10-6aaa-47fb-b985-e6e483862af0

import Mathlib
import Definitions.hex_da.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DivPowInteg
import Definitions.hex_db.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_DividedPowerIntegrals_GenPow
import Definitions.hex_94.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_DividedPowerIntegrals_GenVan
import Definitions.hex_91.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantLemmas_DividedPowerIntegrals_NatMulFactorialBound
import Definitions.hex_03.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_DivPowInteg
import Theorems.hex_8a.hex_c6.Thm_PI_DivPowInteg_Gen_powXL_holds
import Theorems.hex_e6.hex_4b.Thm_PI_DivPowInteg_Gen_powXR_holds
import Theorems.hex_37.hex_74.Thm_PI_DivPowInteg_Gen_vanL_holds
import Theorems.hex_a5.hex_9a.Thm_PI_DivPowInteg_Gen_vanR_holds
import Theorems.hex_27.hex_4c.Thm_PI_DivPowInteg_Top_divPowInteg_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.DivPowInteg :=
  PI.DivPowInteg.Top.divPowInteg_of PI.DivPowInteg.Gen.powXL_holds PI.DivPowInteg.Gen.powXR_holds
    PI.DivPowInteg.Gen.vanL_holds PI.DivPowInteg.Gen.vanR_holds
