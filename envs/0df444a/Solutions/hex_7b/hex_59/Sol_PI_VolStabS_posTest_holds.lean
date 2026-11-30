-- Prove2me | solution 1 for PI.VolStabS.posTest_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:40.861137+00:00
-- url     : https://prove2.me/submissions/6a1f5785-cbcf-4931-93a6-482f0ca04a28

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_39.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosTest
import Theorems.hex_78.hex_1c.Thm_PI_VolStabS_posTest_of
import Theorems.hex_95.hex_df.Thm_PI_VolStabS_testNear_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution : PosTest := posTest_of testNear_holds
end PI.VolStabS
