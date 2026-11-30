-- Prove2me | solution 1 for PositivityTheory.PfBern.Props1.existsAddChar_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:42.471698+00:00
-- url     : https://prove2.me/submissions/3937b44b-7f31-48d0-9e68-c7df67363256

import Mathlib
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Theorems.hex_4e.hex_ca.Thm_GroundTheory_LocalField_exists_addChar_continuous_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props1
open PositivityTheory.PfBern.Assembly
namespace PositivityTheory.PfBern.Props1
theorem _root_.solution : ExistsAddChar := fun k _ _ _ _ =>
  GroundTheory.LocalField.exists_addChar_continuous_ne_one (K := k)
end PositivityTheory.PfBern.Props1
