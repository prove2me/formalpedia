-- Prove2me | solution 1 for Formalism.HermitianLattices.StabilizerLevels.extension_over_base_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:31:03.213583+00:00
-- url     : https://prove2.me/submissions/0f9c5427-ad5c-455d-96b4-d01481db258a

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Theorems.hex_6a.hex_9e.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_hostEOverF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
namespace Formalism.HermitianLattices.StabilizerLevels
theorem _root_.solution : HostEOverF := PfB.hostEOverF
end Formalism.HermitianLattices.StabilizerLevels
