-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.eps_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:11:56.878012+00:00
-- url     : https://prove2.me/submissions/0dcb03a1-71af-4b07-b6ed-71385166975b

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Theorems.hex_60.hex_57.Thm_GroundTheory_Automorphic_ArchWhittaker_eps_mul_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution : eps⁻¹ = eps := inv_eq_of_mul_eq_one_right eps_mul_eps
end GroundTheory.Automorphic.ArchWhittaker
