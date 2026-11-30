-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.coe_Ad_GL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:22.111543+00:00
-- url     : https://prove2.me/submissions/2e6a2a57-53de-4b29-a5a2-257f8bef08e4

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion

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
theorem _root_.solution (g : FiltrationCocycleLiftCriterion) (X : gl2) : ((hGL2.Ad g X : gl2) : Matrix (Fin 2) (Fin 2) ℝ) =
    ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * X *
      (((g⁻¹ : FiltrationCocycleLiftCriterion) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := rfl
end GroundTheory.Automorphic.ArchWhittaker
