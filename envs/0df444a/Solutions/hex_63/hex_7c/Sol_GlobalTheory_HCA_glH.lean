-- Prove2me | solution 1 for GlobalTheory.HCA.glH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:32:42.45613+00:00
-- url     : https://prove2.me/submissions/39cb61c6-3160-4732-91d3-4cced72710dc

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_f9.hex_85.Def_GroundTheory_AutomorphicForms_GKModules_RightRegular
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Theorems.hex_0a.hex_af.Thm_GroundTheory_Automorphic_isExpLieAlgebra_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic
open GlobalTheory GlobalTheory.HCA
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (E : Type) [Field E] [NumberField E] (a : ℕ)
namespace GlobalTheory.HCA
theorem _root_.solution : IsExpLieAlgebra (glG E a) (glL E a) := isExpLieAlgebra_top
end GlobalTheory.HCA
