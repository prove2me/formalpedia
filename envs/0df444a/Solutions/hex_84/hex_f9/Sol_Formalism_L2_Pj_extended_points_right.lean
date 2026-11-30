-- Prove2me | solution 1 for Formalism.L2.Pj.extended_points_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:06.692207+00:00
-- url     : https://prove2.me/submissions/fe20ce8d-c257-4664-9408-b32969149110

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E)
namespace Formalism.L2.Pj
theorem _root_.solution (la : HeightOneSpectrum (𝓞 B.KO)) (y : E.Pt' la) :
    (xplus X E hM).pt66 la (.inr y) = E.extendedPointBaseChange la y := rfl
end Formalism.L2.Pj
