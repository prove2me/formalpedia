-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.restMemb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:48.925967+00:00
-- url     : https://prove2.me/submissions/e5d2f75f-444a-4860-a05c-65841b2bf4d9

import Definitions.hex_86.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembershipOfThreeParts
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
import Definitions.hex_c8.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembFinal
import Theorems.hex_af.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_membership_of_three_parts
import Theorems.hex_5c.hex_91.Thm_Formalism_MainNotions_Proposition5Numerics_restDdG_holds
import Theorems.hex_98.hex_cf.Thm_Formalism_MainNotions_Proposition5Numerics_restValBdG
import Theorems.hex_f5.hex_39.Thm_Formalism_MainNotions_Proposition5Numerics_restXXG_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestMemb D CLa Ck Crk Cdeg :=
  membership_of_three_parts restValBdG restXXG_b restDdG_holds D CLa Ck Crk Cdeg
end Formalism.MainNotions.Proposition5Numerics
