-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.membership_of_three_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:05.257927+00:00
-- url     : https://prove2.me/submissions/e163effa-689a-492e-8613-01ba392297c2

import Definitions.hex_9c.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecIdentity
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan
import Definitions.hex_ff.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ImportsAlt
import Definitions.hex_37.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembAlgF
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
import Definitions.hex_55.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembLabF
import Definitions.hex_86.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembershipOfThreeParts
import Theorems.hex_23.hex_8d.Thm_Formalism_MainNotions_Proposition5Numerics_decomposition_of_three_parts
import Theorems.hex_59.hex_82.Thm_Formalism_MainNotions_Proposition5Numerics_membership_of_four_parts
import Theorems.hex_6e.hex_02.Thm_Formalism_MainNotions_Proposition5Numerics_restAlgG
import Theorems.hex_c5.hex_84.Thm_Formalism_MainNotions_Proposition5Numerics_restDegG
import Theorems.hex_c5.hex_03.Thm_Formalism_MainNotions_Proposition5Numerics_restLabG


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
theorem _root_.solution (hVB : RestValBdG) (hXX : RestXXG) (hDd : RestDdG) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) :
    RestMemb D CLa Ck Crk Cdeg :=
  membership_of_four_parts (decomposition_of_three_parts hVB hXX hDd) restAlgG restDegG restLabG D CLa Ck Crk Cdeg
end Formalism.MainNotions.Proposition5Numerics
