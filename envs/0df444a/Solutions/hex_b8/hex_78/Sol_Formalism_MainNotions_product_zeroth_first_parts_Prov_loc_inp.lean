-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.Prov.loc_inp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:19.075854+00:00
-- url     : https://prove2.me/submissions/de7a0300-61ce-4534-81b2-8bf22d3fe9c5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Theorems.hex_66.hex_2a.Thm_Formalism_MainNotions_product_zeroth_first_parts_Prov_loc_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
namespace Formalism.MainNotions.product_zeroth_first_parts
namespace Prov
theorem _root_.solution {D : Formalism.BasicNotions.D7} (X : Prov D) (i : D.jet.Sit) : (X.loc i).Inp := ⟨(D.jet.loc i).five_le_l, X.loc_even i⟩
end Prov
end Formalism.MainNotions.product_zeroth_first_parts
