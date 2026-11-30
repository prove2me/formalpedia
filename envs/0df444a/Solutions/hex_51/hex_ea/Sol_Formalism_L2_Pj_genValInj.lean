-- Prove2me | solution 1 for Formalism.L2.Pj.genValInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:37:27.671869+00:00
-- url     : https://prove2.me/submissions/481c54ad-783c-424a-8a3f-67bcdcb70973

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_d5.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAddIntNonneg
import Definitions.hex_ad.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
import Theorems.hex_a4.hex_50.Thm_Formalism_L2_Pj_rule_eq_zero_of_genSpec
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp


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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {T : Top D}
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (hS : GenSpecSt (T.Q.Xo j) T.Q.c hG) : GenValInjSt h j hG := by
  intro w g hg
  have hC : (g : T.R j) ∈ T.C j w := cutR_le T.C j w g.2
  have hsec := ((mem_cusp _ _ _ _ _ _).1 hC).1
  apply Subtype.ext
  exact rule_eq_zero_of_genSpec (h.evalWD j hj) hG (h.allTest j hj) hS hsec.1 hsec.2 hg
end Formalism.L2.Pj
