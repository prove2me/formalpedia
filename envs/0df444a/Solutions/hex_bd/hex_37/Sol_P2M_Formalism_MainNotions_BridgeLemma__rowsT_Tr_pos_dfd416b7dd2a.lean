-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_Tr_pos_dfd416b7dd2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:25:38.720812+00:00
-- url     : https://prove2.me/submissions/cabf5845-ef01-48dc-a458-d25d92215bb8

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (w : D.what₂.Word) : 0 < Tr D w := by
  unfold Tr
  first
    | exact_mod_cast (D.mem w).A.T_pos
    | exact_mod_cast (D.mem w).A.hT
    | exact_mod_cast (D.mem w).A.pos
    | exact_mod_cast (D.mem w).A.prime.pos
    | exact_mod_cast (D.mem w).A.hprime.pos
    | exact_mod_cast (D.mem w).A.T_prime.pos
    | exact_mod_cast (D.mem w).A.hT.pos
end Formalism.MainNotions.BridgeLemma₂
