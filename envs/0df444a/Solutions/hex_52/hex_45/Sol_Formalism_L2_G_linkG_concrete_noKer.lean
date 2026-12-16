-- Prove2me | solution 1 for Formalism.L2.G.linkG_concrete_noKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:30:08.34411+00:00
-- url     : https://prove2.me/submissions/c9ccdb08-0fa8-4a89-aaf4-ab31d82e2532

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Theorems.hex_bd.hex_6e.Thm_Formalism_L2_G_stdSubF_of_tied
import Theorems.hex_33.hex_ed.Thm_Formalism_L2_G_gatEF_of_tied
import Theorems.hex_53.hex_f2.Thm_Formalism_L2_G_npDescF_of_tied
import Theorems.hex_81.hex_f9.Thm_Formalism_L2_G_link_of_local_closed
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G
theorem _root_.solution (𝒞 : FamClass) (h : Loc)
    (hT : Closed 𝒞 fun Fm _ => GroupCompatibilityFamily Fm) (h2 : Closed 𝒞 fun Fm _ => Adm2F Fm) :
    Closed 𝒞 fun Fm _ => LinkG Fm :=
  link_of_local_closed 𝒞 h (hT.imp fun Fm _ _ ht => gatEF_of_tied Fm ht) (hT.imp fun Fm _ _ ht => stdSubF_of_tied Fm ht)
    h2 (hT.imp fun Fm _ _ ht => npDescF_of_tied Fm ht)
end Formalism.L2.G
