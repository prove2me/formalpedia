-- Prove2me | solution 1 for Formalism.L2.DIV.LinkGCl.linkG_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T21:41:02.105486+00:00
-- url     : https://prove2.me/submissions/93f69286-aa1d-4da3-abf6-c1f7db09d9c2

import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_AdmissibleClasses_LinkGCl
import Theorems.hex_07.hex_f9.Thm_Formalism_L2_DIV_LinkGCl_gTiedF_of_sel
import Theorems.hex_25.hex_9e.Thm_Formalism_L2_DIV_LinkGCl_admissible_tops_of_class
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_00.hex_d4.Thm_Formalism_L2_G_linkG_concrete5
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LinkGCl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2.Top3
variable {eps : ℝ}
namespace Formalism.L2.DIV.LinkGCl
theorem _root_.solution (𝒜 : FamClass) (sel : Formalism.L2.TSel 𝒜) : Closed (D3 3 𝒜) fun Fm _ => LinkG Fm :=
  Formalism.L2.G.linkG_concrete5 (D3 3 𝒜)
    (Closed.of_class fun Fm _ hc => gTiedF_of_sel Fm (sel Fm (d3_a hc)))
    (Closed.of_class fun Fm _ hc => admissible_tops_of_class Fm hc)
end Formalism.L2.DIV.LinkGCl
