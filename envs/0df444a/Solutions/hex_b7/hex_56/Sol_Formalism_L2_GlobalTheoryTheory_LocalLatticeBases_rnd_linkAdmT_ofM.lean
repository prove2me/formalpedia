-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_linkAdmT_ofM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:23.496646+00:00
-- url     : https://prove2.me/submissions/8ec469cd-e943-4431-aeea-0e587a467078

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_upNat_of_tied
import Theorems.hex_9a.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dnNat_of_tied
import Theorems.hex_ff.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_linkAdmT_ofN
import Theorems.hex_34.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_splitAtT_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → RUpLocM Tf ∧ RDnLocM Tf) :
    LinkAdmT :=
  rnd_linkAdmT_ofN fun D u Tf hc =>
    ⟨upNat_of_tied Tf, dnNat_of_tied Tf, (h D u Tf hc).1, (h D u Tf hc).2, splitAtT_of_tied Tf.atT⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
