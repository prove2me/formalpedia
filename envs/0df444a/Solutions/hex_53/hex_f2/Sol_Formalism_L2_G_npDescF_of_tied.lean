-- Prove2me | solution 1 for Formalism.L2.G.npDescF_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:57:48.63019+00:00
-- url     : https://prove2.me/submissions/94596070-08fb-419d-bb83-32fefa42eb3f

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_9b.hex_6f.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleFamilyNoKernel
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Theorems.hex_d0.hex_3e.Thm_Formalism_L2_G_Cmp_CmpTied_valRat
import Theorems.hex_58.hex_3f.Thm_Formalism_L2_G_Cmp_npDescF_of_valRatF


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : GroupCompatibilityFamily Fm) : NPDescF Fm := by
  refine Cmp.npDescF_of_valRatF Fm ?_
  obtain ⟨x0, h0⟩ := h
  exact ⟨x0, fun x hx i hx1 => by
    obtain ⟨G⟩ := h0 x hx i hx1
    exact Cmp.CmpTied.valRat G.cmp⟩
end Formalism.L2.G
