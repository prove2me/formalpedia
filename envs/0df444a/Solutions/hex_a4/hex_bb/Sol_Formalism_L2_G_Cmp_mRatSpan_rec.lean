-- Prove2me | solution 1 for Formalism.L2.G.Cmp.mRatSpan_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:08:57.289336+00:00
-- url     : https://prove2.me/submissions/35c0ba29-f8f3-4188-ba16-6a854f48bca1

import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Definitions.hex_36.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanRec
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
theorem _root_.solution (h : ValRat c) u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    MRatSpan (D.gat u w hg).P (D.gat u w hg).comp (c.embW u w hg) (D.gat u w hg).M := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  · refine (c.cmp_M u w hg).symm.le.trans ?_
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨equivRec c h u w hg x, ?_, rfl⟩
    show c.cmp u w hg x ∈ (D.gat u w hg).M
    rw [← c.cmp_M u w hg]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
end Formalism.L2.G.Cmp
