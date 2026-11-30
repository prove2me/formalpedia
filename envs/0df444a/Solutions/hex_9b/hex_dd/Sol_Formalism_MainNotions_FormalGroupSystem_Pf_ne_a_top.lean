-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ne_a_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:22.617714+00:00
-- url     : https://prove2.me/submissions/2dd586ef-c306-4e09-b73e-f0e234b68d55

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_aT_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
variable (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (hT : GatTies D) (hL : Formalism.MainNotions.G.LatTied hT X Y)
  (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  (t0 : Formalism.MainNotions.G.HH D) (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w))
include hL ht0
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : Fin ((D.gat u w hg).P.n' (Y.vOf u w hg t0)))
    (hs : s ∈ (Y.Fl u w hg).TT (Y.vOf u w hg t0)) :
    ((Y.Fl u w hg).a (Y.vOf u w hg t0) s : ℝ) ≤ 2 * L.sc.a := by
  obtain ⟨_, h2, h3, _⟩ := ((hL u w hg).2.2.2.2.2.2 t0 ht0).2 s
  rw [(h3 hs).1]
  unfold Formalism.MainNotions.G.aL
  rw [dif_pos (h2.1 hs)]
  exact ne_aT_le _
end Formalism.MainNotions.FormalGroupSystem.Pf
