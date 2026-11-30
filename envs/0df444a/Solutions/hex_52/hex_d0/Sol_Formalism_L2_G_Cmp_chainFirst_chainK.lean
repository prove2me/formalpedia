-- Prove2me | solution 1 for Formalism.L2.G.Cmp.chainFirst_chainK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:03:02.781543+00:00
-- url     : https://prove2.me/submissions/1f8b4e9b-6b73-4b9f-9c8b-0ba248d25312

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Theorems.hex_e5.hex_3a.Thm_Formalism_L2_G_Cmp_chainFirst_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (M : CmpMaps c Tw u w h Lv) (j : ℕ) (hj : j ≤ D.R.m)
    (x : ((Tw.fm u (D.what₂.muAt w)).lat 0).V) :
    (chainFirst M).chainK j (M.cmp 0 x) = M.cmp j (KLchain j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (chainFirst M).Kz j ((chainFirst M).chainK j (M.cmp 0 x)) = _
    rw [ih (by omega), chainFirst_apply M j (by omega)]
    rfl
end Formalism.L2.G.Cmp
