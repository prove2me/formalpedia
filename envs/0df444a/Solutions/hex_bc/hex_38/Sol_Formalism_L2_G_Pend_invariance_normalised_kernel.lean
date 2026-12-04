-- Prove2me | solution 1 for Formalism.L2.G.Pend.invariance_normalised_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:09:16.425916+00:00
-- url     : https://prove2.me/submissions/ab221632-2793-448c-8d91-0bd6e5b49d31

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_e4.hex_b9.Thm_Formalism_L2_G_Pend_invariance_on_equivariant_values

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (_root_.Formalism.L2.G.Pend.K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
namespace Formalism.L2.G.Pend
theorem _root_.solution (D : Formalism.BasicNotions.D7) {Gd : ∀ j, (X.Pj j).Xsp → Prop} :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    DelEquivOn X ℂ_[p] Gd → VtIn X Gd → GeoLaw X ℂ_[p] Th0 → KapStab X ℂ_[p] →
      Formalism.MainNotions.FormalGroupSystem.MinkowskiCounting D X (pendN X E hfin hst be Th0) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  intro hD hV hG hK j hj c L La' γ G hGv hL hL'
  exact invariance_on_equivariant_values X E hfin hst be Th0 hD hG hK j hj c L La' γ G (hV j G hGv) hL hL'
end Formalism.L2.G.Pend
