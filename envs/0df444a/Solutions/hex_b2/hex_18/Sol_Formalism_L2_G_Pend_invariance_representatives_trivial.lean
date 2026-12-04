-- Prove2me | solution 1 for Formalism.L2.G.Pend.invariance_representatives_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:53.348792+00:00
-- url     : https://prove2.me/submissions/d34274ab-2768-4125-8cf7-628680f9559f

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_3b.hex_ce.Thm_Formalism_L2_G_Pend_kapStab_of_trivStab
import Theorems.hex_1e.hex_c2.Thm_Formalism_L2_G_Pend_stabGeo_of_trivStab
import Theorems.hex_1d.hex_a7.Thm_Formalism_L2_G_Pend_pC_ne_zero
import Theorems.hex_1e.hex_72.Thm_Formalism_L2_G_Pend_invariance_representatives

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
    {Gd : ∀ j, (X.Pj j).Xsp → Prop} (hT : ∀ j c, (X.Lv.lev j c).TrivStab) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    DelEquivOn X ℂ_[p] Gd → VtIn X Gd → Formalism.MainNotions.FormalGroupSystem.MinkowskiCounting D X (pendR X E hfin hst be ThR) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  intro hD hV
  exact invariance_representatives X E hfin hst be D ThR hD hV (stabGeo_of_trivStab X ℂ_[p] hfin ThR hT)
    (kapStab_of_trivStab X ℂ_[p] pC_ne_zero hT)
end Formalism.L2.G.Pend
