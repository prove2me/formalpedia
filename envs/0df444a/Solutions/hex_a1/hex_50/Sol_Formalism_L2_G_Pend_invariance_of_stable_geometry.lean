-- Prove2me | solution 1 for Formalism.L2.G.Pend.invariance_of_stable_geometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:40.935584+00:00
-- url     : https://prove2.me/submissions/b17c6a78-197e-4cab-8ed8-05416b0e230d

import Definitions.hex_ee.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SysC
import Definitions.hex_22.hex_dc.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCoefficients
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Theorems.hex_b7.hex_3e.Thm_Formalism_L2_G_Pend_vtIn_GdC
import Theorems.hex_d5.hex_b9.Thm_Formalism_L2_G_Pend_delEquivOn_GdC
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
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmbC X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : LTIso g) {T : Type} (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p])
namespace Formalism.L2.G.Pend
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E.toCEmb
    StabGeo X ℂ_[p] hfin (thFOf X pos F) → KapStab X ℂ_[p] → Formalism.MainNotions.FormalGroupSystem.MinkowskiCounting D X (pendT X E hfin hst hLT pos F) := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E.toCEmb
  exact invariance_representatives X E.toCEmb hfin hst (beLT hLT) D (thFOf X pos F) (delEquivOn_GdC X ℂ_[p]) (vtIn_GdC X ℂ_[p])
end Formalism.L2.G.Pend
