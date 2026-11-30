-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.withGatC_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:08:14.895424+00:00
-- url     : https://prove2.me/submissions/6a36a201-1878-416b-9e77-667df800b926

import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Definitions.hex_4c.hex_46.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGat
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Theorems.hex_9a.hex_fd.Thm_Formalism_MainNotions_Inhab_levAll_trans
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u w h) (c : ((withGatC D h0 rOf eOf bs).gat u w h).comp)
    (L L' : ((withGatC D h0 rOf eOf bs).gat u w h).P.Tup) (hL : ((withGatC D h0 rOf eOf bs).gat u w h).P.IsLatTup L)
    (hL' : ((withGatC D h0 rOf eOf bs).gat u w h).P.IsLatTup L') :
    ∃ γ : (((withGatC D h0 rOf eOf bs).gat u w h).lev c).Γ, L' = (((withGatC D h0 rOf eOf bs).gat u w h).lev c).smul γ L :=
  levAll_trans _ L L' hL hL'
end Formalism.MainNotions.Inhab
