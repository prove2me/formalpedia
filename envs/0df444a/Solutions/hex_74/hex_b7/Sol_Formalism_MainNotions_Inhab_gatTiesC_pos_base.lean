-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.gatTiesC_pos_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:56:38.128421+00:00
-- url     : https://prove2.me/submissions/13555b10-c206-4e6b-abfc-2e3f852ab09f

import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Definitions.hex_4c.hex_46.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGat
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_41.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e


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
theorem _root_.solution (u) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo (gPsi (H := D.host) (served_of h))))
      (bs u (D.what₂.places.resChar w)))
    {x : ↥(D.R.Psi)} (hx : x ∈ bs u (D.what₂.places.resChar w))
    (s : Fin (orderOf (gPsi (H := D.host) (served_of h)))) :
    D.eTau ((gatTiesC D h0 rOf eOf bs).gat_pos u w h ⟨orbIdx (gPsi (served_of h)) x, s⟩) =
      x * gPsi (served_of h) ^ (s : ℕ) :=
  (D.eTau.apply_symm_apply _).trans (orbEquiv_idx _ _ hT hx s)
end Formalism.MainNotions.Inhab
