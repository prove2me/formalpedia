-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:09.932122+00:00
-- url     : https://prove2.me/submissions/bbf41879-ebb0-4630-8b2f-3e306f65c0dc

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_41.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbEquiv_idx_42816b87ca5e
import Theorems.hex_fe.hex_e8.Thm_P2M_Formalism_BasicNotions_Examples__gatTies_pos_74a5b0307c41

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (u) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo (gPsi (H := D.host) (served_of h))))
      (bs u (D.what₂.places.resChar w)))
    {x : ↥(D.R.Psi)} (hx : x ∈ bs u (D.what₂.places.resChar w))
    (s : Fin (orderOf (gPsi (H := D.host) (served_of h)))) :
    D.eTau ((gatTies D h0 rOf bs).gat_pos u w h ⟨orbIdx (gPsi (served_of h)) x, s⟩) =
      x * gPsi (served_of h) ^ (s : ℕ) := by
  exact (gatTies_pos D h0 rOf bs u w h _ s).trans (orbEquiv_idx (gPsi (served_of h)) _ hT hx s)
end Formalism.BasicNotions.Examples₂
