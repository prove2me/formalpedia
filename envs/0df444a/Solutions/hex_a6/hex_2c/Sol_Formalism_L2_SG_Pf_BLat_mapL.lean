-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BLat_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:58.060133+00:00
-- url     : https://prove2.me/submissions/533049e8-d8b0-4740-934b-8c4deb505c60

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_69.hex_e5.Thm_P2M_Formalism_L2_SG_Pf_gmap_inf__d4ed12e58a2b
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_SG_Pf_gmap_toO
import Theorems.hex_93.hex_7c.Thm_Formalism_L2_SG_Pf_UUE_mapL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') :
    BLat (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) (mapL β hβ F') = Formalism.HermitianLatticesTheory.gmap β (BLat Λ F F') := by
  rw [BLat, BLat, UUE_mapL β hβ, gmap_inf', gmap_toO]
end Formalism.L2.SG.Pf
