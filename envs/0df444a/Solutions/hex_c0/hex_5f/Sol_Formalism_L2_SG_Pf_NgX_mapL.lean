-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NgX_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T10:21:56.616777+00:00
-- url     : https://prove2.me/submissions/95db916f-0758-419d-baff-2e4795498b11

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_50.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
import Theorems.hex_03.hex_64.Thm_Formalism_L2_SG_Pf_gmap_ideal_smul
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL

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
theorem _root_.solution (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') :
    NgX (Formalism.HermitianLatticesTheory.gmap β Λ) g (mapL β hβ F) (mapL β hβ F') = Formalism.HermitianLatticesTheory.gmap β (NgX Λ g F F') := by
  rw [NgX, NgX, gmap_sup', gmap_sup', gmap_ideal_smul, XLam_mapL β hβ, XLam_mapL β hβ]
end Formalism.L2.SG.Pf
