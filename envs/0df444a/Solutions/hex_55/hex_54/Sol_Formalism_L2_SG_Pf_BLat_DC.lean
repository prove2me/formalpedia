-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BLat_DC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:35.35314+00:00
-- url     : https://prove2.me/submissions/9384cc51-935e-443a-9dd4-bcc6c79358e4

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_69.hex_e5.Thm_P2M_Formalism_L2_SG_Pf_gmap_inf__d4ed12e58a2b
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_SG_Pf_gmap_toO
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_SG_Pf_spanE_gmap
import Theorems.hex_7b.hex_21.Thm_Formalism_L2_SG_Pf_UU_DC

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
variable {F : LFlag S r T} {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F₁) (hf : ∀ a, frame F₂ a = n (m (frame F₁ a)))
    (hz : F₂.zt = n (m F₁.zt)) (hL : IsLift Λ F) (hL₁ : IsLift Λ F₁) :
    BLat Λ F F₂ = Formalism.HermitianLatticesTheory.gmap n (BLat Λ F F₁) := by
  rw [BLat, BLat, UUE, UUE, UU_DC hn hm hf hz hL hL₁, spanE_gmap, gmap_inf', gmap_toO, hn.1.2]
end Formalism.L2.SG.Pf
