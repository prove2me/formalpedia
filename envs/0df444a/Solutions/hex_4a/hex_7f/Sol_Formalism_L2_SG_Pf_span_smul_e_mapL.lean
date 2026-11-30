-- Prove2me | solution 1 for Formalism.L2.SG.Pf.span_smul_e_mapL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:51:59.37161+00:00
-- url     : https://prove2.me/submissions/0c2cefbe-9c06-4f8d-b47d-e7f4146e602d

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630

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
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (F : LFlag S r T) (c : Fin r → E) :
    Submodule.span (𝓞 E) (Set.range fun a => c a • (mapL β hβ F).fl.e a) =
      Formalism.HermitianLatticesTheory.gmap β (Submodule.span (𝓞 E) (Set.range fun a => c a • F.fl.e a)) := by
  have h : (fun a => c a • (mapL β hβ F).fl.e a) = (β ∘ fun a => c a • F.fl.e a) := by
    funext a; exact (map_smul β _ _).symm
  rw [gmap_span', ← Set.range_comp, h]
end Formalism.L2.SG.Pf
