-- Prove2me | solution 1 for Formalism.L2.SG.Pf.mem_xsp_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:58:11.388643+00:00
-- url     : https://prove2.me/submissions/3a8ff644-748d-4de3-b569-347a81b730fa

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Theorems.hex_f7.hex_ca.Thm_Formalism_L2_SG_Pf_xflag_r
import Theorems.hex_51.hex_f7.Thm_Formalism_L2_SG_Pf_mem_xflag_of_frame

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {T₁ T₂ : E} {F₁ : LFlag S r T₁} {F₂ : LFlag S r T₂} {γ : S.V ≃ₗ[E] S.V}
    (hF : ∀ a, frame F₂ a = γ (frame F₁ a)) (x : S.V) :
    x ∈ Xsp F₂ ↔ γ.symm x ∈ Xsp F₁ := by
  rw [← xflag_r, ← xflag_r]
  exact mem_xflag_of_frame hF r x
end Formalism.L2.SG.Pf
