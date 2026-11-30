-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:50:13.056509+00:00
-- url     : https://prove2.me/submissions/88533f58-132c-4798-a584-d0873e447aa5

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Theorems.hex_61.hex_54.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_isAutLam_inv
import Theorems.hex_6e.hex_92.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_inv_sub
import Theorems.hex_32.hex_cc.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_xflag_mono
import Theorems.hex_85.hex_c4.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_xsp_le_orth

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.RelativeIndexFlags
theorem _root_.solution {T : E} {F : LFlag S r T} {a : S.V ≃ₗ[E] S.V} (ha : a ∈ NLam Λ F) :
    a⁻¹ ∈ NLam Λ F :=
  ⟨isAutLam_inv Λ ha.1, fun j x hx => inv_sub (xflag_mono F j) (ha.2.1 j) x hx,
    fun x hx => inv_sub (xsp_le_orth F) ha.2.2 x hx⟩
end Formalism.L2.SG.Pf.RelativeIndexFlags
