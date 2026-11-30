-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UU_DC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:38.509311+00:00
-- url     : https://prove2.me/submissions/59b9d4d9-20b6-46b3-8cdf-847c1accbcc7

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_50.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
import Theorems.hex_83.hex_43.Thm_Formalism_L2_SG_Pf_UU_eq
import Theorems.hex_d7.hex_81.Thm_Formalism_L2_SG_Pf_NLam_Apart
import Theorems.hex_f8.hex_da.Thm_Formalism_L2_SG_Pf_Apart_DC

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
    UU Λ F F₂ = Formalism.HermitianLatticesTheory.gmap n (UU Λ F F₁) := by
  rw [UU_eq, UU_eq, Apart_DC hn hm hf hz hL₁, gmap_sup', NLam_Apart hn hL]
end Formalism.L2.SG.Pf
