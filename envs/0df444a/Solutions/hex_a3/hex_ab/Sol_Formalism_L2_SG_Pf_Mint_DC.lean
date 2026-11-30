-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Mint_DC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:48.351723+00:00
-- url     : https://prove2.me/submissions/bc2485b8-e797-4832-ad32-7fca6fbba382

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_69.hex_e5.Thm_P2M_Formalism_L2_SG_Pf_gmap_inf__d4ed12e58a2b
import Theorems.hex_5c.hex_d9.Thm_P2M_Formalism_L2_SG_Pf_gmap_span__9c7d7654c630
import Theorems.hex_10.hex_7c.Thm_Formalism_L2_SG_Pf_coe_gmap
import Theorems.hex_03.hex_64.Thm_Formalism_L2_SG_Pf_gmap_ideal_smul
import Theorems.hex_d7.hex_81.Thm_Formalism_L2_SG_Pf_NLam_Apart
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
theorem _root_.solution (g : ℕ) (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F₁) (hf : ∀ a, frame F₂ a = n (m (frame F₁ a)))
    (hz : F₂.zt = n (m F₁.zt)) (hL : IsLift Λ F) (hL₁ : IsLift Λ F₁) :
    Mint Λ g F F₂ = Formalism.HermitianLatticesTheory.gmap n (Mint Λ g F F₁) := by
  have hM : UU Λ F F₂ ⊓ Ideal.span {(g : 𝓞 E)} • Λ =
      Formalism.HermitianLatticesTheory.gmap n (UU Λ F F₁ ⊓ Ideal.span {(g : 𝓞 E)} • Λ) := by
    rw [gmap_inf', gmap_ideal_smul, hn.1.2, UU_DC hn hm hf hz hL hL₁]
  have h2 : (fun x => (g : E)⁻¹ • n x) = (fun x => n ((g : E)⁻¹ • x)) :=
    funext fun x => (map_smul n _ x).symm
  rw [Mint, Mint, gmap_span', Set.image_union, ← coe_gmap, NLam_Apart hn hL, hM, coe_gmap, Set.image_image,
    Set.image_image, h2]
end Formalism.L2.SG.Pf
