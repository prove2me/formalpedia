-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.TAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:58.494506+00:00
-- url     : https://prove2.me/submissions/28cf699f-96bf-4739-bed3-c10bb870a109

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_FlagMod_Frames_ev_T_none
import Theorems.hex_c1.hex_5b.Thm_GlobalTheory_FlagMod_ev_thRat_mul
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod.Frames
theorem _root_.solution (k k' k'' : F.J) (z : Sp S ⟶ Z) (h₁ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'))
    (h₂ : ⊤ ≤ z ⁻¹ᵁ (F.U k' ⊓ F.U k'')) (h₃ : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k'')) :
    F.TAt k k' z h₁ * F.TAt k' k'' z h₂ = F.TAt k k'' z h₃ := by
  funext ix
  apply Units.ext
  rcases ix with _ | ⟨σ, i⟩
  · have a := F.inM (le_preimage_mono inf_le_left h₁) rfl
    have b := F.inM (le_preimage_mono inf_le_right h₁) rfl
    have d := F.inM (le_preimage_mono inf_le_right h₂) rfl
    exact (congrArg₂ (· * ·) (F.ev_T_none k k' z h₁ rfl (le_preimage_inf a b))
      (F.ev_T_none k' k'' z h₂ rfl (le_preimage_inf b d))).trans
      ((ev_thRat_mul _ _ _ _ _ _ (le_preimage_inf a d)).trans (F.ev_T_none k k'' z h₃ rfl _).symm)
  · exact F.ev_B_diag_mul k k' k'' z h₁ h₂ h₃ σ i
end GlobalTheory.FlagMod.Frames
