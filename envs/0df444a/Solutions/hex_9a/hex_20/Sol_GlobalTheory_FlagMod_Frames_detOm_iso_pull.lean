-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.detOm_iso_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:10:05.934616+00:00
-- url     : https://prove2.me/submissions/e1671e14-2991-4c91-98fc-0c78736b776a

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
theorem _root_.solution (h : (FlagMod.detOm Y).IsLB) : LBIso F.detOm ((FlagMod.detOm Y).pull π) :=
  LBIso.chartPull (A := FlagMod.detOm Y) (h := π)
    ⟨fun k => (F.M k).toMChart, F.le, fun y k k' hk hk' => by
      refine (map_inv _ _).trans (Eq.trans (congrArg (·⁻¹) ?_) (map_inv _ _).symm)
      refine (gm_res (𝟙 Z) y (inf_le_inf (F.le k) (F.le k') : F.U k ⊓ F.U k' ≤ π ⁻¹ᵁ ((F.M k).U ⊓ (F.M k').U))
        ⟨hk, hk'⟩ (pullU π _ (detChg (F.M k).toMChart (F.M k').toMChart))).trans ?_
      exact (gm_pull (𝟙 Z) π y ((F.M k).U ⊓ (F.M k').U) ⟨F.le k hk, F.le k' hk'⟩ _).trans (by rw [Category.id_comp]; rfl)⟩
    (chartPullPull _ π π rfl) (PolBaseChange.lbIso_refl h)
end GlobalTheory.FlagMod.Frames
