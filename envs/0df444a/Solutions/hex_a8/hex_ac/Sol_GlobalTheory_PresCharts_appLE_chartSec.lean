-- Prove2me | solution 1 for GlobalTheory.PresCharts.appLE_chartSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:20.810824+00:00
-- url     : https://prove2.me/submissions/f494b884-2098-438c-b38d-ce080757728b

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_71.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartsSquareZeroPresentedScheme
import Theorems.hex_1a.hex_76.Thm_GlobalTheory_PresCharts_appLE_congr
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_PresCharts_specMap_appLE_top
import Theorems.hex_33.hex_db.Thm_P2M_GlobalTheory_PresCharts_fromSpec_appLE__SpecIso_07344ba97051
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PresCharts
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {X₀ : Scheme.{0}}
  {s₀ : X₀ ⟶ Sp R₀} {S : Sys I π s₀} {X : Scheme.{0}} {s : X ⟶ Sp R} {i : X₀ ⟶ X}
namespace GlobalTheory.PresCharts
theorem _root_.solution (P : S.Presents s i) (T : AffOp X₀) (hT : T.unop.1 ≤ i ⁻¹ᵁ chartOpen P T) :
    i.appLE (chartOpen P T) T.unop.1 hT = chartSec P T ≫ CommRingCat.ofHom (S.p T) := by
  have hf : ⊤ ≤ (affPt s₀ T.unop) ⁻¹ᵁ T.unop.1 := (IsAffineOpen.fromSpec_preimage_self T.unop.2).ge
  have k : (affPt s₀ T.unop).appLE T.unop.1 ⊤ hf ≫ (Scheme.ΓSpecIso Γ(X₀, T.unop.1)).hom = 𝟙 _ :=
    fromSpec_appLE_ΓSpecIso T.unop.2 hf
  have e1 : (⊤ : (Sp (Sec s₀ T.unop.1)).Opens) ≤ (affPt s₀ T.unop ≫ i) ⁻¹ᵁ chartOpen P T :=
    hf.trans (Scheme.Hom.preimage_mono _ hT)
  calc i.appLE (chartOpen P T) T.unop.1 hT
      = i.appLE (chartOpen P T) T.unop.1 hT ≫ ((affPt s₀ T.unop).appLE T.unop.1 ⊤ hf ≫
          (Scheme.ΓSpecIso Γ(X₀, T.unop.1)).hom) := by rw [k, Category.comp_id]
    _ = (affPt s₀ T.unop ≫ i).appLE (chartOpen P T) ⊤ e1 ≫ (Scheme.ΓSpecIso Γ(X₀, T.unop.1)).hom := by
        rw [← Scheme.Hom.appLE_comp_appLE (affPt s₀ T.unop) i _ _ _ hT hf]
        exact (Category.assoc _ _ _).symm
    _ = (spMap (S.p T) ≫ P.y T).appLE (chartOpen P T) ⊤ ((P.red T) ▸ e1) ≫
          (Scheme.ΓSpecIso Γ(X₀, T.unop.1)).hom := by
        rw [appLE_congr (P.red T).symm _ _ e1]
    _ = (chartSec P T ≫ CommRingCat.ofHom (S.p T) : Γ(X, chartOpen P T) ⟶ Γ(X₀, T.unop.1)) := by
        rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (preimage_chartOpen P T).ge le_top]
        refine (Category.assoc _ _ _).trans ?_
        unfold chartSec
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        congr 1
        exact specMap_appLE_top _ _
end GlobalTheory.PresCharts
