-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.exists_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:38:20.091316+00:00
-- url     : https://prove2.me/submissions/7de4212e-6f81-4ac5-922d-d6987af2c85a

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_96.hex_be.Thm_PositivityTheory_Xgn_GermSystem_trunc_jQ
import Theorems.hex_ac.hex_1f.Thm_PositivityTheory_Xgn_GermSystem_PP_coord
import Theorems.hex_cf.hex_bd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_PP_gen
import Theorems.hex_6d.hex_5f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_PP_sq
import Theorems.hex_d2.hex_4b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_val_scale
import Theorems.hex_10.hex_a3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_series
import Theorems.hex_30.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pe_pt
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_58.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_series
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d n : ℕ}
variable (g g₂ : GermAt t x d)
variable {g g₂} {φ : Q S d 1} (hφ : ∀ m, g₂.x m = PP m g.x φ)
include hφ
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution : ∃ lam : PS S 2 d, LamEq g g₂ φ lam := by
  let b : Fin 2 → Q S d 2 := bb φ
  have hb : ∀ m (i : Fin 2), homAt x (jQ m b) ≫ jptG t x d g.x m i = jptG t x d g₂.x m i := fun m i => by
    rw [PP_gen, PP_gen, PP_sq, sq_gen, PP_coord hφ]
    fin_cases i <;> rfl
  obtain ⟨lam, hlam⟩ := GermB.exists_series t x d (n := 2)
    (fun m => cφG t ![jptG t x d g₂.x m (0 : Fin 2), jptG t x d g₂.x m (1 : Fin 2)]) (cε 2) _ (cε 2)
    (fun m => g₂.e m) g₂.frame.gen
    (fun m => LB.pullGen t.PP.L (cφG t ![jptG t x d g.x m (0 : Fin 2), jptG t x d g.x m (1 : Fin 2)]) (cε 2) (g.e m)
      (homAt x (jQ m b)).left)
    (fun m => pullGen_isGen _ _ _ _ (g.frame.gen m) _)
    (fun m U _ h => Finset.prod_congr rfl fun I _ => by rw [GermB.pe_pt, hb, hb]; rfl)
    (fun m y J hJ => (congrArg (fun r => val (g₂.e (m + 1)) r y J) (Category.id_comp _).symm).trans
      ((val_pull hJ _ _ _).symm.trans (val_corr hJ (g₂.trunc m) _)))
    (fun m y J hJ => by
      have hs : (GermB.ρn x d 2 m).left ≫ (homAt x (jQ (m + 1) b)).left =
          (𝟙 _ ≫ (homAt x (jQ m b)).left) ≫ (GermB.ρn x d 2 m).left := by
        rw [Category.id_comp, ← Over.comp_left, ← Over.comp_left, homAt_comp, homAt_comp, trunc_jQ]
      exact (val_pull hJ (g.e (m + 1)) _ _).trans ((congrArg (fun r => val (g.e (m + 1)) r y J) hs).trans
        ((val_pull hJ (g.e (m + 1)) _ _).symm.trans ((val_corr hJ (g.trunc m) _).trans (val_pull hJ (g.e m) _ _).symm))))
  refine ⟨lam, fun m => ?_⟩
  obtain ⟨U, hU, h⟩ := hlam m
  exact ⟨U, hU, fun Z r z J hJ => (val_corr hJ h _).trans ((GermB.val_scale t _ _ _ _ _ _ _ hJ).trans
    (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _)))⟩
end PositivityTheory.Xgn.GermSystem
