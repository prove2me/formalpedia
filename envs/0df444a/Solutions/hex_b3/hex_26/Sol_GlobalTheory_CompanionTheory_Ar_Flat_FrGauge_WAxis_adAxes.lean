-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis.adAxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:21:59.876184+00:00
-- url     : https://prove2.me/submissions/fafe9412-378d-4d79-abad-407c6b4bd44f

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_d8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorr
import Theorems.hex_27.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_ax_fst_true
import Theorems.hex_5c.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_ax_snd_true
import Theorems.hex_bf.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_ax_fst_false
import Theorems.hex_d6.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_ax_snd_false
import Theorems.hex_62.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_val_axis
import Theorems.hex_fc.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_lift_true
import Theorems.hex_28.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_WAxis_lift_false
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdSy Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)],
    (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X : Scheme.{0}) (t : SAB H X) (S : Type) [CommRing S] (x : Sp S ⟶ X) (d : ℕ)
    (g : GermAt t x d) (a : 𝓞 E) (wL : FrGauge.AdTy t a), wL.IsGen →
    FrGauge.AdRel t x d g.x g.B.A.act g.B.ad g.e a wL → ∀ m,
    LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ wL (lift (1 : jOG x d m 1 ⟶ t.G) (g.x m)).left)
      (LB.oneGen t.PP.L) ∧
    LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ wL (lift (g.x m) (1 : jOG x d m 1 ⟶ t.G)).left)
      (LB.oneGen t.PP.L) := by
  intro E _ _ _ H _ _ X t S _ x d g a wL _ hrel m
  have hL := t.PP.isLB
  have hc : ∀ c j, MvPowerSeries.constantCoeff (g.B.A.act c j) = 0 := g.B.A.const
  refine ⟨corr_of_val hL fun y J hJ => ?_, corr_of_val hL fun y J hJ => ?_⟩
  · rw [val_pull hJ, val_one, Category.id_comp, ← lift_true t x d g.x g.chart.zero m]
    refine val_axis t x d g.x g.B.A.act g.B.ad g.e g.axes a wL hrel m true (g.B.adjoint_zero_fst a) (𝟙 _)
      (homAt x (actJ (g.B.A.act (H.bar a)) m)).left ?_ ?_ y J hJ
    · rw [← Over.comp_left, homAt_comp, ax_fst_true _ (hc a) m, Category.id_comp]
    · rw [← Over.comp_left, homAt_comp, ax_snd_true _ (hc _) m, ← homAt_comp, Over.comp_left]
  · rw [val_pull hJ, val_one, Category.id_comp, ← lift_false t x d g.x g.chart.zero m]
    refine val_axis t x d g.x g.B.A.act g.B.ad g.e g.axes a wL hrel m false (g.B.adjoint_zero_snd a)
      (homAt x (actJ (g.B.A.act a) m)).left (𝟙 _) ?_ ?_ y J hJ
    · rw [← Over.comp_left, homAt_comp, ax_fst_false _ (hc _) m, ← homAt_comp, Over.comp_left]
    · rw [← Over.comp_left, homAt_comp, ax_snd_false _ (hc _) m, Category.id_comp]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
