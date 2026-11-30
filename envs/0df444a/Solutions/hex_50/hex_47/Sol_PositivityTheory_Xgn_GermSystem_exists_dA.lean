-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.exists_dA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:31:03.459983+00:00
-- url     : https://prove2.me/submissions/a1647f85-e13b-4d94-b3bc-3429f4eb4081

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_54.hex_7d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_PP_zero
import Theorems.hex_36.hex_cd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_one
import Theorems.hex_3d.hex_4f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac0
import Theorems.hex_8d.hex_15.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_dict_ad
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_05.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_eq_ev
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
omit hφ
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (g : GermAt t x d) (a : 𝓞 E) :
    ∃ wL : LB.Gen (LB.LinComb t.PP.L
      (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
        (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]))
      (Sum.elim (cε 2) fun I => -cε 2 I)), wL.IsGen ∧
      (∀ {n m} {y : (jOG x d m n).left} {J}, Good t.PP.L y J → ∀ u v : Q S d n, VV m y (E2 (g.B.ad a) u v) =
        (val₂ wL y J (PP m g.x u) (PP m g.x v) * ee g.x g.e y J (ac (AQ g.B.A a) u) v *
          (ee g.x g.e y J u (ac (AQ g.B.A (star a)) v))⁻¹).val) ∧
      ∀ {n m} {y : (jOG x d m n).left} {J}, Good t.PP.L y J → val₂ wL y J (1 : jOG x d m n ⟶ t.G) 1 = 1 := by
  obtain ⟨wL, hw, hU⟩ := g.frame.ad a
  have dA : ∀ {n m} {y : (jOG x d m n).left} {J}, Good t.PP.L y J → ∀ u v : Q S d n, VV m y (E2 (g.B.ad a) u v) =
        (val₂ wL y J (PP m g.x u) (PP m g.x v) * ee g.x g.e y J (ac (AQ g.B.A a) u) v *
          (ee g.x g.e y J u (ac (AQ g.B.A (star a)) v))⁻¹).val := fun {n m y J} hJ u v => by
    obtain ⟨U, h₁, h₂⟩ := hU m
    rw [hs]; exact dict_ad hJ a wL U h₁ h₂ u v
  refine ⟨wL, hw, dA, fun {n m y J} hJ => ?_⟩
  have k := dA hJ 0 0
  have z : E2 (g.B.ad a) (0 : Q S d n) 0 = 1 := by
    have e : E2 (g.B.ad a) (0 : Q S d 1) (gen 0) = 1 := (formalSeriesValueAtTwoPoints_eq_ev _ _ _).trans (g.B.adjoint_zero_fst a)
    have := congrArg (sb ![(0 : Q S d n)]) e
    rwa [formalPointSubstitutionSeries_valueAtTwoPoints, map_one, map_zero, sq_gen] at this
  rw [z, VV_one, ac0, ac0, mul_inv_cancel_right, PP_zero g.chart] at k
  exact Units.ext k.symm
end PositivityTheory.Xgn.GermSystem
