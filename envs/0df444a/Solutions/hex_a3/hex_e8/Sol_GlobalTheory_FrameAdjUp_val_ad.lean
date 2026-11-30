-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.val_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:47.261132+00:00
-- url     : https://prove2.me/submissions/a3723efe-13c3-4e0a-baca-fdc4b64da9d4

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
import Theorems.hex_a3.hex_21.Thm_P2M_GlobalTheory_FrameAdjUp_ad__comm_ce647570f62d
import Theorems.hex_43.hex_db.Thm_GlobalTheory_FrameAdjUp_lift_sqMap
import Theorems.hex_a5.hex_95.Thm_GlobalTheory_FrameAdjUp_prod_adjointnessBundle_zeroSection_eq_one
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_FrameSym_good_exists
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {B B' : Scheme.{0}} {t : SAB H B} {t' : SAB H B'} {f : B' ⟶ B} (mp : SABMap t' t f)
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)) (hw : w.IsGen)
    (a : 𝓞 E) (v' : LB.Gen (LB.LinComb t'.PP.L (adφ t' a) adε)) (hv' : v'.IsGen)
    (h' : ∀ y J', Good t'.PP.L y J' → val v' (GermB.zz t').left y J' = 1)
    (v : LB.Gen (LB.LinComb t.PP.L (adφ t a) adε)) (hv : v.IsGen)
    (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over B)).left) (z : Z) J, Good t.PP.L z J →
      val v (r ≫ (GermB.zz t).left) z J = 1)
    {Z : Scheme.{0}} (r : Z ⟶ (t'.G ⊗ t'.G).left) (z : Z) J J' (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J') :
    val v (r ≫ (sqMap mp).left) z J =
      (∏ k, gw w (r ≫ adφ t' a k) z (J ((r ≫ adφ t' a k) ≫ mp.φ)) (J' (r ≫ adφ t' a k)) ^ adε k) * val v' r z J' := by
  obtain ⟨c, hc, R⟩ := exists_up ((isGen_iff w).1 hw) t.PP.isLB t'.PP.isLB v' hv'
  have R' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (t'.G ⊗ t'.G).left) (z : Z) J J', Good t.PP.L z J → Good t'.PP.L z J' →
      val c r z J = (∏ k, gw w (r ≫ adφ t' a k) z (J ((r ≫ adφ t' a k) ≫ mp.φ)) (J' (r ≫ adφ t' a k)) ^ adε k) *
        val v' r z J' := fun Z r z J J' hJ hJ' => by
    refine (R Z r z _ _ (hJ.mem _ r) (hJ'.mem _ r)).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun I _ => ?_) rfl)
    rw [Category.assoc]
  have sj : Function.Surjective ((snd t'.G t'.G).left ≫ t'.G.hom).appTop.hom :=
    surj_comp (surj_snd hG hA _) (hG _ _ hA).2
  have he : (GermB.zz t').left ≫ (snd t'.G t'.G).left ≫ t'.G.hom = 𝟙 _ := by
    rw [Over.w]; exact Over.w (GermB.zz t')
  have key := gen_unique' t.PP.isLB (φ := fun k => (sqMap mp).left ≫ adφ t a k) (ε := adε)
    (fun V _ k => Finset.prod_congr rfl fun I _ => congrArg (fun q => k q ^ adε I) (adφ_comm mp a I))
    _ (GermB.zz t').left he sj (ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen _ _ _ _ hv (sqMap mp).left) hc (fun y I hI => by
      obtain ⟨I', hI'⟩ := FrameSym.good_exists t'.PP.isLB y
      refine Eq.trans ?_ ((R' _ _ y I I' hI hI').trans (congrArg₂ (· * ·)
        (prod_adjointnessBundle_zeroSection_eq_one a (fun q => gw w q y (I (q ≫ mp.φ)) (I' q))) (h' y I' hI'))).symm
      rw [_root_.mul_one]
      refine (val_pull hI _ _ _).trans ?_
      rw [lift_sqMap mp mp.cm.e _ _ _ _ mp.cm.e_comm mp.cm.e_comm]
      exact h _ _ y I hI) _ r z J hJ
  exact (val_pull hJ _ _ _).symm.trans (key.trans (R' _ _ z J J' hJ hJ'))
end GlobalTheory.FrameAdjUp
