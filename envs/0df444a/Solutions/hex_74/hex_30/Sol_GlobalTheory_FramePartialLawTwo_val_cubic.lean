-- Prove2me | solution 1 for GlobalTheory.FramePartialLawTwo.val_cubic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:06:51.661805+00:00
-- url     : https://prove2.me/submissions/53367846-c3f3-436a-8fd7-f487a27dfc10

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Theorems.hex_6a.hex_56.Thm_GlobalTheory_FramePartialLawTwo_val_of_pmaps
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cubeMap_comp_proj_three
import Theorems.hex_11.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_hom_ext_triple
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {t' : SAB H (Sp S)} {mp : SABMap t' t x0}
  {w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)}
namespace GlobalTheory.FramePartialLawTwo
theorem _root_.solution (hθ : LB.Gen.Maps (LB.linCombIso w (thφ t'.G (x3 t'.G)) thε) t'.cub.t
      (mp.cm.thetaPull t.PP.L t.cub.t)) {Y : Scheme.{0}} {s : Y ⟶ X0} {s' : Y ⟶ Sp S}
    (a b c : Over.mk s ⟶ t.G) (a' b' c' : Over.mk s' ⟶ t'.G) (ha : a'.left ≫ mp.φ = a.left)
    (hb : b'.left ≫ mp.φ = b.left) (hc : c'.left ≫ mp.φ = c.left) {y : Y} {J J'}
    (hJ : Good t.PP.L y J) (hJ' : Good t'.PP.L y J') :
    val (LB.pullGen t.PP.L (thφ t.G (x3 t.G)) thε t.cub.t (lift a (lift b c)).left) (𝟙 Y) y J =
      (om w y J J' (a' * b' * c').left * (om w y J J' (a' * b').left)⁻¹ * (om w y J J' (a' * c').left)⁻¹ *
        (om w y J J' (b' * c').left)⁻¹ * om w y J J' a'.left * om w y J J' b'.left * om w y J J' c'.left *
        (om w y J J' (1 : Over.mk s' ⟶ t'.G).left)⁻¹) *
      val (LB.pullGen t'.PP.L (thφ t'.G (x3 t'.G)) thε t'.cub.t (lift a' (lift b' c')).left) (𝟙 Y) y J' := by
  have pm := (maps_iff w (thφ t'.G (x3 t'.G)) (thφ t.G (x3 t.G)) thε t'.cub.t t.cub.t mp.cm.F3 _
    (mp.cm.theta_le t.PP.L) (fun _ => rfl)).1 hθ
  have q : (lift a' (lift b' c')).left ≫ mp.cm.F3 = (lift a (lift b c)).left := hom_ext_triple _ fun i => by
    rw [Category.assoc, cubeMap_comp_proj_three, ← Category.assoc, ← Over.comp_left, ← Over.comp_left]
    fin_cases i
    · simpa [x3] using ha
    · simpa [x3] using hb
    · simpa [x3] using hc
  have e := val_of_pmaps pm (fun I => mp.cm.psum_comm I.down) (lift a' (lift b' c')).left hJ hJ'
  rw [q] at e
  refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) rfl (val_pull hJ' _ _ _).symm))
  refine Eq.trans (congrArg (fun r => val (L := t.PP.L) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t r y J)
    (Category.id_comp _)) (e.trans (congrArg₂ (· * ·) (prod_cub a' b' c' (om w y J J')) ?_))
  exact congrArg (fun r => val (L := t'.PP.L) (φ := thφ t'.G (x3 t'.G)) (ε := thε) t'.cub.t r y J')
    (Category.id_comp _).symm
end GlobalTheory.FramePartialLawTwo
