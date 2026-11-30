-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.frame_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:34.95403+00:00
-- url     : https://prove2.me/submissions/8b3e3f22-3d1c-471c-aa66-511ae07527a3

import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_31.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_SpanXLeKerAevalZero
import Definitions.hex_94.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdFrame
import Theorems.hex_55.hex_ea.Thm_PositivityTheory_HtPt_Cd_fr_truncA
import Theorems.hex_14.hex_e7.Thm_PositivityTheory_HtPt_Cd_fr_axesA
import Theorems.hex_23.hex_ad.Thm_PositivityTheory_HtPt_Cd_ex_ph1A
import Theorems.hex_f6.hex_e6.Thm_PositivityTheory_HtPt_Cd_ex_ph2A
import Theorems.hex_9a.hex_de.Thm_PositivityTheory_HtPt_Cd_ex_syA
import Theorems.hex_40.hex_c8.Thm_PositivityTheory_HtPt_Cd_ex_adA
import Theorems.hex_eb.hex_55.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cgen_isGen
import Theorems.hex_16.hex_cb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_wL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0) (S : Type) [CommRing S] (x0 : Sp S ⟶ X0) (d : ℕ) (G : Germ.FGLaw S d) (A : Germ.OAct (𝓞 E) G) (tg : Fin d → (Sp (DualNumber S) ⟶ t.G.left)) (uvec : Fin d → Fin d → S) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (c : t.PP.L.ι), IsChartG t x0 d G.F A.act tg uvec x → Set.range (x0 ≫ eSec t.G) ⊆ (t.PP.L.U c : Set t.G.left) → ∃ (e : ∀ m, FrTyG t x0 d x m) (ph1 ph2 : Germ.PS S 3 d) (sy : Germ.PS S 2 d) (ad : 𝓞 E → Germ.PS S 2 d), IsFrameG t x0 d x G.F A.act ph1 ph2 sy ad e ∧ FrTrunc t x0 d x e ∧ FrAxes t x0 d x e ∧ ∀ a, MvPowerSeries.constantCoeff (ad a) = 1 := by
  intro E _ _ _ H X0 t S _ x0 d G A tg uvec x i0 hch hc
  have hi0 : (GermB.e0 t x0) ⁻¹ᵁ t.PP.L.U i0 = ⊤ := by
    have e : GermB.e0 t x0 = x0 ≫ eSec t.G := by
      show (spMap (algebraMap S S) ≫ x0) ≫ eSec t.G = _
      simp [spMap]
    rw [e]
    exact top_unique fun y _ => hc ⟨y, rfl⟩
  choose wL hwLg hwL0 using fun a => GermB.exists_wL t a
  obtain ⟨ph1, hph1⟩ := ex_ph1A hch i0 hi0
  obtain ⟨ph2, hph2⟩ := ex_ph2A hch i0 hi0
  obtain ⟨sy, hsy⟩ := ex_syA hch i0 hi0
  choose ad hadc had using fun a => ex_adA hch i0 hi0 a (wL a) (hwLg a) (hwL0 a)
  exact ⟨frA hch i0 hi0, ph1, ph2, sy, ad,
    ⟨fun m => GermB.cgen_isGen t.PP.L t.PP.isLB _ _ _ _, hph1, hph2, hsy, fun a => ⟨wL a, hwLg a, had a⟩⟩,
    fr_truncA hch i0 hi0, fr_axesA hch i0 hi0, hadc⟩
end PositivityTheory.HtPt.Cd
