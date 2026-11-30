-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.coord_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:57:58.233134+00:00
-- url     : https://prove2.me/submissions/67936067-a8c4-4595-bf2a-fb9817f0e529

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_83.hex_1a.Thm_PositivityTheory_Xgn_GermSystem_act_generator_zero
import Theorems.hex_0d.hex_26.Thm_PositivityTheory_Xgn_GermSystem_PP_inj
import Theorems.hex_ac.hex_1f.Thm_PositivityTheory_Xgn_GermSystem_PP_coord
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_59.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_ac_val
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
theorem _root_.solution {ψ : Q S d 1} (hψ : ∀ m, g.x m = PP m g₂.x ψ) : comp1 φ.1 ψ.1 = pt S (n := 1) d 0 := by
  have : ac φ (ac ψ (gen 0)) = (gen 0 : Q S d 1) := PP_inj g fun m => by rw [← PP_coord hφ, ← PP_coord hψ]
  rw [act_generator_zero] at this
  exact (ac_val φ ψ).symm.trans (congrArg Subtype.val this)
end PositivityTheory.Xgn.GermSystem
