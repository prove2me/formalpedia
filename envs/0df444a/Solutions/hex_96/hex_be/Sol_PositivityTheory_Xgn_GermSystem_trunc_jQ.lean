-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.trunc_jQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:31:06.656534+00:00
-- url     : https://prove2.me/submissions/4866382d-1011-4ff7-9a2f-2a6f055f8046

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_88.hex_68.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_jQ_X
import Theorems.hex_11.hex_f8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_psJet_trunc
import Theorems.hex_eb.hex_1f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetTrunc_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution {k : ℕ} (m : ℕ) (b : Fin k → Q S d n) :
    (jetTrunc : Jet S (Fin n × Fin d) (m + 1) →ₐ[S] _).comp (jQ (m + 1) b) = (jQ m b).comp jetTrunc :=
  jet_hom_ext fun s => by
    rw [AlgHom.comp_apply, jQ_X, FrRatio.psJet_trunc, AlgHom.comp_apply, jetTrunc_mk, jQ_X]
end PositivityTheory.Xgn.GermSystem
