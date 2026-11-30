-- Prove2me | solution 1 for GlobalTheory.ChainRule.cub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:33:07.757147+00:00
-- url     : https://prove2.me/submissions/ac23e6bd-9de7-41f0-be47-efd3c73d2fc2

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_ChainRule_sg_jpt
import Theorems.hex_27.hex_a9.Thm_GlobalTheory_ChainRule_gm_sg
import Theorems.hex_59.hex_ef.Thm_GlobalTheory_ChainRule_val_pe
import Theorems.hex_a7.hex_18.Thm_GlobalTheory_ChainRule_okX
import Theorems.hex_66.hex_c6.Thm_GlobalTheory_ChainRule_okF
import Theorems.hex_c3.hex_79.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_val_scale__ccfcdc1cfe51
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ChainRule
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S} (C : ChartAt Xo c y) (m : ℕ)
variable {m} {z : (jO y C.d m 1).left}
variable {J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι}
variable (hJ : Good Xo.univ.t.PP.L z J)
include hJ
namespace GlobalTheory.ChainRule
theorem _root_.solution (a b b' : 𝓞 E) :
    (cubV Xo.univ.t.cub (T := jO y C.d m 1) z J (px C m b) (px C m b') (px C m a) *
        (ea C z J a b * ea C z J a b')).val =
      jv C m z (ev ![C.B.A.act a, C.B.A.act b, C.B.A.act b'] C.B.ph2) * (ea C z J a (b + b')).val := by
  obtain ⟨u, hu, hc⟩ := C.frame.ph2 m
  have v := val_corr hJ hc (sg C m ![a, b, b']).left
  have p₀ : sg C m ![a, b, b'] ≫ jpt y C.d C.x m 0 = px C m a := sg_jpt C m _ _
  have p₁ : sg C m ![a, b, b'] ≫ jpt y C.d C.x m 1 = px C m b := sg_jpt C m _ _
  have p₂ : sg C m ![a, b, b'] ≫ jpt y C.d C.x m 2 = px C m b' := sg_jpt C m _ _
  have q₁ := val_pe C hJ ![a, b, b'] a (b + b') _ _ (okX C _ 0 a rfl) (okF C _ 1 2 b b' rfl rfl)
  have q₂ := val_pe C hJ ![a, b, b'] a b _ _ (okX C _ 0 a rfl) (okX C _ 1 b rfl)
  have q₃ := val_pe C hJ ![a, b, b'] a b' _ _ (okX C _ 0 a rfl) (okX C _ 2 b' rfl)
  rw [val_cub _ _ hJ, p₀, p₁, p₂, ExpGD.val_scale' _ _ _ _ _ _ _ hJ, val_mul hJ, val_mul hJ, val_inv, val_inv,
    q₁, q₂, q₃, ← mul_inv, ← _root_.mul_assoc, eq_mul_inv_iff_mul_eq] at v
  have e : (fun i => C.B.A.act (![a, b, b'] i)) = ![C.B.A.act a, C.B.A.act b, C.B.A.act b'] := by
    funext i; fin_cases i <;> rfl
  rw [← e, ← gm_sg C _ _ u hu]
  exact congrArg Units.val v
end GlobalTheory.ChainRule
