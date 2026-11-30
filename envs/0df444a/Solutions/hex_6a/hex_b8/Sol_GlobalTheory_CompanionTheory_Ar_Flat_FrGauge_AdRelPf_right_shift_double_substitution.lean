-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.right_shift_double_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:18.120458+00:00
-- url     : https://prove2.me/submissions/4fafaf2a-ffdb-4b82-b187-9411d1a5c24e

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_e5.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_sgR_copy0
import Theorems.hex_dd.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_sgR_copy1
import Theorems.hex_4c.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_double_substitution_jet_inclusion
import Theorems.hex_54.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jet_two_points_alg_hom_ext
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {R : Type} [CommRing R] {d d' : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
theorem _root_.solution {fA : Fin d → PS R 1 d} {fB : Fin d' → PS R 1 d'} {Qs : Fin d' → PS R 1 d} {m : ℕ}
    (hC : (sg1 fA m).comp (sub1 Qs m) = (sub1 Qs m).comp (sg1 fB m)) :
    (sgR fA m).comp (sub2 Qs m) = (sub2 Qs m).comp (sgR fB m) := by
  apply jet_two_points_alg_hom_ext
  · rw [AlgHom.comp_assoc, double_substitution_jet_inclusion, ← AlgHom.comp_assoc, sgR_copy0, AlgHom.comp_assoc, sgR_copy0, double_substitution_jet_inclusion]
  · rw [AlgHom.comp_assoc, double_substitution_jet_inclusion, ← AlgHom.comp_assoc, sgR_copy1, AlgHom.comp_assoc, hC, AlgHom.comp_assoc,
      sgR_copy1, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, double_substitution_jet_inclusion]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
