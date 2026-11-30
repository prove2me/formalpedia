-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:45.227697+00:00
-- url     : https://prove2.me/submissions/50bd10da-5273-4cdd-91ff-8a061cf37a3a

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {M : Type} [CommGroup M] (wL wB eσ eτ bσ bτ Wσ Wτ ad adB uσ uτ : M)
    (h1 : wL * eσ = ad * eτ) (h2 : wB * bσ = adB * bτ) (h3 : eσ * Wσ = uσ⁻¹ * bσ) (h3' : eτ * Wτ = uτ⁻¹ * bτ)
    (h4 : wL * (Wτ * Wσ⁻¹) = wB) : adB * uτ = uσ * ad := by
  have hb1 : bσ = uσ * (eσ * Wσ) := by rw [h3, mul_inv_cancel_left]
  have hb2 : bτ = uτ * (eτ * Wτ) := by rw [h3', mul_inv_cancel_left]
  subst hb1 hb2 h4
  have hW : Wσ⁻¹ * Wσ = 1 := inv_mul_cancel _
  have key : (adB * uτ) * (eτ * Wτ) = (uσ * ad) * (eτ * Wτ) :=
    calc (adB * uτ) * (eτ * Wτ) = adB * (uτ * (eτ * Wτ)) := by ac_rfl
      _ = wL * (Wτ * Wσ⁻¹) * (uσ * (eσ * Wσ)) := h2.symm
      _ = (wL * eσ) * (uσ * Wτ) * (Wσ⁻¹ * Wσ) := by ac_rfl
      _ = (ad * eτ) * (uσ * Wτ) := by rw [h1, hW, _root_.mul_one]
      _ = (uσ * ad) * (eτ * Wτ) := by ac_rfl
  exact mul_right_cancel key
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
