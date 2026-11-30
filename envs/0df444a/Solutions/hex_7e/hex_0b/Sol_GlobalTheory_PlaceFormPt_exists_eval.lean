-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.exists_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:01.862199+00:00
-- url     : https://prove2.me/submissions/430b3f02-d70d-4c95-bb1f-187bd30544a8

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_8d.hex_81.Thm_GlobalTheory_PlaceInt_constantCoeff_evC_mem
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_PlaceInt_evC_eq_algHom
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PlaceInt_exists_algHom_evC
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {V : Type} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
    {d n : ℕ} (a : Fin n → Pt V 0 d) (ha : ∀ i j, MvPowerSeries.constantCoeff (a i j) ∈ maximalIdeal V) :
    ∃ χ : PS V n d →ₐ[V] V, (∀ p, χ (MvPowerSeries.X p) = MvPowerSeries.constantCoeff (a p.1 p.2)) ∧
      (∀ f, χ f = MvPowerSeries.constantCoeff (evV a f)) ∧
      ∀ f, MvPowerSeries.constantCoeff f = 0 → χ f ∈ maximalIdeal V := by
  have ha' : ∀ p : Fin n × Fin d, MvPowerSeries.constantCoeff (a p.1 p.2) ∈ maximalIdeal V := fun p => ha _ _
  obtain ⟨ψ, hψ⟩ := exists_algHom_evC (fun p : Fin n × Fin d => a p.1 p.2) ha'
  let cc : PS V 0 d →ₐ[V] V := { MvPowerSeries.constantCoeff (σ := Fin 0 × Fin d) (R := V) with
    commutes' := fun r => MvPowerSeries.constantCoeff_C r }
  have e : ∀ f, (cc.comp ψ) f = MvPowerSeries.constantCoeff (evV a f) := fun f =>
    congrArg MvPowerSeries.constantCoeff (evC_eq_algHom _ ha' ψ hψ f).symm
  refine ⟨cc.comp ψ, fun p => congrArg MvPowerSeries.constantCoeff (hψ p), e, fun f hf => ?_⟩
  rw [e]
  exact constantCoeff_evC_mem _ ha' f (hf ▸ zero_mem _)
end GlobalTheory.PlaceFormPt
