-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.an_chart_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:09:45.164526+00:00
-- url     : https://prove2.me/submissions/eb77df56-ad42-4e41-b712-f1aadc7117f4

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
variable {N : ℕ} {e : ℕ} {V : Set (Fin e → ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
theorem _root_.solution {D D' : ℕ} {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (B : FinHolAtlas D Y)
    (A : FinHolAtlas D' X) {f : Y → X} (hf : HoloMap B A f) (hV : IsOpen V) {g : (Fin e → ℂ) → Y}
    (hg : ContinuousOn g V) (hga : ∀ k, AnalyticOnNhd ℂ (B.chart k ∘ g) (V ∩ g ⁻¹' (B.chart k).source)) (k : Fin A.n) :
    AnalyticOnNhd ℂ (A.chart k ∘ fun u => f (g u)) (V ∩ (fun u => f (g u)) ⁻¹' (A.chart k).source) := by
  rintro u ⟨huV, hus⟩
  obtain ⟨i, hi⟩ := B.cover (g u)
  have h1 : AnalyticAt ℂ (B.chart i ∘ g) u := hga i u ⟨huV, hi⟩
  have h2 : AnalyticAt ℂ (A.chart k ∘ f ∘ (B.chart i).symm) ((B.chart i ∘ g) u) :=
    hf.2 i k _ ⟨(B.chart i).map_source hi, by
      show f ((B.chart i).symm (B.chart i (g u))) ∈ (A.chart k).source
      rw [(B.chart i).left_inv hi]
      exact hus⟩
  refine (h2.comp h1).congr ?_
  have h3 : ∀ᶠ z in 𝓝 u, g z ∈ (B.chart i).source :=
    (hg.continuousAt (hV.mem_nhds huV)).eventually ((B.chart i).open_source.mem_nhds hi)
  filter_upwards [h3] with z hz
  show A.chart k (f ((B.chart i).symm (B.chart i (g z)))) = A.chart k (f (g z))
  rw [(B.chart i).left_inv hz]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
