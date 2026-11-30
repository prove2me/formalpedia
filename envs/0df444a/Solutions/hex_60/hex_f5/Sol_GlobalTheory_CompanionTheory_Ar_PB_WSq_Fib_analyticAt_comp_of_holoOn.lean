-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_comp_of_holoOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:58.143811+00:00
-- url     : https://prove2.me/submissions/fe10d4f2-e049-4fe3-800a-7c259f312bec

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_16.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticLiftToLogResolution
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOne
import Definitions.hex_80.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonic
import Definitions.hex_ca.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicLiftRealisation
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution {D e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) {V : Set (Fin e → ℂ)}
    {Y : Set X} {g : X → ℂ} (hg : A.HoloOn Y g) {h : (Fin e → ℂ) → X} {z : Fin e → ℂ}
    (hV : V ∈ 𝓝 z) (hc : ContinuousOn h V)
    (ha : ∀ k, AnalyticOnNhd ℂ (A.chart k ∘ h) (V ∩ h ⁻¹' (A.chart k).source)) (hz : h z ∈ Y) :
    AnalyticAt ℂ (g ∘ h) z := by
  obtain ⟨k, hk⟩ := A.cover (h z)
  have hcz : ContinuousAt h z := hc.continuousAt hV
  have h1 : AnalyticAt ℂ (A.chart k ∘ h) z := ha k z ⟨mem_of_mem_nhds hV, hk⟩
  have h2 : AnalyticAt ℂ (g ∘ (A.chart k).symm) ((A.chart k ∘ h) z) := by
    refine hg k _ ⟨(A.chart k).map_source hk, ?_⟩
    simpa [Set.mem_preimage, (A.chart k).left_inv hk] using hz
  have h3 : AnalyticAt ℂ ((g ∘ (A.chart k).symm) ∘ (A.chart k ∘ h)) z := h2.comp h1
  refine h3.congr ?_
  filter_upwards [hcz.preimage_mem_nhds ((A.chart k).open_source.mem_nhds hk)] with u hu
  simp [(A.chart k).left_inv hu]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
