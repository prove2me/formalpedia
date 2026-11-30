-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.lift_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:30:04.192599+00:00
-- url     : https://prove2.me/submissions/1d6604f8-1c2d-47d9-9101-328389a8bfa3

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_da.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicComposition
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {n e : ℕ}
    (R : AnLogRes P J n) {V : Set (Fin e → ℂ)} {bp : (Fin e → ℂ) → R.X} (hV : IsOpen V) (hc : ContinuousOn bp V)
    (ha : ∀ k, AnalyticOnNhd ℂ (R.A.chart k ∘ bp) (V ∩ bp ⁻¹' (R.A.chart k).source)) {u₀ : Fin e → ℂ} (hu : u₀ ∈ V)
    (p : Σ k, ι k) : AnalyticAt ℂ (fun u => R.lift (bp u₀) (bp u) p) u₀ := by
  obtain ⟨k, hk⟩ := R.A.cover (bp u₀)
  have h1 : AnalyticAt ℂ (R.A.chart k ∘ bp) u₀ := ha k u₀ ⟨hu, hk⟩
  have h2 : AnalyticAt ℂ ((fun y => R.lift (bp u₀) y p) ∘ (R.A.chart k).symm) ((R.A.chart k ∘ bp) u₀) :=
    R.holo (bp u₀) p k _ ⟨(R.A.chart k).map_source hk, by
      show (R.A.chart k).symm (R.A.chart k (bp u₀)) ∈ R.U (bp u₀)
      rw [(R.A.chart k).left_inv hk]
      exact R.mem_U _⟩
  refine (h2.comp h1).congr ?_
  have hW : V ∩ bp ⁻¹' (R.A.chart k).source ∈ 𝓝 u₀ :=
    (hc.isOpen_inter_preimage hV (R.A.chart k).open_source).mem_nhds ⟨hu, hk⟩
  filter_upwards [hW] with u hu'
  simp only [Function.comp, (R.A.chart k).left_inv hu'.2]
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
