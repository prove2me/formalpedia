-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.bvec_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:54.462031+00:00
-- url     : https://prove2.me/submissions/02547665-0db8-4335-be11-bcf3bf9a92f1

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_da.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicComposition
import Theorems.hex_73.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_lift_analyticAt
import Theorems.hex_2c.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_chart_ne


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution {M : FlagModel y Ψ N j} {n : ℕ} (BM : BaseMetric M n) (l : Fin BM.q) {e : ℕ}
    {V : Set (Fin e → ℂ)} {bp : (Fin e → ℂ) → BM.Rb.X} (hV : IsOpen V) (hc : ContinuousOn bp V)
    (ha : ∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (V ∩ bp ⁻¹' (BM.Rb.A.chart k).source))
    (hO : ∀ u ∈ V, bp u ∈ BM.O l) {u₀ : Fin e → ℂ} (hu : u₀ ∈ V) (q : Σ k, baseIdx ι M.blk k) :
    AnalyticAt ℂ (fun u => FC.bvec BM l (bp u) q) u₀ := by
  have hne : BM.Rb.lift (bp u₀) (bp u₀) ⟨q.1, (BM.F l).c q.1⟩ ≠ 0 :=
    FibreCount.chart_ne ((BM.good l _ (hO u₀ hu)).1 q.1)
  have hq := (lift_analyticAt BM.Rb hV hc ha hu q).div
    (lift_analyticAt BM.Rb hV hc ha hu ⟨q.1, (BM.F l).c q.1⟩) hne
  refine hq.congr ?_
  have hW : V ∩ bp ⁻¹' (BM.Rb.U (bp u₀)) ∈ 𝓝 u₀ :=
    (hc.isOpen_inter_preimage hV (BM.Rb.isOpen_U _)).mem_nhds ⟨hu, BM.Rb.mem_U _⟩
  filter_upwards [hW] with u hu'
  obtain ⟨c, hc0, ec⟩ := BM.Rb.compat (bp u₀) (bp u) (bp u) ⟨hu'.2, BM.Rb.mem_U _⟩
  show BM.Rb.lift (bp u₀) (bp u) q / BM.Rb.lift (bp u₀) (bp u) ⟨q.1, (BM.F l).c q.1⟩ =
    BM.Rb.lift (bp u) (bp u) q / BM.Rb.lift (bp u) (bp u) ⟨q.1, (BM.F l).c q.1⟩
  rw [ec]
  exact mul_div_mul_left _ _ (hc0 q.1)
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
