-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:15.796534+00:00
-- url     : https://prove2.me/submissions/6a1483d8-e173-4ad1-9139-b83653c0153d

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_38.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumSqCompBlockMap
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_43.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricExplicitMatrixFormStatement
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundaryStatement
import Definitions.hex_b0.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricGrassmannChartLocalStatement
import Definitions.hex_03.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricRowEchelonLocalStatement
import Definitions.hex_97.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirstStatement
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThird
import Theorems.hex_48.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_main
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_IwBlock_main
import Theorems.hex_69.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_BaseLine_main
import Theorems.hex_6a.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ExactStep_main
import Theorems.hex_1f.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_FlagPoint_main
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main
import Theorems.hex_a1.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_Wgt_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {M : FlagModel y Ψ N j} {n : ℕ}
  {BM : BaseMetric M n} {p : Ψ × Fin N} {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
  {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} {e : ℕ} {R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e}
  {pr : R.X → BM.Rb.X}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
theorem _root_.solution (hyp : IsStepHyp M BM p κ v R pr) (x t : R.X) (ht : t ∈ R.U x) :
    ∃ z ∈ mcPts (mCoordIdeal y), z ∘ v = R.lift x t ∧
      SameOrbit (basePart M.blk z) (BM.Rb.lift (pr t) (pr t)) := by
  obtain ⟨hb, -, -, hl⟩ := hyp
  obtain ⟨z₀, hz₀, hv, c₀, hc₀, hcb⟩ := hl t
  obtain ⟨c, hc, hcl⟩ := R.compat x t t ⟨ht, R.mem_U t⟩
  let c' : K → ℂ := Function.extend κ c fun _ => 1
  have hcκ : ∀ a, c' (κ a) = c a := fun a => hb.1.extend_apply _ _ _
  have hc' : ∀ k, c' k ≠ 0 := fun k => by
    by_cases h : ∃ a, κ a = k
    · obtain ⟨a, rfl⟩ := h
      rw [hcκ]; exact hc a
    · have : c' k = 1 := Function.extend_apply' _ _ _ h
      rw [this]; exact one_ne_zero
  have T := (TorusAct.main K ι Φ y z₀ c' hc').2 hz₀
  refine ⟨fun q => c' q.1 * z₀ q, T.1, ?_, ?_⟩
  · funext q
    show c' (v q).1 * z₀ (v q) = R.lift x t q
    rw [hb.2.2.1 q, hcκ, hcl]
    show c q.1 * z₀ (v q) = c q.1 * R.lift t t q
    rw [← hv]; rfl
  · refine ⟨fun k => c' k.1 * c₀ k, fun k => mul_ne_zero (hc' _) (hc₀ _), ?_⟩
    funext q
    have h1 := congrFun hcb q
    show c' q.1.1 * basePart M.blk z₀ q = c' q.1.1 * c₀ q.1 * _
    rw [h1, mul_assoc]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
