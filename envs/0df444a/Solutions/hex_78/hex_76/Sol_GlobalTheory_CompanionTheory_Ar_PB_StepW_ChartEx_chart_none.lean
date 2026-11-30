-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.chart_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:53.07528+00:00
-- url     : https://prove2.me/submissions/84e861a7-810a-4e0d-a44a-7f0dcc37eba4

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
import Theorems.hex_2b.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_mono
import Theorems.hex_43.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_const
import Theorems.hex_ae.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_mul
import Theorems.hex_49.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_exists_pt
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_base_eq
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_eq
import Theorems.hex_ed.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_base_mem
import Theorems.hex_98.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_good_at
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_log_side
import Theorems.hex_42.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_val_nhd
import Theorems.hex_13.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_holo
import Theorems.hex_7d.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_ne
import Theorems.hex_73.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_base_mem
import Theorems.hex_be.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_valAt_ring
import Theorems.hex_ba.hex_f7.Thm_GlobalTheory_T_log_block_metric_off_boundary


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
theorem _root_.solution (hyp : IsStepHyp M BM p κ v R pr) (x y₀ : R.X) (hy₀ : y₀ ∈ R.U x) (hp : M.blk p = none)
    (l : Fin BM.q) (hl : pr y₀ ∈ BM.O l) : ∃ W H D, IsStepChart M BM p κ v R pr x y₀ W l H D := by
  have hG₀ := good_at hyp hy₀ hl
  obtain ⟨W, hW, hy, hsub, hval⟩ := val_nhd hyp x y₀ l ⟨hy₀, hl⟩ ((BM.F l).υ p)⁻¹ (hG₀.2.2 p hp).2.2
  refine ⟨W, fun _ => 1, fun t => baseMono M (BM.F l) p (zc v R x t) *
    valAt M.x ((BM.F l).υ p)⁻¹ (basePart M.blk (zc v R x t)), hW, hy, fun t ht => (hsub ht).1,
    fun t ht => (hsub ht).2, fun a b => holo_const _, fun t _ => ⟨isBlockDiag_one, by simp⟩,
    holo_mul (holo_mono (baseMono_holo hyp x l) hsub) hval, fun t ht => ?_, fun t ht hbd => ?_⟩
  · refine mul_ne_zero (baseMono_ne hyp (hsub ht)) fun h0 => ?_
    have hmem := base_mem hyp (hsub ht).1
    have hg := ((good_at hyp (hsub ht).1 (hsub ht).2).2.2 p hp)
    have hr := ValRing.regAt_valAt_ring _ _ M.Ω M.x _ hmem
    have h1 := (hr.2.2.2.2 _ _ hg.2.1 hg.2.2).2.2.1
    rw [mul_inv_cancel₀ hg.1, hr.2.2.2.1, h0, mul_zero] at h1
    exact one_ne_zero h1
  · obtain ⟨z, hz, hv, ho⟩ := exists_pt hyp x t (hsub ht).1
    rw [log_side hyp (hsub ht).1 hbd hz hv,
      GlobalTheory.T.log_block_metric_off_boundary K ι Φ y Ψ N j M n BM p l (pr t) z hp ⟨(hsub ht).2, hbd⟩ hz ho]
    show _ = blockPot j p.2 (BM.G l p.1 (pr t)) 1 + Real.log ‖baseMono M (BM.F l) p (zc v R x t) *
      valAt M.x ((BM.F l).υ p)⁻¹ (basePart M.blk (zc v R x t))‖
    rw [base_eq hyp hv, baseMono_eq (BM.F l) (base_eq hyp hv)]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
