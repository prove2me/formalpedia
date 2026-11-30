-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx.chart_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:30:55.447436+00:00
-- url     : https://prove2.me/submissions/31795d7c-b820-4e25-80f2-f6ad3ada9750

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
import Theorems.hex_92.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_add
import Theorems.hex_ae.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_mul
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_div
import Theorems.hex_b7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_sum
import Theorems.hex_e3.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_holo_continuousOn
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_zc_holo
import Theorems.hex_49.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_exists_pt
import Theorems.hex_ab.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_base_eq
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_eq
import Theorems.hex_ad.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_plk_eq
import Theorems.hex_98.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_good_at
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_log_side
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_dom_open
import Theorems.hex_42.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_val_nhd
import Theorems.hex_13.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_holo
import Theorems.hex_7d.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ChartEx_baseMono_ne
import Theorems.hex_8c.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_exists_isGrChart
import Theorems.hex_2b.hex_da.Thm_GlobalTheory_T_block_metric_explicit_matrix_form
import Theorems.hex_64.hex_be.Thm_GlobalTheory_T_block_metric_grassmann_chart_local
import Theorems.hex_08.hex_e9.Thm_GlobalTheory_T_block_metric_row_echelon_local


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
theorem _root_.solution (hyp : IsStepHyp M BM p κ v R pr) (x y₀ : R.X) (hy₀ : y₀ ∈ R.U x) {k₀ : K}
    (hp : M.blk p = some k₀) (l : Fin BM.q) (hl : pr y₀ ∈ BM.O l) :
    ∃ W H D, IsStepChart M BM p κ v R pr x y₀ W l H D := by
  have hG₀ := good_at hyp hy₀ hl
  have h1 : ∀ q : Finset (Fin N) × ι k₀, ∃ W' : Set R.X, IsOpen W' ∧ y₀ ∈ W' ∧ W' ⊆ R.U x ∩ pr ⁻¹' BM.O l ∧
      R.A.HoloOn W' fun t => valAt M.x ((BM.F l).u' q.1 ⟨k₀, q.2⟩) (basePart M.blk (zc v R x t)) :=
    fun q => val_nhd hyp x y₀ l ⟨hy₀, hl⟩ _ (hG₀.2.1 _ _).2
  choose Wq hWq hyq hsq hvq using h1
  let W₁ : Set R.X := (R.U x ∩ pr ⁻¹' BM.O l) ∩ ⋂ q, Wq q
  have hW₁ : IsOpen W₁ := (dom_open hyp x l).inter (isOpen_iInter_of_finite hWq)
  have hs₁ : W₁ ⊆ R.U x ∩ pr ⁻¹' BM.O l := Set.inter_subset_left
  let w : R.X → Finset (Fin N) → ℂ := fun t => plk M (BM.F l) k₀ (zc v R x t)
  have hw : ∀ I, R.A.HoloOn W₁ fun t => w t I := fun I => by
    refine holo_sum _ fun m _ => holo_mul ?_ ?_
    · exact holo_mono (hvq (I, m)) fun t ht => Set.mem_iInter.1 ht.2 (I, m)
    · exact holo_mono (zc_holo hyp.1 x _) fun t ht => (hs₁ ht).1
  obtain ⟨z₀, hz₀, hv₀, ho₀⟩ := exists_pt hyp x y₀ hy₀
  obtain ⟨I₀, hI₀, hne₀⟩ := GlobalTheory.T.block_metric_row_echelon_local K ι Φ y Ψ N j M n BM p k₀ l (pr y₀) z₀ hp hl hz₀ ho₀
  rw [← plk_eq hyp _ hp hv₀] at hne₀
  obtain ⟨C, B, hCB⟩ := GrChart.exists_isGrChart N j p.2 I₀ M.j_le hI₀
  let W : Set R.X := W₁ ∩ (fun t => w t I₀) ⁻¹' {0}ᶜ
  have hW : IsOpen W := (holo_continuousOn hW₁ (hw I₀)).isOpen_inter_preimage hW₁ isOpen_compl_singleton
  have hs : W ⊆ W₁ := Set.inter_subset_left
  have hne : ∀ t ∈ W, w t I₀ ≠ 0 := fun t ht => ht.2
  have hy : y₀ ∈ W := ⟨⟨⟨hy₀, hl⟩, Set.mem_iInter.2 hyq⟩, hne₀⟩
  refine ⟨W, fun t => grMat C B I₀ (w t), fun t => baseMono M (BM.F l) p (zc v R x t) * w t I₀, hW, hy,
    fun t ht => (hs₁ (hs ht)).1, fun t ht => (hs₁ (hs ht)).2, fun a b => ?_, fun t ht => ?_,
    holo_mul (holo_mono (baseMono_holo hyp x l) (hs.trans hs₁)) (holo_mono (hw I₀) hs),
    fun t ht => mul_ne_zero (baseMono_ne hyp (hs₁ (hs ht))) (hne t ht), fun t ht hbd => ?_⟩
  · have : (fun t => grMat C B I₀ (w t) a b) = fun t => C a b + ∑ I, w t I / w t I₀ * B I a b := by
      funext t
      simp [grMat, Matrix.add_apply, Matrix.sum_apply]
    rw [this]
    refine holo_add (holo_const _) (holo_sum _ fun I _ => holo_mul ?_ (holo_const _))
    exact holo_div (holo_mono (hw I) hs) (holo_mono (hw I₀) hs) hne
  · obtain ⟨z, hz, hv, ho⟩ := exists_pt hyp x t (hs₁ (hs ht)).1
    obtain ⟨h, a, hh, hd, ha, hw', -⟩ := GlobalTheory.T.block_metric_grassmann_chart_local K ι Φ y Ψ N j M n BM p k₀ l (pr t) z hp (hs₁ (hs ht)).2 hz ho
    have e := plk_eq hyp (BM.F l) hp hv
    have := hCB h a (w t) hh hd ha (fun I hI => by rw [← hw' I hI]; exact congrFun e I) (hne t ht)
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨z, hz, hv, ho⟩ := exists_pt hyp x t (hs₁ (hs ht)).1
    have e := plk_eq hyp (BM.F l) hp hv
    have hnz : plk M (BM.F l) k₀ z I₀ ≠ 0 := by rw [← e]; exact hne t ht
    rw [log_side hyp (hs₁ (hs ht)).1 hbd hz hv,
      GlobalTheory.T.block_metric_explicit_matrix_form K ι Φ y Ψ N j M n BM p k₀ l (pr t) z I₀ C B hp hCB ⟨(hs₁ (hs ht)).2, hbd⟩ hz ho hnz]
    simp only [w]
    rw [e, baseMono_eq (BM.F l) (base_eq hyp hv)]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.ChartEx
