-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.regularization_glue_C2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:05:54.25514+00:00
-- url     : https://prove2.me/submissions/cb3fb91f-3bde-4891-9d73-800cbaef31ef

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
import Theorems.hex_6d.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_reg_glue_explicit
import Theorems.hex_4c.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_glue_C2_local
import Theorems.hex_05.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
import Theorems.hex_87.hex_18.Thm_ReciprocityTheory_AnForm_P_glue_cutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : FinHolAtlas e X) (Θ th : LocPot X) (s : X → X → ℂ) (ph : X → ℝ), A.Compatible B → (∀ x, ∃ j, x ∈ chartBall B j 1) → (∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) → IsPotential A Θ → IsPosPot A Θ → IsPotential A th → IsClosed (bdry s) → A.SmoothOn (bdry s)ᶜ ph → ∃ K : ℝ, 0 < K ∧ ∀ (t₀ : ℝ) (δ : ℝ → ℝ) (f : ℝ → Fin B.n → X → ℝ), 0 < t₀ → Tendsto δ (𝓝[>] 0) (𝓝 0) → (∀ t, 0 < t → t ≤ t₀ → t ≤ δ t ∧ δ t ≤ 1 ∧ (∀ j, A.SmoothOn (chartBall B j (5 / 4)) (f t j)) ∧ (∃ Mb : ℝ, ∀ j, ∀ y ∈ chartBall B j (5 / 4), |f t j y| ≤ Mb) ∧ (∀ j, IsPshOn A (chartBall B j (5 / 4)) (th + LocPot.ofFun (f t j))) ∧ ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f t j y - f t k y| ≤ δ t) → (∀ j, ∀ K' ⊆ ball (0 : Fin e → ℂ) (5 / 4) ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ, IsCompact K' → TendstoUniformlyOn (fun t => f t j ∘ (B.chart j).symm) (ph ∘ (B.chart j).symm) (𝓝[>] 0) K' ∧ TendstoUniformlyOn (fun t => fderiv ℝ (f t j ∘ (B.chart j).symm)) (fderiv ℝ (ph ∘ (B.chart j).symm)) (𝓝[>] 0) K' ∧ TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t j ∘ (B.chart j).symm))) (fderiv ℝ (fderiv ℝ (ph ∘ (B.chart j).symm))) (𝓝[>] 0) K' ∧ ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ K', ‖fderiv ℝ (f t j ∘ (B.chart j).symm) z - fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤ M * t) → ∃ F : ℝ → X → ℝ, (∀ t, 0 < t → t ≤ t₀ → A.Smooth (F t) ∧ IsPsh A (th + LocPot.ofFun (F t) + Θ.rsmul (K * δ t)) ∧ ∀ j, ∀ y ∈ chartBall B j (5 / 4), f t j y ≤ F t y ∧ F t y ≤ f t j y + K * δ t) ∧ IsRegFamilyC2 A s ph F := by
  intro e X _ _ _ A B Θ th s ph hAB hcov h2 hΘ hΘpos hth hbd hph
  obtain ⟨η, hη⟩ := glue_cutoff A B hAB h2
  by_cases hne : Nonempty (Fin B.n)
  swap
  · have hX : IsEmpty X := ⟨fun x => hne ⟨(hcov x).choose⟩⟩
    refine ⟨1, one_pos, fun t₀ δ f _ _ _ _ => ⟨fun _ _ => 0, fun t _ _ => ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · exact fun k y _ => (hX.false ((A.chart k).symm y)).elim
    · exact fun x => (hX.false x).elim
    · exact fun j y _ => (hX.false y).elim
    · exact fun j => (hX.false ((A.chart j).symm 0)).elim
  obtain ⟨K₀, hK₀, hG⟩ := reg_glue_explicit A B Θ th hAB hcov h2 hΘ hΘpos hth η hη
  refine ⟨2 * K₀, by positivity, ?_⟩
  intro t₀ δ f ht₀ hδ H hc
  have hMbE : ∀ t, ∃ Mb : ℝ, 0 < t → t ≤ t₀ →
      ∀ j, ∀ y ∈ chartBall B j (5 / 4), |f t j y| ≤ Mb := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ t₀
    · obtain ⟨Mb, h⟩ := (H t ht.1 ht.2).2.2.2.1
      exact ⟨Mb, fun _ _ => h⟩
    · exact ⟨0, fun h1 h3 => (ht ⟨h1, h3⟩).elim⟩
  choose Mb hMb using hMbE
  refine ⟨fun t y => ReciprocityTheory.AnForm.A.regMax (δ t)
    (fun j => glueArg B (f t) η (δ t) (Mb t) j y) + K₀ * δ t, ?_, ?_⟩
  · intro t h0 h1
    obtain ⟨hle, hle1, hsm, -, hps, hov⟩ := H t h0 h1
    have hpos : 0 < δ t := h0.trans_le hle
    obtain ⟨s1, s2, s3⟩ := hG (δ t) (Mb t) (f t) hpos hle1 hsm (hMb t h0 h1) hps hov
    refine ⟨fun k => (s1 k).add contDiffOn_const, s2 _, fun j y hy => ?_⟩
    have := abs_le.1 (s3 j y hy)
    constructor <;> linarith [this.1, this.2]
  · intro jA K hKs hKc
    have hO : IsOpen ((A.chart jA).target ∩ (A.chart jA).symm ⁻¹' (bdry s)ᶜ) :=
      (A.chart jA).isOpen_inter_preimage_symm hbd.isOpen_compl
    have hloc := fun z hz => glue_C2_local A B s ph hAB hcov h2 hbd hph η hη K₀ t₀ δ Mb f ht₀ hδ
      (fun t h0 h1 => ⟨(H t h0 h1).1, (H t h0 h1).2.1, (H t h0 h1).2.2.1, hMb t h0 h1,
        (H t h0 h1).2.2.2.2.2⟩) (fun j K' hK' hK'c => hc j K' hK' hK'c) jA z hz
    refine ⟨?_, ?_, ?_⟩
    · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1
        (GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds
          fun y hy => ?_) K hKs hKc
      obtain ⟨N, hN, h, -, -⟩ := hloc y hy
      exact ⟨N, hN, h⟩
    · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1
        (GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds
          fun y hy => ?_) K hKs hKc
      obtain ⟨N, hN, -, h, -⟩ := hloc y hy
      exact ⟨N, hN, h⟩
    · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hO).1
        (GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds
          fun y hy => ?_) K hKs hKc
      obtain ⟨N, hN, -, -, h⟩ := hloc y hy
      exact ⟨N, hN, h⟩
end GlobalTheory.CompanionTheory.Ar.Giv
