-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.regular_family_pullback_involution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:46.699139+00:00
-- url     : https://prove2.me/submissions/6cd12749-7980-40ba-9f64-b05acee1fe1a

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_22.hex_b5.Thm_PositivityTheory_Xgp_an_conj_cj_apply
import Theorems.hex_60.hex_4f.Thm_PositivityTheory_Xgp_an_conj_contDiffAt_lim
import Theorems.hex_75.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_contDiffAt_of_smoothOn
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
import Theorems.hex_05.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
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
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (ha : Anti A c) {s : X → X → ℂ}
    (hV : IsOpen (bdry s)ᶜ) (hb : ∀ y, c y ∈ bdry s ↔ y ∈ bdry s) {ph : X → ℝ} {phT : ℝ → X → ℝ}
    (hph : ∀ y ∉ bdry s, ph (c y) = ph y) (hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (phT t))
    (hC : IsRegFamilyC2 A s ph phT) : IsRegFamilyC2 A s ph fun t => phT t ∘ c := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hG : ∀ k, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (bdry s)ᶜ,
      ContDiffAt ℝ ∞ (phT t ∘ (A.chart k).symm) z := fun k => hT.mono fun t ht z hz =>
    GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn isOpen_univ ht k hz.1 trivial
  have hΦ : ∀ k, ∀ z ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (bdry s)ᶜ,
      ContDiffAt ℝ 2 (ph ∘ (A.chart k).symm) z := by
    intro k z hz
    have hO := (A.chart k).isOpen_inter_preimage_symm hV
    exact contDiffAt_lim hO (hG k)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 fun K h1 h2 => (hC k K h1 h2).1)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 fun K h1 h2 => (hC k K h1 h2).2.1)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hO).2 fun K h1 h2 => (hC k K h1 h2).2.2) hz
  intro j K hKs hK
  have hOo := (A.chart j).isOpen_inter_preimage_symm hV
  have hloc : ∀ y0 ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (bdry s)ᶜ, ∃ N ∈ 𝓝 y0,
      TendstoUniformlyOn (fun t => (phT t ∘ c) ∘ (A.chart j).symm) (ph ∘ (A.chart j).symm) (𝓝[>] 0) N ∧
      TendstoUniformlyOn (fun t => fderiv ℝ ((phT t ∘ c) ∘ (A.chart j).symm))
        (fderiv ℝ (ph ∘ (A.chart j).symm)) (𝓝[>] 0) N ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ ((phT t ∘ c) ∘ (A.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (ph ∘ (A.chart j).symm))) (𝓝[>] 0) N := by
    intro y0 hy0
    obtain ⟨k, hk⟩ := A.cover (c ((A.chart j).symm y0))
    set W := (A.chart j).target ∩ (A.chart j).symm ⁻¹' (c ⁻¹' ((A.chart k).source ∩ (bdry s)ᶜ)) with hWdef
    have hWo : IsOpen W :=
      (A.chart j).isOpen_inter_preimage_symm (((A.chart k).open_source.inter hV).preimage hc)
    have hy0W : y0 ∈ W := ⟨hy0.1, hk, fun h => hy0.2 ((hb _).1 h)⟩
    obtain ⟨N, hN0, hNW, hN⟩ := local_compact_nhds (hWo.mem_nhds hy0W)
    set τ := A.chart k ∘ c ∘ (A.chart j).symm with hτdef
    have hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y := by
      intro y hy
      have hR : ContDiffAt ℝ 2 (fun z => star (A.chart k (c ((A.chart j).symm z)))) y :=
        ((ha j k y ⟨hy.1, hy.2.1⟩).contDiffAt (n := 2)).restrict_scalars ℝ
      have := ((cj e).contDiff (n := 2)).contDiffAt.comp y hR
      convert this using 1
      funext z
      simp [hτdef, cj_apply]
    have hWU : Set.MapsTo τ W ((A.chart k).target ∩ (A.chart k).symm ⁻¹' (bdry s)ᶜ) := by
      intro y hy
      refine ⟨(A.chart k).map_source hy.2.1, ?_⟩
      show (A.chart k).symm ((A.chart k) (c ((A.chart j).symm y))) ∈ (bdry s)ᶜ
      rw [(A.chart k).left_inv hy.2.1]
      exact hy.2.2
    have hτN : IsCompact (τ '' N) :=
      hN.image_of_continuousOn fun y hy => (hτ y (hNW hy)).continuousAt.continuousWithinAt
    obtain ⟨c0, c1, c2⟩ := hC k _ ((hWU.mono_left hNW).image_subset) hτN
    refine ⟨N, hN0, ?_⟩
    refine AnalyticLimit.C2ConvergencePullback.local_c2_convergence_pullback (G := fun t => phT t ∘ (A.chart k).symm)
      (Φ := ph ∘ (A.chart k).symm) hWo hτ hWU ((hG k).mono fun t ht z hz => (ht z hz).of_le h2) (hΦ k)
      ?_ ?_ hN hNW c0 c1 c2
    · intro t y hy
      show phT t (c ((A.chart j).symm y)) =
        phT t ((A.chart k).symm ((A.chart k) (c ((A.chart j).symm y))))
      rw [(A.chart k).left_inv hy.2.1]
    · intro y hy
      show ph ((A.chart j).symm y) = ph ((A.chart k).symm ((A.chart k) (c ((A.chart j).symm y))))
      rw [(A.chart k).left_inv hy.2.1]
      exact (hph _ fun h => hy.2.2 ((hb _).2 h)).symm
  refine ⟨?_, ?_, ?_⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, h, -, -⟩ := hloc y hy
    exact ⟨N, hN, h⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, -, h, -⟩ := hloc y hy
    exact ⟨N, hN, h⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (AnalyticLimit.C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, -, -, h⟩ := hloc y hy
    exact ⟨N, hN, h⟩
end PositivityTheory.Xgp.an_conj
