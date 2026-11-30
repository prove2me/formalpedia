-- Prove2me | solution 1 for RootFieldNumerics.A1.compare_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:04.087045+00:00
-- url     : https://prove2.me/submissions/fc9a4d90-2b8a-4e8c-9485-cb62a140b770

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_1c.hex_5a.Thm_RootFieldNumerics_A1_dl_nonneg_of_pos
import Theorems.hex_3f.hex_9a.Thm_RootFieldNumerics_A1_dl_chart
import Theorems.hex_70.hex_42.Thm_RootFieldNumerics_A1_compare_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution [CompactSpace X] {A : FinHolAtlas e X} {Ω Q : LocPot X} (hΩ : IsPotential A Ω)
    (hpos : IsPosPot A Ω) (hQ : IsPotential A Q) :
    ∃ c₀ > (0 : ℝ), ∀ k, ∀ y ∈ (A.chart k).target, ∀ v, c₀ * dl A Q k y v ≤ dl A Ω k y v := by
  classical
  have hsrc : ∀ p, p ∈ (A.chart (chartIdx A p)).source := fun p => Classical.choose_spec (A.cover p)
  have key := fun p => compare_local hΩ hpos hQ p (chartIdx A p) (hsrc p)
  choose r hr m hbd using key
  let V : X → Set X := fun p => (A.chart (chartIdx A p)).source ∩
    (A.chart (chartIdx A p)) ⁻¹' Metric.ball (A.chart (chartIdx A p) p) (r p)
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    (A.chart _).continuousOn.isOpen_inter_preimage (A.chart _).open_source Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun p _ => Set.mem_iUnion.2 ⟨p, hsrc p, Metric.mem_ball_self (hr p)⟩)
  have hC0 : 0 ≤ ∑ p ∈ t, |m p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(1 + ∑ p ∈ t, |m p|)⁻¹, by positivity, fun k y hy v => ?_⟩
  obtain ⟨p, hpt, hqV⟩ : ∃ p ∈ t, (A.chart k).symm y ∈ V p := by
    simpa using ht (Set.mem_univ ((A.chart k).symm y))
  rw [dl_chart hΩ _ k hy hqV.1, dl_chart hQ _ k hy hqV.1]
  have ht' := (A.chart _).map_source hqV.1
  have hb := hbd p _ hqV.2 ht' (fderiv ℂ (A.chart (chartIdx A p) ∘ (A.chart k).symm) y v)
  have h0 := dl_nonneg_of_pos hpos _ ht' (fderiv ℂ (A.chart (chartIdx A p) ∘ (A.chart k).symm) y v)
  have hCm : m p ≤ ∑ p ∈ t, |m p| :=
    (le_abs_self (m p)).trans (Finset.single_le_sum (fun i _ => abs_nonneg (m i)) hpt)
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith
end RootFieldNumerics.A1
