-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_exists_local_data_5784ec2a48f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:31:41.519563+00:00
-- url     : https://prove2.me/submissions/39906ef8-6f3f-4d9e-ac89-c26513847b84

import Mathlib
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_4e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PCoverChartLIntegral
import Theorems.hex_68.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_isOpen_image_of_cover_3f74170e1f04
import Theorems.hex_2a.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_exists_sheets_2f007cc0b186
import Theorems.hex_aa.hex_20.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_exists_section_3038e01c9ec5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm.M MeasureTheory Topology
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
theorem _root_.solution [Nonempty X] {q : X → Fin e → ℂ} {M₀ : Set X} {Δ : Set (Fin e → ℂ)}
    {d : ℕ} (hM : IsOpen M₀) (hΔ : IsClosed Δ) (hmaps : Set.MapsTo q M₀ Δᶜ)
    (hcov : IsCoveringMap hmaps.restrict) (hfib : ∀ z ∉ Δ, (M₀ ∩ q ⁻¹' {z}).encard = d)
    (z : (Δᶜ : Set (Fin e → ℂ))) :
    ∃ U : Set (Fin e → ℂ), IsOpen U ∧ (z : Fin e → ℂ) ∈ U ∧ U ⊆ Δᶜ ∧ ∃ W : Fin d → Set X,
      ∃ s : Fin d → (Fin e → ℂ) → X,
      (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ M₀) ∧ Pairwise (Function.onFun Disjoint W) ∧
      (∀ x ∈ M₀, q x ∈ U → ∃ i, x ∈ W i) ∧ (∀ i, ContinuousOn (s i) U) ∧
      (∀ i, ∀ u ∈ U, s i u ∈ W i ∧ q (s i u) = u) ∧
      (∀ i, ∀ x ∈ W i, q x ∈ U ∧ s i (q x) = x) := by
  obtain ⟨U, hUo, hzU, hUΔ, W, hWo, hWM, hWd, hWc, hbij⟩ :=
    exists_sheets hM hΔ hmaps hcov hfib z.1 z.2
  have hs := fun i => exists_section
    (fun O hO hOW => isOpen_image_of_cover hΔ hmaps hcov O hO (hOW.trans (hWM i))) (hWo i) (hbij i)
  choose s hsc hsU hsW using hs
  exact ⟨U, hUo, hzU, hUΔ, W, s, hWo, hWM, hWd, hWc, hsc, hsU,
    fun i x hx => ⟨(hbij i).mapsTo hx, hsW i x hx⟩⟩
end GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
