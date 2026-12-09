-- Prove2me | solution 1 for Noba2021.Bridges.cadlagCompactBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:17.158713+00:00
-- url     : https://prove2.me/submissions/7bc07e5f-7545-4c8f-9606-f0f6d60eb9f7

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Bornology
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≤ T, |f t| ≤ B := by
  have H (t : ℝ≥0) : ∃ U ∈ 𝓝 t, IsBounded (f '' U) := by
    obtain ⟨l,hl⟩ := (hf t).2
    let B : ℝ := max (|f t|+1) (|l|+1)
    let S := {u | |f u| ≤ B}
    have hr : S ∈ 𝓝[Ici t] t := by
      have hh := (hf t).1.abs.eventually (gt_mem_nhds (show |f t| < B by
        exact (lt_add_one _).trans_le (le_max_left _ _)))
      exact hh.mono (fun _ hw => hw.le)
    have hL : S ∈ 𝓝[Iio t] t := by
      have hh := hl.abs.eventually (gt_mem_nhds (show |l| < B by
        exact (lt_add_one _).trans_le (le_max_right _ _)))
      exact hh.mono (fun _ hw => hw.le)
    have hh : S ∈ (𝓝[Iio t] t ⊔ 𝓝[Ici t] t) := ⟨hL,hr⟩
    rw [← nhdsWithin_union, Iio_union_Ici,nhdsWithin_univ] at hh
    refine ⟨S,hh,isBounded_iff_forall_norm_le.2 ⟨B,?_⟩⟩
    rintro z ⟨u,hu,rfl⟩
    change |f u| ≤ B at hu
    rwa [Real.norm_eq_abs]
  have HB := isBounded_image_of_isLocallyBounded_of_isCompact (isCompact_Icc : IsCompact (Icc 0 T)) H
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp HB
  exact ⟨max C 0,le_max_right _ _,fun t ht =>
    (by simpa only [Real.norm_eq_abs] using hC (f t) ⟨t,⟨bot_le,ht⟩,rfl⟩ :
      |f t| ≤ C).trans (le_max_left _ _)⟩
