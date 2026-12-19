-- Prove2me | solution 1 for MixedPB.threshold_value_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:51:19.37295+00:00
-- url     : https://prove2.me/submissions/fffb652e-ec7e-4c0e-9589-aa497a5cc909

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) :
    ∃ vstar, IsThresholdValue I μ B_MES P₀ vstar := by
  classical
  by_cases h : ∃ p, ThresholdEligible I μ B_MES P₀ p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun q => ThresholdEligible I μ B_MES P₀ q) (projectValue I μ)
      ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
    refine ⟨projectValue I μ p0, Or.inr ⟨⟨p0, (Finset.mem_filter.1 hp0).2, rfl⟩, fun q hq => ?_⟩⟩
    exact hmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)
  · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
