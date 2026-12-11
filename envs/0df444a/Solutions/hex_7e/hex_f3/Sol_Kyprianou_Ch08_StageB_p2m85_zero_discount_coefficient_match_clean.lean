-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T15:19:03.279084+00:00
-- url     : https://prove2.me/submissions/d77ca395-6613-4b1b-b998-ab09664fb635

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch08.StageB.p2m85_zero_discount_coefficient_match
-- Original proof   : submission bad8139f-0b85-40d9-b42b-578920cf5360 by WillR (2026-11-24T19:00:02.636534+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_05.hex_2e.Thm_Kyprianou_Ch08_StageB_source_result81_phi_quotient_at_zero
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_d4.hex_05.Thm_Kyprianou_Ch08_StageB_source_scale_laplace_gap_pos
import Theorems.hex_5d.hex_b4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_clean
import Theorems.hex_ba.hex_51.Thm_Kyprianou_Ch08_StageB_p2m85_source_scale_cumulative_nonnegative
import Theorems.hex_a9.hex_78.Thm_Kyprianou_Ch08_StageB_p2m85_cumulative_reciprocal_limit
import Theorems.hex_cf.hex_ac.Thm_Kyprianou_Ch08_StageB_p2m85_zero_root_slope_sequence
import Theorems.hex_6f.hex_ac.Thm_Kyprianou_Ch08_StageB_p2m85_zero_root_mass_match
import Theorems.hex_04.hex_bf.Thm_Kyprianou_Ch08_StageB_p2m85_positive_root_coefficient_zero
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) :
    ∃ c : ℝ,
      Tendsto (fun q : ℝ => q / Phi ψ q) (nhdsWithin 0 (Ioi 0)) (𝓝 c) ∧
      Tendsto (fun z : ℝ => Zscale 0 (W 0) z / W 0 z) atTop (𝓝 c) := by
  obtain ⟨hd, hn⟩ := source_result81_phi_quotient_at_zero Ω P D ψ hψ W hW
  have hex : ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun q : ℝ => q / Phi ψ q)
      (nhdsWithin 0 (Ioi 0)) (𝓝 c) := by
    by_cases h : ∃ d, HasPositiveFiniteRightPsiSlope ψ d
    · obtain ⟨d,h⟩ := h
      exact ⟨d,h.1.le,hd d h⟩
    · exact ⟨0,le_rfl,hn h⟩
  obtain ⟨c,hc,hlim⟩ := hex
  refine ⟨c,hlim,?_⟩
  simp only [Zscale, zero_mul, add_zero, one_div]
  obtain ⟨ν,hs,hf,hlap,hV⟩ := p2m85_source_scale_cumulative_nonnegative D ψ W hψ hW 0 le_rfl
  obtain ⟨n,_,hr,_,_⟩ := source_result8_2_v2_clean Ω P D ψ W hψ hW 0 le_rfl
  have hp : ν univ ≠ 0 := by
    intro h
    have h1 : ν (Iic 1) = 0 := measure_mono_null (subset_univ _) h
    have h' := hV 1
    rw [h1, ENNReal.toReal_zero] at h'
    exact (mul_pos (Real.exp_pos _) (hr.1 1 zero_lt_one)).ne' h'
  have hφ := (hW 0 le_rfl).1.2.1.1
  have hrec := p2m85_cumulative_reciprocal_limit ν (W 0) (Phi ψ 0) hφ hf hp hV
  rcases hφ.eq_or_lt with he | he
  · have hzero : ψ 0 = 0 := by
      simpa [SpectrallyNegativeModel.toData] using (hψ 0 1 le_rfl (by norm_num)).2
    have hseq := p2m85_zero_root_slope_sequence ψ W hW
      (source_result81_law_laplace_convex Ω P D ψ hψ) hzero he.symm c hlim
    have hm := p2m85_zero_root_mass_match ν ψ c hs
      (fun s hs => source_scale_laplace_gap_pos ψ W hW 0 s le_rfl hs.le
        (by rw [← he]; exact hs))
      (by simpa only [← he, zero_add, sub_zero] using hlap) hseq
    rwa [if_pos he.symm, hm, ENNReal.toReal_ofReal hc] at hrec
  · have hz := p2m85_positive_root_coefficient_zero D ψ W hψ hW c he hlim
    rw [if_neg he.ne'] at hrec
    exact hz.symm ▸ hrec
