-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.riskRootScaleDomain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:58.438977+00:00
-- url     : https://prove2.me/submissions/383d732d-4ea8-4653-a9a2-ee2da4484aa3

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a5.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result81_convex_root_bridge
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
open MeasureTheory Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q) :
    IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) ∧
        ∀ θ : ℝ, 0 ≤ θ → (phi L q < θ ↔ q < L.ψ θ) := by
  have H (r : ℝ) (hr : 0 < r) : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → r < L.ψ θ := by
    by_cases h : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨h,Or.inl hl⟩)
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public L r hr hd h
    · exact chat04_psi_eventually_gt_of_unbounded_variation L r hr h
  have hlarge (r : ℝ) : ∃ t : ℝ, 0 < t ∧ r < L.ψ t := by
    obtain ⟨t,ht,hT⟩ := H (max r 1) (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
    have ht' : t ≤ t+1 := by linarith
    exact ⟨t+1,by linarith,(le_max_left r 1).trans_lt (hT (t+1) ht')⟩
  have hzero : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hDom := Kyprianou.Ch08.StageB.source_result81_convex_root_bridge L.ψ hzero
      (levy_laplace_exponent_convexOn_nonnegative L)
      ((levy_laplace_exponent_continuousOn_nonnegative L).mono Ioi_subset_Ici_self)
      hlarge q hq
  have hgreatest : IsGreatest {θ : ℝ | 0 ≤ θ ∧ L.ψ θ = q} (phi L q) :=
    ⟨hDom.1.2.1,hDom.1.2.2⟩
  exact ⟨hgreatest,hDom.2⟩
