-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:36:06.772493+00:00
-- url     : https://prove2.me/submissions/afe06086-aceb-4b32-8f52-beb33fa55db8

import Mathlib
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_65.hex_66.Thm_CarbonPricingTraffic_theorem_3_4

open CarbonPricingTraffic in
theorem solution (C : FunctionClass) (hC : IsContinuousClass C) :
    implementabilityFactor C ≤ smoothnessBound C := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hR => ?_
  set r : ℝ := (smoothnessBound C).toReal + ε with hr
  have hr0 : 0 < r := by
    have := ENNReal.toReal_nonneg (a := smoothnessBound C)
    rw [hr]; exact add_pos_of_nonneg_of_pos this (by exact_mod_cast hε)
  have hRr : smoothnessBound C < ENNReal.ofReal r := by
    rw [hr, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hR.ne,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.lt_add_right hR.ne (by exact_mod_cast hε.ne')
  have hscale : ScalingImplements C r := by
    intro N J _ τ g hτ hgC B hB
    -- smoothness parameters with ratio below `r`
    have hpar : ∀ j, ∃ α β : ℝ, IsSmooth N (g j) α β ∧ α / (1 - β) < r := by
      intro j
      have hle : (⨅ (α : ℝ) (β : ℝ) (_ : IsSmooth N (g j) α β), ENNReal.ofReal (α / (1 - β))) ≤
          smoothnessBound C :=
        le_iSup_of_le N (le_iSup_of_le (g j) (le_iSup_of_le (hgC j) le_rfl))
      obtain ⟨α, hα⟩ := iInf_lt_iff.1 (hle.trans_lt hRr)
      obtain ⟨β, hβ⟩ := iInf_lt_iff.1 hα
      obtain ⟨hs, hlt⟩ := iInf_lt_iff.1 hβ
      exact ⟨α, β, hs, (ENNReal.ofReal_lt_ofReal_iff hr0).1 hlt⟩
    choose α β hsm hlt using hpar
    have hg : ∀ j, ContinuousOn (g j) N.feasible := fun j => (hC N (g j) (hgC j)).1
    obtain ⟨-, x, himpl, hresp⟩ := (theorem_3_4 N τ g hτ hg α β hsm).1 B hB
    refine ⟨fun j => mul_nonneg hr0.le (hB.1 j), x, himpl, fun j => ?_⟩
    refine (hresp j).trans ?_
    show α j / (1 - β j) * B j ≤ r * B j
    exact mul_le_mul_of_nonneg_right (hlt j).le (hB.1 j)
  calc implementabilityFactor C ≤ ENNReal.ofReal r :=
        iInf_le_of_le r (iInf_le_of_le hr0.le (iInf_le_of_le hscale le_rfl))
    _ = smoothnessBound C + ε := by
        rw [hr, ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hR.ne, ENNReal.ofReal_coe_nnreal]
