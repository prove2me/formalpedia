-- Prove2me | solution 1 for MixedPB.value_based_case_2_setup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:17:54.374487+00:00
-- url     : https://prove2.me/submissions/27dd6a1f-563a-4fd5-b94d-0a3fb3de2af7

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) (vstar : ℝ)
    (hT : IsThresholdValue I μ B_MES P₀ vstar) (p : P) (hpP : p ∉ P₀)
    (hv : vstar < projectValue I μ p) :
    B_MES < costSet I (upperContour I μ P₀ p) + I.cost p ∧ upperContour I μ P₀ p ⊆ P₀ ∧
      ∀ q ∈ upperContour I μ P₀ p, projectValue I μ p ≤ projectValue I μ q := by
  refine ⟨?_, Finset.filter_subset _ _, fun q hq => (Finset.mem_filter.1 hq).2⟩
  by_contra hle
  have helig : ThresholdEligible I μ B_MES P₀ p := ⟨hpP, not_lt.1 hle⟩
  rcases hT with ⟨hnone, -⟩ | ⟨-, hmax⟩
  · exact hnone ⟨p, helig⟩
  · exact absurd (hmax p helig) (not_le.2 hv)
