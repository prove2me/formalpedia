-- Prove2me | solution 1 for BeyondLowerQuota.theorem_6_composite_thiele_upper_quota
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:40:23.254723+00:00
-- url     : https://prove2.me/submissions/5378c67a-388f-4a15-86cb-e08d871ed1ff

import Theorems.hex_ab.hex_5e.Thm_BeyondLowerQuota_adams_av_refinement_app_upper_quota
import Theorems.hex_e0.hex_e9.Thm_BeyondLowerQuota_theorem_6_refines_of_app_upper_quota

open BeyondLowerQuota

theorem solution (len : ℕ∞) (w : ℕ → ℕ → ℝ)
    (hw : IsCompositeThieleSeq len w) :
    SatisfiesAppUpperQuota (compositeThieleRule len w) ↔
      Refines (compositeThieleRule len w) adamsAVRule :=
  ⟨theorem_6_refines_of_app_upper_quota len w hw,
    adams_av_refinement_app_upper_quota (compositeThieleRule len w)⟩
