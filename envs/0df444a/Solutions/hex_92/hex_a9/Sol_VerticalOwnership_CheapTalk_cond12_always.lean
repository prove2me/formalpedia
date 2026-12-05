-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.cond12_always
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:14:02.394762+00:00
-- url     : https://prove2.me/submissions/84139329-2865-4e05-91f1-241311ae725e

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting
import Theorems.hex_b2.hex_65.Thm_VerticalOwnership_CheapTalk_theorem_2

open MeasureTheory ProbabilityTheory Filter Topology
namespace VerticalOwnership.CheapTalk

theorem _root_.solution (M : Model) (hM : M.Standing) :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, M.cond12 β := by
  first
  | exact ((VerticalOwnership.CheapTalk.theorem_2 M hM)).1
  | (intros; exact ((VerticalOwnership.CheapTalk.theorem_2 M hM)).1)
  | (apply VerticalOwnership.CheapTalk.theorem_2 <;> first | assumption | infer_instance)

end VerticalOwnership.CheapTalk
