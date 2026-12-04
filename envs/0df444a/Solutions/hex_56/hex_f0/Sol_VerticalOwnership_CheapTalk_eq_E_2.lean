-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.eq_E_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:20:57.456406+00:00
-- url     : https://prove2.me/submissions/120ca5b8-9729-4c12-b778-a4c739ccc96f

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting
import Theorems.hex_b2.hex_65.Thm_VerticalOwnership_CheapTalk_theorem_2

open MeasureTheory ProbabilityTheory Filter Topology
namespace VerticalOwnership.CheapTalk

theorem _root_.solution (M : Model) (hM : M.Standing) :
    M.betaCT = M.zr / (1 - M.zr) * ((1 - M.zs) / (M.R M.Δ - M.zs) - 1) := by
  first
  | exact ((((VerticalOwnership.CheapTalk.theorem_2 M hM)).2).2).1
  | (intros; exact ((((VerticalOwnership.CheapTalk.theorem_2 M hM)).2).2).1)
  | (apply VerticalOwnership.CheapTalk.theorem_2 <;> first | assumption | infer_instance)

end VerticalOwnership.CheapTalk
