-- Prove2me | solution 1 for MartOT.Opt.theorem_4_18
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:54:21.898335+00:00
-- url     : https://prove2.me/submissions/13c20889-79d1-47ee-baf6-d504506ccb4b

import Mathlib
import Definitions.hex_e0.hex_ac.Def_MartOT_Var_Setting
import Theorems.hex_57.hex_f4.Thm_MartOT_Curtain_theorem_4_18
namespace MartOT.Opt

open MeasureTheory

theorem _root_.solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : MartOT.Var.ConvexLE μ ν) :
    (∃! π : Measure (ℝ × ℝ), MartOT.Var.IsLeftCurtain μ ν π) ∧
      ∀ π : Measure (ℝ × ℝ), MartOT.Var.IsLeftCurtain μ ν π → MartOT.Var.IsMartingalePlan μ ν π := by
  first
  | exact ⟨((MartOT.Curtain.theorem_4_18 μ ν hμν)).1, (fun π => (fun hh1 => (((((MartOT.Curtain.theorem_4_18 μ ν hμν)).2 π) hh1)).2))⟩
  | (intros; exact ⟨((MartOT.Curtain.theorem_4_18 μ ν hμν)).1, (fun π => (fun hh1 => (((((MartOT.Curtain.theorem_4_18 μ ν hμν)).2 π) hh1)).2))⟩)
  | (apply MartOT.Curtain.theorem_4_18 <;> first | assumption | infer_instance)

end MartOT.Opt
