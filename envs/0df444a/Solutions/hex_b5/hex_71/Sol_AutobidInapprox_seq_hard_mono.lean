-- Prove2me | solution 1 for AutobidInapprox.seq_hard_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:50:50.140764+00:00
-- url     : https://prove2.me/submissions/882d0670-40f8-4c8f-8082-7e5670044c11

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems

noncomputable section
open Classical
open AutobidInapprox

theorem solution (ρ ρ' β : ℝ) (hρ : ρ' ≤ ρ) :
    (SeqRevenueHard ρ β → SeqRevenueHard ρ' β) ∧
      (∀ α μ : ℝ, SeqWelfareHard ρ α β μ → SeqWelfareHard ρ' α β μ) := by
  refine ⟨fun ⟨s, hs, hard⟩ => ⟨s, hs, ?_⟩, fun α μ ⟨s, hs, hard⟩ => ⟨s, hs, ?_⟩⟩
  · intro Sym _ _ L hL
    obtain ⟨f, hf, hfL⟩ := hard Sym L hL
    refine ⟨f, hf, fun x => ⟨fun hx => ?_, (hfL x).2⟩⟩
    obtain ⟨c, hc, hw, hT⟩ := (hfL x).1 hx
    refine ⟨c, hc, hw, fun T hT1 => ?_⟩
    obtain ⟨m, y, hseq, hrev⟩ := hT T hT1
    refine ⟨m, y, hseq, le_trans ?_ hrev⟩
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl hρ) hs.le
  · intro Sym _ _ L hL
    obtain ⟨f, hf, hfL⟩ := hard Sym L hL
    refine ⟨f, hf, fun x => ⟨fun hx => ?_, (hfL x).2⟩⟩
    obtain ⟨c, hc, hw, hT⟩ := (hfL x).1 hx
    refine ⟨c, hc, hw, fun T hT1 => ?_⟩
    obtain ⟨m, y, hseq, hwel⟩ := hT T hT1
    refine ⟨m, y, hseq, le_trans ?_ hwel⟩
    exact mul_le_mul_of_nonneg_right (max_le_max le_rfl hρ) hs.le
