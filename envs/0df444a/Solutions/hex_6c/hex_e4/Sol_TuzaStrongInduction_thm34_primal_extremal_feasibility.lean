-- Prove2me | solution 1 for TuzaStrongInduction.thm34_primal_extremal_feasibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:46:13.423216+00:00
-- url     : https://prove2.me/submissions/e38a48a0-e6aa-4e36-a01a-3366d5495a79

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    let a_p     : ZSqrt := ⟨-18063, 81⟩
    let b_p     : ZSqrt := ⟨-54189, 243⟩
    let m_p     : ZSqrt := ⟨23895, -81⟩
    let db_p    : ZSqrt := ⟨-248364, 1044⟩
    let hb_p    : ZSqrt := ⟨727029, -3051⟩
    let mruin_p : ZSqrt := ⟨-496728, 2088⟩
    ZSqrt.pos a_p ∧ ZSqrt.pos b_p ∧ ZSqrt.pos m_p ∧
    ZSqrt.pos db_p ∧ ZSqrt.pos hb_p ∧ ZSqrt.pos mruin_p ∧
    ZSqrt.pos (ZSqrt.sub m_p b_p) ∧
    ZSqrt.pos (ZSqrt.sub b_p a_p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · right; right; right; exact ⟨by decide, by decide, by decide⟩
  · right; right; right; exact ⟨by decide, by decide, by decide⟩
  · right; right; left;  exact ⟨by decide, by decide, by decide⟩
  · right; right; right; exact ⟨by decide, by decide, by decide⟩
  · right; right; left;  exact ⟨by decide, by decide, by decide⟩
  · right; right; right; exact ⟨by decide, by decide, by decide⟩
  · right; right; left;  exact ⟨by decide, by decide, by decide⟩
  · right; right; right; exact ⟨by decide, by decide, by decide⟩
