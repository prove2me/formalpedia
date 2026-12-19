-- Prove2me | solution 1 for MixedPB.strong_ejr_plus_antitone_in_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:48:22.334847+00:00
-- url     : https://prove2.me/submissions/0aa48a8c-efb1-4e3b-ab92-a69a6331e721

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (α α' : ℝ) (hαα' : α' ≤ α)
    (Pstar : Finset P) (h : StrongEJRPlus I G α Pstar) :
    StrongEJRPlus I G α' Pstar := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  intro p hp N' hN
  obtain ⟨i, hi, hlt⟩ := h p hp N' hN
  refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hαα' I.budget_pos.le) hn.le
