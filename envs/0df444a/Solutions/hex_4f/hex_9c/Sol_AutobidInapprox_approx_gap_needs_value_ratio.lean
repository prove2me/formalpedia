-- Prove2me | solution 1 for AutobidInapprox.approx_gap_needs_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:40:30.517419+00:00
-- url     : https://prove2.me/submissions/39b9d616-08d1-48db-81d7-2a43ef09c306

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_2d.hex_6a.Thm_AutobidInapprox_approx_poa_value_ratio

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : ((2 - β) - (1 - β) * ε) * I.welfare x < (1 - β) * I.welfare y) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < ε * I.val i' j := by
  by_contra hcon
  push Not at hcon
  have hρ1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε, one_mul]; exact hε1
  have hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ (1 / ε) * I.val i j := by
    intro i i' j hpos
    have h := hcon i i' j hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith
  have key := approx_poa_value_ratio I hV β hβ0 hβ1 m x y heq hy (1 / ε) hρ1 hρ
  have := mul_le_mul_of_nonneg_left key hε.le
  have e1 : ε * ((1 - β) * (1 / ε) * I.welfare y) = (1 - β) * I.welfare y := by field_simp
  have e2 : ε * (((2 - β) * (1 / ε) - (1 - β)) * I.welfare x)
      = ((2 - β) - (1 - β) * ε) * I.welfare x := by field_simp
  rw [e1, e2] at this
  linarith
