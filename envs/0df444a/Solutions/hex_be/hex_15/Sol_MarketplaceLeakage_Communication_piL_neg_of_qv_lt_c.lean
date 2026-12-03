-- Prove2me | solution 1 for MarketplaceLeakage.Communication.piL_neg_of_qv_lt_c
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:01:52.948313+00:00
-- url     : https://prove2.me/submissions/1118591d-8be7-4f75-9072-435853f22903

import Definitions.hex_da.hex_d9.Def_MarketplaceLeakage_Communication_banProfit
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MarketplaceLeakage.Communication

theorem solution {q v c : ℝ} (hc : 0 < c) (hcv : c < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hqv : q * v < c) :
    (∀ η : ℝ, 0 ≤ η → η < 1 → piL q v c η < 0) ∧
      (∀ η : ℝ, 0 ≤ η → η ≤ 1 → banProfit q v c η = piH q v c η) := by
  have hlow (η : ℝ) (hη : 0 ≤ η) (hη1 : η < 1) : piL q v c η < 0 := by
    dsimp [piL]
    apply mul_neg_of_pos_of_neg
    · have hηq : 0 ≤ η * q := mul_nonneg hη hq0.le
      linarith
    · have hv : 0 < v := lt_trans hc hcv
      have hqv0 : 0 ≤ q * v := mul_nonneg hq0.le hv.le
      have hcoef : 1 - (2 - q) * η ≤ 1 - η := by
        nlinarith [mul_nonneg hη (sub_nonneg.mpr hq1.le)]
      have hquot : (1 - (2 - q) * η) * q * v / (1 - η) ≤ q * v := by
        apply (div_le_iff₀ (sub_pos.mpr hη1)).2
        nlinarith [mul_le_mul_of_nonneg_right hcoef hqv0]
      linarith
  refine ⟨hlow, ?_⟩
  intro η hη hη1
  have hhigh : 0 ≤ piH q v c η := by
    dsimp [piH]
    exact mul_nonneg (mul_nonneg hη hq0.le) (sub_nonneg.mpr hcv.le)
  unfold banProfit
  by_cases hηone : η = 1
  · subst η
    have hlow1 : piL q v c 1 < 0 := by
      simpa [piL] using mul_neg_of_pos_of_neg hq0 (neg_neg_of_pos hc)
    exact max_eq_left (le_trans hlow1.le hhigh)
  · have hηlt : η < 1 := by
      rcases lt_or_eq_of_le hη1 with hlt | heq
      · exact hlt
      · exact False.elim (hηone heq)
    exact max_eq_left (le_trans (hlow η hη hηlt).le hhigh)
