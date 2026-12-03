-- Prove2me | solution 1 for MarketplaceLeakage.Communication.piL_deriv_and_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:57.866483+00:00
-- url     : https://prove2.me/submissions/8ef1e4ea-24c5-4613-bc10-781593a40d42

import Definitions.hex_25.hex_87.Def_MarketplaceLeakage_Communication_piH
import Definitions.hex_a9.hex_75.Def_MarketplaceLeakage_Communication_piL
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MarketplaceLeakage.Communication

theorem solution {q v c : ℝ} (hc : 0 < c) (hcv : c < v) (hq0 : 0 < q)
    (hq1 : q < 1) (hqv : c < q * v) :
    (∀ η : ℝ, η ≠ 1 → HasDerivAt (piL q v c)
        (-(1 - q) * q * v / (1 - η) ^ 2 * ((2 - η) * q * η + 2 * (1 - η) ^ 2) + c * (1 - q)) η) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 → (1 - η) ^ 2 < (2 - η) * q * η + 2 * (1 - η) ^ 2) ∧
      (∀ η : ℝ, 0 ≤ η → η < 1 →
        -(1 - q) * q * v / (1 - η) ^ 2 * ((2 - η) * q * η + 2 * (1 - η) ^ 2) + c * (1 - q) < 0) ∧
      StrictAntiOn (piL q v c) (Set.Ico 0 1) ∧ StrictMono (piH q v c) := by
  have hderiv (η : ℝ) (hη : η ≠ 1) : HasDerivAt (piL q v c)
      (-(1 - q) * q * v / (1 - η) ^ 2 * ((2 - η) * q * η + 2 * (1 - η) ^ 2) + c * (1 - q)) η := by
    have hd : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
    have hA := ((hasDerivAt_id η).const_sub 1).add ((hasDerivAt_id η).mul_const q)
    have hN := ((((hasDerivAt_id η).const_mul (2 - q)).const_sub 1).mul_const q).mul_const v
    have hD := (hasDerivAt_id η).const_sub 1
    have hRatio := (hN.div hD hd).sub_const c
    change HasDerivAt
      (fun t : ℝ => (1 - t + t * q) * ((1 - (2 - q) * t) * q * v / (1 - t) - c)) _ η
    convert hA.mul hRatio using 1
    all_goals try rfl
    simp only [Pi.div_apply, Pi.add_apply, id_eq, one_mul]
    field_simp [hd]
    ring
  have haux (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
      (1 - η) ^ 2 < (2 - η) * q * η + 2 * (1 - η) ^ 2 := by
    have hsq : 0 < (1 - η) ^ 2 := sq_pos_of_pos (sub_pos.mpr hη1)
    have ht : 0 ≤ (2 - η) * q * η :=
      mul_nonneg (mul_nonneg (by linarith) hq0.le) hη0
    linarith
  have hneg (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1) :
      -(1 - q) * q * v / (1 - η) ^ 2 * ((2 - η) * q * η + 2 * (1 - η) ^ 2) + c * (1 - q) < 0 := by
    have hsq : 0 < (1 - η) ^ 2 := sq_pos_of_pos (sub_pos.mpr hη1)
    have hqv0 : 0 < q * v := lt_trans hc hqv
    have hprod : c < q * v * ((2 - η) * q * η + 2 * (1 - η) ^ 2) / (1 - η) ^ 2 := by
      apply (lt_div_iff₀ hsq).2
      exact lt_trans (mul_lt_mul_of_pos_right hqv hsq)
        (mul_lt_mul_of_pos_left (haux η hη0 hη1) hqv0)
    have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hq1) (sub_neg.mpr hprod)
    convert hm using 1 <;> first | rfl | ring
  have hanti : StrictAntiOn (piL q v c) (Set.Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 1)
    · intro η hη
      exact (hderiv η (ne_of_lt hη.2)).continuousAt.continuousWithinAt
    · intro η hη
      have hm : η ∈ Set.Ico (0 : ℝ) 1 := interior_subset hη
      rw [(hderiv η (ne_of_lt hm.2)).deriv]
      exact hneg η hm.1 hm.2
  refine ⟨hderiv, haux, hneg, hanti, ?_⟩
  intro a b hab
  change a * q * (v - c) < b * q * (v - c)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hab hq0) (sub_pos.mpr hcv)
