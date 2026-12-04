-- Prove2me | solution 1 for Formalism.L2.DIV.path_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:30:05.679645+00:00
-- url     : https://prove2.me/submissions/ab05de59-5363-44ec-b6d6-2ad9f4c46cf8

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Theorems.hex_33.hex_f0.Thm_Formalism_L2_DIV_norm_inv_natCast_le_of_dvd
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
namespace Formalism.L2.DIV
theorem _root_.solution : PathBound := by
  intro K _ l hl J A B _ _ _ _ _ X ι D j1 s φ F hx hy hr he hS hE
  classical
  obtain ⟨hD, hg, hgP, hg1⟩ := hS
  have h0 := norm_l_pos l
  have h1 := norm_l_lt_one l
  set p : ℝ := ‖(l : ℂ_[l])‖ with hp
  set v : ℝ := (padicValNat l D : ℝ) with hv
  unfold PathData.val
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg h0.le _) ?_
  intro π _

  have hfac : ∀ j, ‖(((X.gam π j : ℕ) : ℂ_[l])⁻¹ * X.eps π j * X.e π j)‖ ≤
      p ^ (s j - v) * (if j = j1 then p ^ v else 1) := by
    intro j
    rw [norm_mul, norm_mul]
    have hs0 : 0 ≤ p ^ (s j) := Real.rpow_nonneg h0.le _
    by_cases hj : j = j1
    · rw [if_pos hj, ← Real.rpow_add h0, sub_add_cancel]
      have : X.gam π j = 1 := by rw [hj]; exact hg1 π
      rw [this, Nat.cast_one, inv_one, norm_one, one_mul]
      calc ‖X.eps π j‖ * ‖X.e π j‖ ≤ 1 * p ^ (s j) :=
            mul_le_mul (he π j) (hE π j) (norm_nonneg _) zero_le_one
        _ = p ^ (s j) := one_mul _
    · rw [if_neg hj, mul_one, sub_eq_add_neg, Real.rpow_add h0]
      have hi := norm_inv_natCast_le_of_dvd l hD (hg π j)
      have hv0 : 0 ≤ p ^ (-v) := Real.rpow_nonneg h0.le _
      calc ‖((X.gam π j : ℕ) : ℂ_[l])⁻¹‖ * ‖X.eps π j‖ * ‖X.e π j‖ ≤ p ^ (-v) * 1 * p ^ (s j) :=
            mul_le_mul (mul_le_mul hi (he π j) (norm_nonneg _) hv0) (hE π j) (norm_nonneg _)
              (by rw [mul_one]; exact hv0)
        _ = p ^ (s j) * p ^ (-v) := by ring
  have hprod : ‖∏ j : J, (((X.gam π j : ℕ) : ℂ_[l])⁻¹ * X.eps π j * X.e π j)‖ ≤
      p ^ (∑ j, (s j - v)) * p ^ v := by
    rw [norm_prod, Real.rpow_sum_of_pos h0]
    calc ∏ j : J, ‖(((X.gam π j : ℕ) : ℂ_[l])⁻¹ * X.eps π j * X.e π j)‖
        ≤ ∏ j : J, (p ^ (s j - v) * (if j = j1 then p ^ v else 1)) :=
          Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hfac j)
      _ = (∏ j : J, p ^ (s j - v)) * p ^ v := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j1 (fun _ => p ^ v),
            if_pos (Finset.mem_univ _)]
  have hiP := norm_inv_natCast_le_of_dvd l hD (hgP π)
  have hS0 : 0 ≤ p ^ (∑ j, (s j - v)) * p ^ v :=
    mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg h0.le _)
  have hv0 : 0 ≤ p ^ (-v) := Real.rpow_nonneg h0.le _
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖ι (X.x π φ)‖ * ‖∏ j : J, (((X.gam π j : ℕ) : ℂ_[l])⁻¹ * X.eps π j * X.e π j)‖ * ‖X.r π‖ *
        (‖((X.gamP π : ℕ) : ℂ_[l])⁻¹‖ * ‖ι (X.y π F)‖)
      ≤ 1 * (p ^ (∑ j, (s j - v)) * p ^ v) * 1 * (p ^ (-v) * 1) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (hx π) hprod (norm_nonneg _) zero_le_one) (hr π)
          (norm_nonneg _) (by rw [one_mul]; exact hS0))
          (mul_le_mul hiP (hy π) (norm_nonneg _) hv0)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by rw [one_mul, mul_one]; exact hS0)
    _ = p ^ (∑ j, (s j - v)) * (p ^ v * p ^ (-v)) := by ring
    _ = p ^ (∑ j, (s j - v)) := by
        rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero, mul_one]
end Formalism.L2.DIV
