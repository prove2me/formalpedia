-- Prove2me | solution 1 for GaspariniIacopetta2026.proposition_2_lower
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:36:09.216958+00:00
-- url     : https://prove2.me/submissions/16e2e1b0-2eee-4d88-8d82-0fb86faf3d29

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

open GaspariniIacopetta2026 Finset

theorem solution {T : ℕ} (al Λ : ℝ) (a q η : Fin T → ℝ) (hal : 0 < al)
    (hΛ : 0 < Λ) (ha : ∀ t, 0 ≤ a t) (hη : ∀ t, 0 < η t ∧ η t < q t)
    (hbudget : ∑ t, logShare (q t) (η t) ≤ Λ) :
    (∑ t, (a t / q t ^ (1 + al)) ^ (1 / (1 + al))) ^ (1 + al) / Λ ^ al
      ≤ guaranteedCost al a q η := by
  have hq (t) : 0 < q t := (hη t).1.trans (hη t).2
  let p := 1 + al
  let y := fun t => η t / q t
  let w := fun t => (a t / q t ^ p) ^ p⁻¹
  have hp : 0 < p := by dsimp [p]; linarith
  have hy (t) : 0 < y t := div_pos (hη t).1 (hq t)
  have hw (t) : 0 ≤ w t := Real.rpow_nonneg (div_nonneg (ha t) (Real.rpow_nonneg (hq t).le _)) _
  have hwp (t) : w t ^ p = a t / q t ^ p :=
    Real.rpow_inv_rpow (by exact div_nonneg (ha t) (Real.rpow_nonneg (hq t).le _)) hp.ne'
  have hsum : (∑ t, y t) ≤ Λ := by
    refine le_trans (sum_le_sum fun t _ => ?_) hbudget
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr ((div_lt_one (hq t)).mpr (hη t).2))
    dsimp [y, logShare]
    linarith
  let c := fun t => y t * (w t / y t) ^ p
  have hc (t) : 0 ≤ c t := mul_nonneg (hy t).le (Real.rpow_nonneg (div_nonneg (hw t) (hy t).le) _)
  have hcost : ∑ t, c t ≤ guaranteedCost al a q η := by
    unfold guaranteedCost
    apply sum_le_sum
    intro t _
    have hqpow : 0 < q t ^ al := Real.rpow_pos_of_pos (hq t) _
    have hηpow : 0 < η t ^ al := Real.rpow_pos_of_pos (hη t).1 _
    calc
      c t = a t / (η t ^ al * q t) := by
        dsimp only [c]
        rw [Real.div_rpow (hw t) (hy t).le, hwp, show p = 1 + al from rfl,
          Real.rpow_add (hy t), Real.rpow_one, Real.rpow_add (hq t), Real.rpow_one]
        rw [show y t ^ al = η t ^ al / q t ^ al from Real.div_rpow (hη t).1.le (hq t).le al]
        field_simp [(hy t).ne', (hq t).ne', hqpow.ne', hηpow.ne']
      _ ≤ a t * η t ^ (-al) / (q t - η t) := by
        rw [Real.rpow_neg (hη t).1.le, ← div_eq_mul_inv, ← div_div]
        exact div_le_div_of_nonneg_left (div_nonneg (ha t) hηpow.le)
          (sub_pos.mpr (hη t).2) (by linarith [(hη t).1])
  have H := Real.inner_le_weight_mul_Lp_of_nonneg univ (p := p) (by dsimp [p]; linarith)
    y (fun t => w t / y t) (fun t => (hy t).le) (fun t => div_nonneg (hw t) (hy t).le)
  have cancel (t) : y t * (w t / y t) = w t := by field_simp [(hy t).ne']
  simp only [cancel] at H
  change (∑ t, w t) ≤ (∑ t, y t) ^ (1 - p⁻¹) * (∑ t, c t) ^ p⁻¹ at H
  have Hpow := Real.rpow_le_rpow (sum_nonneg fun t _ => hw t) H hp.le
  rw [Real.mul_rpow (Real.rpow_nonneg (sum_nonneg fun t _ => (hy t).le) _)
       (Real.rpow_nonneg (sum_nonneg fun t _ => hc t) _),
      ← Real.rpow_mul (sum_nonneg fun t _ => (hy t).le),
      Real.rpow_inv_rpow (sum_nonneg fun t _ => hc t) hp.ne'] at Hpow
  have exp_id : (1 - p⁻¹) * p = al := by field_simp [hp.ne']; dsimp [p]; ring
  rw [exp_id] at Hpow
  simp only [one_div]
  change (∑ t, w t) ^ p / Λ ^ al ≤ _
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hΛ al)).mpr
  rw [mul_comm]
  exact Hpow.trans (mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun t _ => (hy t).le) hsum hal.le)
    hcost (sum_nonneg fun t _ => hc t) (Real.rpow_nonneg hΛ.le _))
