-- Prove2me | solution 1 for GaspariniIacopetta2026.proposition_2_proportional
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:36:52.371313+00:00
-- url     : https://prove2.me/submissions/31afe5af-6049-4b5b-b62f-92108a35899f

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib

open GaspariniIacopetta2026 Finset

private lemma cost_factor {al x : ℝ} (hal : 0 < al) (hx : 0 < x) :
    (1 - Real.exp (-x)) ^ (-al) * Real.exp x ≤
      x ^ (-al) * Real.exp ((1 + al / 2) * x) := by
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by linarith)
  rw [Real.sinh_eq] at hs
  have hshift : x * Real.exp (-(x/2)) ≤ 1 - Real.exp (-x) := by
    have H := mul_le_mul_of_nonneg_right (show x ≤ Real.exp (x/2) - Real.exp (-(x/2)) by linarith)
      (Real.exp_pos (-(x/2))).le
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show -(x/2) + -(x/2) = -x by ring] at H
    exact H
  have H := Real.rpow_le_rpow_of_nonpos (mul_pos hx (Real.exp_pos _)) hshift (neg_nonpos.mpr hal.le)
  refine (mul_le_mul_of_nonneg_right H (Real.exp_pos x).le).trans_eq ?_
  rw [Real.mul_rpow hx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem solution {T : ℕ} (al ε : ℝ) (a q : Fin T → ℝ) (hal : 0 < al)
    (hε : 0 < ε ∧ ε < 1) (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 < q t) (hT : 0 < T) :
    let w : Fin T → ℝ := fun t => (a t / q t ^ (1 + al)) ^ (1 / (1 + al))
    let W := ∑ t, w t
    let Λ := -Real.log (1 - ε)
    guaranteedCost al a q (fun t => q t * (1 - Real.exp (-(Λ * w t / W))))
      ≤ (1 - ε) ^ (-(1 + al / 2)) * (W ^ (1 + al) / Λ ^ al) := by
  intro w W Λ
  let x := fun t => Λ * w t / W
  have hw (t) : 0 < w t := Real.rpow_pos_of_pos (div_pos (ha t) (Real.rpow_pos_of_pos (hq t) _)) _
  have hwW (t) : w t ≤ W := single_le_sum (f := w) (fun t _ => (hw t).le) (mem_univ t)
  have hW : 0 < W := (hw ⟨0,hT⟩).trans_le (hwW _)
  have hbase : 0 < 1 - ε := sub_pos.mpr hε.2
  have hΛ : 0 < Λ := neg_pos.mpr (Real.log_neg hbase (by linarith [hε.1]))
  have hx (t) : 0 < x t := div_pos (mul_pos hΛ (hw t)) hW
  have hxΛ (t) : x t ≤ Λ := (div_le_iff₀ hW).mpr (mul_le_mul_of_nonneg_left (hwW t) hΛ.le)
  have hwp (t) : w t ^ (1 + al) = a t / q t ^ (1 + al) := by
    dsimp only [w]; rw [one_div, Real.rpow_inv_rpow (div_pos (ha t) (Real.rpow_pos_of_pos (hq t) _)).le (by linarith)]
  have hexp : Real.exp ((1 + al/2) * Λ) = (1 - ε) ^ (-(1 + al/2)) := by
    rw [Real.rpow_def_of_pos hbase]; dsimp [Λ]; congr 1; ring
  have hterm (t) :
      a t * (q t * (1 - Real.exp (-x t))) ^ (-al) / (q t - q t * (1 - Real.exp (-x t))) ≤
        Real.exp ((1 + al/2) * Λ) * (w t * (W ^ al / Λ ^ al)) := by
    have hu : 0 < 1 - Real.exp (-x t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hx t)))
    have hscale : a t / q t ^ (1 + al) * x t ^ (-al) = w t * (W ^ al / Λ ^ al) := by
      rw [← hwp, Real.rpow_add (hw t), Real.rpow_one,
        show x t ^ (-al) = (Λ * w t / W) ^ (-al) from rfl,
        Real.rpow_neg (div_pos (mul_pos hΛ (hw t)) hW).le, Real.div_rpow (mul_pos hΛ (hw t)).le hW.le,
        Real.mul_rpow hΛ.le (hw t).le]
      field_simp [(Real.rpow_pos_of_pos (hw t) al).ne', (Real.rpow_pos_of_pos hW al).ne',
        (Real.rpow_pos_of_pos hΛ al).ne']
    calc
      _ = (a t / q t ^ (1 + al)) * ((1 - Real.exp (-x t)) ^ (-al) * Real.exp (x t)) := by
        rw [show q t - q t * (1 - Real.exp (-x t)) = q t * Real.exp (-x t) by ring,
          Real.mul_rpow (hq t).le hu.le, Real.rpow_add (hq t), Real.rpow_one,
          Real.rpow_neg (hq t).le, Real.exp_neg]
        field_simp [(hq t).ne', (Real.rpow_pos_of_pos (hq t) al).ne', (Real.exp_pos (x t)).ne']
      _ ≤ (a t / q t ^ (1 + al)) * (x t ^ (-al) * Real.exp ((1 + al/2) * x t)) :=
        mul_le_mul_of_nonneg_left (cost_factor hal (hx t)) (div_pos (ha t) (Real.rpow_pos_of_pos (hq t) _)).le
      _ ≤ (a t / q t ^ (1 + al) * x t ^ (-al)) * Real.exp ((1 + al/2) * Λ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxΛ t) (by linarith)))
          (mul_pos (div_pos (ha t) (Real.rpow_pos_of_pos (hq t) _)) (Real.rpow_pos_of_pos (hx t) _)).le
      _ = _ := by rw [hscale, mul_comm]
  unfold guaranteedCost
  refine (sum_le_sum fun t _ => hterm t).trans_eq ?_
  rw [← mul_sum, ← sum_mul, hexp]
  dsimp only [W]
  rw [Real.rpow_add hW, Real.rpow_one]; ring
