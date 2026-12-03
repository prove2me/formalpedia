-- Prove2me | solution 1 for Multihoming.Hump.reaction_maximizes
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:12.318575+00:00
-- url     : https://prove2.me/submissions/205fdf29-14c7-437d-bdc8-e9af49628ada

import Definitions.hex_f2.hex_eb.Def_Multihoming_Hump_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open Multihoming.Thresholds

theorem solution (t μ e pj : ℝ) (ht : 0 < t) (hμ0 : 0 ≤ μ) (hμt : μ < t) :
    ∀ p : ℝ, p * demandM t μ e p pj ≤
      reactM t μ e pj * demandM t μ e (reactM t μ e pj) pj := by
  intro p
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hadd : t + μ ≠ 0 := by linarith
  have hsq : 0 < t ^ 2 - μ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hμt) (by linarith : 0 < t + μ)]
  have hid : reactM t μ e pj * demandM t μ e (reactM t μ e pj) pj -
      p * demandM t μ e p pj =
      t / (t ^ 2 - μ ^ 2) * (p - reactM t μ e pj) ^ 2 := by
    unfold demandM reactM
    field_simp [ht0, hadd, ne_of_gt hsq]
    ring
  have hnonneg : 0 ≤ t / (t ^ 2 - μ ^ 2) * (p - reactM t μ e pj) ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt ht) (le_of_lt hsq)) (sq_nonneg _)
  rw [← hid] at hnonneg
  exact sub_nonneg.mp hnonneg
