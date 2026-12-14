-- Prove2me | solution 1 for CurbEmissions.ExactStandard.increment
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:26.178771+00:00
-- url     : https://prove2.me/submissions/c2205b2f-ca89-4298-8acd-d5ec53cc3e4a

import Mathlib
import Definitions.hex_9f.hex_32.Def_CurbEmissions_ExactStandard_Model

open CurbEmissions.ExactStandard

private lemma numerator_ne_zero {u h d b m : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hd : d < 4 * h)
    (hbound : 0 < m * u / 4 - m * (u - b * d) ^ 2 / (u * (4 - d / h) ^ 2)) :
    2 * h * (u + b * d) - d * u ≠ 0 := by
  intro hzero
  have hfour : 0 < 4 - d / h := sub_pos.mpr ((div_lt_iff₀ hh).mpr hd)
  have hdiff : u - b * d = u * (4 - d / h) / 2 := by
    field_simp
    linarith only [hzero]
  have heq : m * (u - b * d) ^ 2 / (u * (4 - d / h) ^ 2) = m * u / 4 := by
    apply (div_eq_iff (mul_pos hu (pow_pos hfour 2)).ne').mpr
    rw [hdiff]
    ring
  rw [heq, sub_self] at hbound
  exact lt_irrefl _ hbound

theorem solution (P : Params) (hP : Standing P) :
    Th P ((2 * P.h1 * (P.ubar + P.b * (P.c - P.gam)) - (P.c - P.gam) * P.ubar) /
          ((P.c - P.gam) * (4 * P.h1 - (P.c - P.gam))))
        - pi1 P (s1DStar P) .D - pi2 P (s1DStar P) .D
      = P.m2 * (2 * P.h1 * (P.ubar + P.b * (P.c - P.gam)) - (P.c - P.gam) * P.ubar) ^ 2 /
          (8 * P.ubar * (P.c - P.gam) * (4 * P.h1 - (P.c - P.gam))) ∧
    ∀ xbar, Cond1 P xbar →
      0 < P.m2 * (2 * P.h1 * (P.ubar + P.b * (P.c - P.gam)) - (P.c - P.gam) * P.ubar) ^ 2 /
          (8 * P.ubar * (P.c - P.gam) * (4 * P.h1 - (P.c - P.gam))) := by
  obtain ⟨_, hgc, hr, hm1, hm2, _, hh, hu₀, hb⟩ := hP
  let d := P.c - P.gam
  have hd : 0 < d := sub_pos.mpr hgc
  change d / 2 ≤ P.h1 at hh
  change P.b * d ≤ P.ubar at hb
  have hh1 : 0 < P.h1 := by linarith only [hd, hh]
  have hL : 0 < 4 * P.h1 - d := by linarith only [hd, hh]
  have hu : 0 < P.ubar := lt_of_lt_of_le (by positivity) hu₀
  constructor
  · let A := 2 * P.h1 * (P.ubar + P.b * d) - d * P.ubar
    let K := d * (4 * P.h1 - d)
    let s := A / K
    have hK : 0 < K := mul_pos hd hL
    have hKs : K * s = A := mul_div_cancel₀ A hK.ne'
    have hs : s1DStar P = s := by
      change (2 * P.h1 * P.ubar - d * (P.ubar - 2 * P.h1 * P.b)) / K = A / K
      unfold A
      ring
    have hms : margin P s = P.ubar - d * s := by
      apply max_eq_right
      apply nonneg_of_mul_nonneg_right _ hL
      unfold K A at hKs
      linarith only [hKs, mul_nonneg hh1.le (sub_nonneg.mpr hb)]
    have hm0 : margin P 0 = P.ubar := by
      simp only [margin, mul_zero, sub_zero, max_eq_right hu.le]
    change Th P s - pi1 P (s1DStar P) .D - pi2 P (s1DStar P) .D =
      P.m2 * A ^ 2 / (8 * P.ubar * d * (4 * P.h1 - d))
    rw [hs]
    simp only [Th, pi1, pi2, consUtil, sales, hms, hm0]
    calc
      _ = P.m2 * (s * (2 * A - K * s)) / (8 * P.ubar) := by
        unfold A K
        field_simp
        ring
      _ = P.m2 * A ^ 2 / (8 * P.ubar * d * (4 * P.h1 - d)) := by
        rw [hKs, two_mul, add_sub_cancel_right, mul_assoc (8 * P.ubar) d]
        change P.m2 * (A / K * A) / (8 * P.ubar) = P.m2 * A ^ 2 / (8 * P.ubar * K)
        field_simp
  · intro xbar hc
    have hbound := lt_of_lt_of_le hc.1 (le_trans hc.2
      (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hA := numerator_ne_zero hu hh1 (sub_pos.mp hL) hbound
    exact div_pos (mul_pos hm2 (sq_pos_of_ne_zero hA))
      (mul_pos (mul_pos (mul_pos (by norm_num) hu) hd) hL)
