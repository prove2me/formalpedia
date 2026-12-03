-- Prove2me | solution 1 for BnBPEP.WeakCvx.eq_32_one_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:32:19.729276+00:00
-- url     : https://prove2.me/submissions/c51533f8-b531-4938-a2b8-761fca60fd17

import Mathlib
import Definitions.hex_5a.hex_be.Def_SAGA_Convex_IsProxPoint
import Definitions.hex_2e.hex_02.Def_BnBPEP_WeakCvx_IsWeakSubgrad
import Definitions.hex_a9.hex_3d.Def_BnBPEP_WeakCvx_InWeakClass

set_option autoImplicit false
open BnBPEP.WeakCvx

private theorem prox_growth {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ConvexOn ℝ Set.univ (fun z => f z + 1 / 2 * ‖z‖ ^ 2))
    (x y : EuclideanSpace ℝ (Fin d))
    (hy : SAGA.Convex.IsProxPoint f (1 / 2) x y) :
    f y + 3 / 2 * ‖x - y‖ ^ 2 ≤ f x := by
  by_contra hn
  let D : ℝ := f y + 3 / 2 * ‖x - y‖ ^ 2 - f x
  have hD : 0 < D := sub_pos.mpr (lt_of_not_ge hn)
  let t : ℝ := min 1 (D / (‖x - y‖ ^ 2 + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hD (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : t * (‖x - y‖ ^ 2 + 1) ≤ D :=
    (le_div_iff₀ (by positivity : 0 < ‖x - y‖ ^ 2 + 1)).mp (min_le_right _ _)
  have hcv := hf.2 (Set.mem_univ y) (Set.mem_univ x)
    (sub_nonneg.mpr ht1) (le_of_lt ht) (by ring : (1 - t) + t = 1)
  have hnorm : ‖(1 - t) • y + t • x‖ ^ 2 =
      (1 - t) * ‖y‖ ^ 2 + t * ‖x‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x y]
    ring
  have hz : (1 - t) • y + t • x - x = (1 - t) • (y - x) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hdist : ‖(1 - t) • y + t • x - x‖ ^ 2 =
      (1 - t) ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hz, norm_smul, norm_sub_rev y x]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  have hp := hy ((1 - t) • y + t • x)
  norm_num at hp
  rw [hdist, norm_sub_rev y x] at hp
  simp only [smul_eq_mul] at hcv
  rw [hnorm] at hcv
  have hbad : t * (D - t / 2 * ‖x - y‖ ^ 2) ≤ 0 := by
    dsimp only [D]
    linarith only [hcv, hp]
  have hpos : 0 < D - t / 2 * ‖x - y‖ ^ 2 := by
    linarith only [hD, htD, ht]
  exact (not_le_of_gt (mul_pos ht hpos)) hbad

theorem solution {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (hL : 0 < L) (hf : InWeakClass 1 L f)
    (xstar : EuclideanSpace ℝ (Fin d)) (hxstar : ∀ z, f xstar ≤ f z)
    (h bk1 : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ bk1) (hhb : h * bk1 ≤ 2)
    (xk gk xk1 yk yk1 : EuclideanSpace ℝ (Fin d))
    (hg : IsWeakSubgrad 1 f xk gk) (hstep : xk1 = xk - h • gk)
    (hyk : SAGA.Convex.IsProxPoint f (1 / 2) xk yk)
    (hyk1 : SAGA.Convex.IsProxPoint f (1 / 2) xk1 yk1) :
    ‖(2 : ℝ) • (xk - yk)‖ ^ 2 + bk1 * (f yk1 - f xstar + ‖xk1 - yk1‖ ^ 2)
        - (4 + (1 - 2 * h) * bk1) * (f yk - f xstar + ‖xk - yk‖ ^ 2)
      ≤ h ^ 2 * bk1 * ‖gk‖ ^ 2 := by
  have hgrowth := prox_growth f hf.1 xk yk hyk
  have hsub := hg yk
  rw [← neg_sub xk yk, inner_neg_right, norm_neg] at hsub
  have hinner : ‖xk - yk‖ ^ 2 ≤ inner ℝ gk (xk - yk) := by
    linarith only [hgrowth, hsub]
  have hp := hyk1 yk
  norm_num at hp
  rw [norm_sub_rev yk1 xk1, norm_sub_rev yk xk1] at hp
  have heq : xk1 - yk = (xk - yk) - h • gk := by
    rw [hstep]
    abel
  have hnorm : ‖xk1 - yk‖ ^ 2 = ‖xk - yk‖ ^ 2 -
      2 * h * inner ℝ gk (xk - yk) + h ^ 2 * ‖gk‖ ^ 2 := by
    rw [heq, norm_sub_sq_real]
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [real_inner_comm (xk - yk) gk]
    ring
  rw [hnorm] at hp
  have hweighted := mul_le_mul_of_nonneg_left hp hb
  have hip := mul_le_mul_of_nonneg_left hinner
    (show 0 ≤ 2 * h * bk1 by positivity)
  have hgap : 0 ≤ (4 - 2 * h * bk1) * (f yk - f xstar) :=
    mul_nonneg (by linarith only [hhb]) (sub_nonneg.mpr (hxstar yk))
  have htwo : ‖(2 : ℝ) • (xk - yk)‖ ^ 2 = 4 * ‖xk - yk‖ ^ 2 := by
    norm_num [norm_smul, mul_pow]
  rw [htwo]
  linarith only [hweighted, hip, hgap]
