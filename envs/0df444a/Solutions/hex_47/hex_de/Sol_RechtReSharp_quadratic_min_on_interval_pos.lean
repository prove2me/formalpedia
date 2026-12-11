-- Prove2me | solution 1 for RechtReSharp.quadratic_min_on_interval_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:44:59.975746+00:00
-- url     : https://prove2.me/submissions/183043c6-51ce-4dda-bb62-892b70bad595

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (c_num c_den x_num x_den : Int)
    (hcd : 0 < c_den) (hxd : 0 < x_den) (hcn : 0 <= c_num)
    (hx_lt_2 : x_num < 2 * x_den)
    (h_at_end : 0 < c_den * x_den * x_den - c_den * x_num * x_den + c_num * x_num * x_num) :
    forall t_num : Int, 0 <= t_num -> t_num <= x_num ->
      0 < c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num := by
  intro t_num ht0 htx
  by_cases hcase : 2 * c_num * x_num <= c_den * x_den
  · have hxt : 0 <= x_num - t_num := by omega
    have hsum : x_num + t_num <= 2 * x_num := by omega
    have hcmul : c_num * (x_num + t_num) <= c_num * (2 * x_num) :=
      Int.mul_le_mul_of_nonneg_left hsum hcn
    have hfac2 : 0 <= c_den * x_den - c_num * (x_num + t_num) := by
      have : c_num * (2 * x_num) = 2 * c_num * x_num := by grind
      omega
    have hdiff : (c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num) -
        (c_den * x_den * x_den - c_den * x_num * x_den + c_num * x_num * x_num) =
        (x_num - t_num) * (c_den * x_den - c_num * (x_num + t_num)) := by grind
    have hnn := Int.mul_nonneg hxt hfac2
    omega
  · have h4c : c_den < 4 * c_num := by
      have h1 : 2 * c_num * x_num <= 2 * c_num * (2 * x_den) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : c_den * x_den < (4 * c_num) * x_den := by
        have : 2 * c_num * (2 * x_den) = (4 * c_num) * x_den := by grind
        omega
      by_cases hle : 4 * c_num <= c_den
      · have h3 : (4 * c_num) * x_den <= c_den * x_den :=
          Int.mul_le_mul_of_nonneg_right hle (by omega)
        omega
      · omega
    have hsq_nn : 0 <= (2 * c_num * t_num - c_den * x_den) * (2 * c_num * t_num - c_den * x_den) := by
      let v := 2 * c_num * t_num - c_den * x_den
      by_cases hv : 0 <= v
      · exact Int.mul_nonneg hv hv
      · have hnv : 0 <= -v := by omega
        have heq : v * v = (-v) * (-v) := by grind
        rw [heq]; exact Int.mul_nonneg hnv hnv
    have hterm_pos : 0 < c_den * x_den * x_den * (4 * c_num - c_den) := by
      have hcdx : 0 < c_den * x_den := Int.mul_pos hcd hxd
      have hcdx2 : 0 < c_den * x_den * x_den := Int.mul_pos hcdx hxd
      exact Int.mul_pos hcdx2 (by omega)
    have hcsq : (4 * c_num) * (c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num) =
        (2 * c_num * t_num - c_den * x_den) * (2 * c_num * t_num - c_den * x_den)
        + c_den * x_den * x_den * (4 * c_num - c_den) := by grind
    have hprod_pos : 0 < (4 * c_num) * (c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num) := by
      omega
    by_cases hqle : c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num <= 0
    · have hle_prod : (4 * c_num) * (c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num) <= 0 := by
        have : 0 <= (4 * c_num) * (-(c_den * x_den * x_den - c_den * t_num * x_den + c_num * t_num * t_num)) :=
          Int.mul_nonneg (by omega) (by omega)
        grind
      omega
    · omega
