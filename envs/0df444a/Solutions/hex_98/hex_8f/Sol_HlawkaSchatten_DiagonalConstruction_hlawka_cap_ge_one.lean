-- Prove2me | solution 1 for HlawkaSchatten.DiagonalConstruction.hlawka_cap_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T22:13:05.17441+00:00
-- url     : https://prove2.me/submissions/03ee4136-6477-4da6-9a2f-b3d9836e0dd0

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

private lemma ratio_den_pos {p t : ℝ} (hp : 1 < p) (ht : t ∈ Set.Icc (1 / 2) 2) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have h2 : 2 < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have h1 : |1 - t| ^ p ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.2], by linarith⟩) hp0.le
  have hB : cyclicB p t < 2 * cyclicA p t := by
    unfold cyclicB cyclicA
    calc
      _ < ((2 : ℝ) ^ p * (t ^ p + 2)) ^ (1 / p) := by
        apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
        nlinarith [show 0 < (2 : ℝ) ^ p * t ^ p by positivity]
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv (by norm_num) hp0.ne']
  linarith

private lemma ratio_le_constant {p t : ℝ} (hp : 1 < p) (ht : t ∈ Set.Icc (1 / 2) 2) :
    cyclicRatio p t ≤ cyclicConstant p := by
  have hp0 : 0 < p := by linarith
  have hA : Continuous (cyclicA p) :=
    ((continuous_id.rpow_const (fun _ => Or.inr hp0.le)).add continuous_const).rpow_const
      (fun _ => Or.inr (by positivity))
  have hB : Continuous (cyclicB p) :=
    ((continuous_const.mul ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ => Or.inr hp0.le))).add continuous_const).rpow_const (fun _ => Or.inr (by positivity))
  have hc : ContinuousOn (cyclicRatio p) (Set.Icc (1 / 2) 2) := by
    unfold cyclicRatio
    apply ContinuousOn.div
    · exact ((continuous_const.mul hA).sub
        (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
    · exact ((continuous_const.mul hA).sub (continuous_const.mul hB)).continuousOn
    · exact fun _ hx => (ratio_den_pos hp hx).ne'
  have hbound : BddAbove (cyclicRatio p '' Set.Icc (1 / 2) 2) :=
    (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact le_csSup hbound (Set.mem_image_of_mem _ ht)

private lemma cap_mono {q w K L : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w) (hw' : w < 1 / 2)
    (hK : 1 ≤ K) (hKL : K ≤ L) :
    w * (1 / K) ^ q + (1 - w) * (2 - 1 / K) ^ q ≤
    w * (1 / L) ^ q + (1 - w) * (2 - 1 / L) ^ q := by
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  have ha : StrictAntiOn (fun u : ℝ => w * u ^ q + (1 - w) * (2 - u) ^ q) (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hq0.le)) |>.add
        (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
          (fun _ => Or.inr hq0.le)))).continuousOn
    rw [interior_Icc]
    intro u hu
    have hu0 := hu.1
    have hu1 := hu.2
    have hd := (((hasDerivAt_id' u).rpow_const (Or.inr hq)).const_mul w).add
      ((((hasDerivAt_id' u).const_sub 2).rpow_const (Or.inr hq)).const_mul (1 - w))
    refine lt_of_eq_of_lt hd.deriv ?_
    have hb : 0 < 2 - u := by linarith
    have hm := Real.rpow_le_rpow hu0.le (show u ≤ 2 - u by linarith) (sub_nonneg.mpr hq)
    have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hm
      (show w < 1 - w by linarith) hw (show 0 < (2 - u) ^ (q - 1) by positivity)
    nlinarith [mul_lt_mul_of_pos_left hh hq0]
  have hu : 1 / K ≤ 1 := (div_le_iff₀ hK0).mpr (by linarith)
  have hv := one_div_le_one_div_of_le hK0 hKL
  exact ha.antitoneOn ⟨by positivity, hv.trans hu⟩ ⟨by positivity, hu⟩ hv

theorem solution (p : ℝ) (hp : Real.log 3 / Real.log (3 / 2) < p)
    (w0 : ℝ) (hw : 0 ≤ w0) (hw' : w0 < 1 / 2) :
    1 < cyclicConstant p ∧
    1 ≤ w0 * (1 / cyclicConstant p) ^ (p / (p - 1)) +
      (1 - w0) * (2 - 1 / cyclicConstant p) ^ (p / (p - 1)) := by
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hp1 : 1 < p := lt_trans ((lt_div_iff₀ hl).mpr (by
    rw [one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num))) hp
  have hp0 : 0 < p := by linarith
  have h3 : (3 : ℝ) ^ (1 / p) < 3 / 2 := by
    apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_rpow (by norm_num), one_div, ← div_eq_inv_mul, div_lt_iff₀ hp0, mul_comm]
    exact (div_lt_iff₀ hl).mp hp
  have hK : 1 < cyclicConstant p := by
    have ht : (1 : ℝ) ∈ Set.Icc (1 / 2) 2 := by norm_num
    apply lt_of_lt_of_le _ (ratio_le_constant hp1 ht)
    unfold cyclicRatio
    apply (lt_div_iff₀ (ratio_den_pos hp1 ht)).mpr
    have hA : cyclicA p 1 = (3 : ℝ) ^ (1 / p) := by
      unfold cyclicA
      rw [Real.one_rpow, show (1 : ℝ) + 2 = 3 by norm_num]
    have hB : cyclicB p 1 = 2 := by
      unfold cyclicB
      rw [sub_self, abs_zero, Real.zero_rpow hp0.ne', mul_zero, zero_add, one_div,
        Real.rpow_rpow_inv (by norm_num) hp0.ne']
    rw [hA, hB, show |(2 : ℝ) - 1| = 1 by norm_num]
    linarith
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
  refine ⟨hK, ?_⟩
  have hc := cap_mono hq hw hw' le_rfl hK.le
  rw [div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow] at hc
  linarith