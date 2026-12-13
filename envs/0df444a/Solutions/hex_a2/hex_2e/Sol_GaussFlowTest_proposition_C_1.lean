-- Prove2me | solution 1 for GaussFlowTest.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:14:55.296402+00:00
-- url     : https://prove2.me/submissions/1ccda2fe-e2f9-4a8a-9a8a-4869f54ce0f2

import Mathlib
import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

/- A binomial Chernoff bound with the actual finite threshold and a common
   exponent for the two errors. The equality case belongs to rejection. -/
open GaussFlowTest
namespace BlockTails

noncomputable def mass (M : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k)

lemma total (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1), mass M r k = 1 := by
  calc
    _ = (r + (1 - r)) ^ M := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ => by unfold mass; ring
    _ = 1 := by simp

lemma tilt (M : ℕ) (r τ t : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ k ∈ Finset.range (M + 1), mass M r k * Real.exp (t * (k - M * τ)) ≤
      Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  calc
    _ = (r * Real.exp t + (1 - r)) ^ M * Real.exp (-(M * (t * τ))) := by
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show t * ((k : ℝ) - M * τ) = k * t + -(M * (t * τ)) by ring,
        Real.exp_add, Real.exp_nat_mul, mul_pow]
      unfold mass
      ring
    _ ≤ Real.exp (r * (Real.exp t - 1)) ^ M * Real.exp (-(M * (t * τ))) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ M) (Real.exp_pos _).le
      · exact add_nonneg (by positivity) (sub_nonneg.mpr hr1)
      · linarith [Real.add_one_le_exp (r * (Real.exp t - 1))]
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma upper (M : ℕ) (hM : 0 < (M : ℝ)) (r τ t : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 ≤ t) :
    1 - thresholdAccept M τ r ≤ Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  unfold thresholdAccept
  nth_rw 1 [← total M r]
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum ?_) (tilt M r τ t hr hr1)
  intro k _
  have hm : 0 ≤ mass M r k := by unfold mass; have := sub_nonneg.mpr hr1; positivity
  split_ifs with hk
  · simpa only [mass, sub_self] using mul_nonneg hm (Real.exp_pos (t * (k - M * τ))).le
  · rw [sub_zero]
    apply le_mul_of_one_le_right hm
    apply Real.one_le_exp
    exact mul_nonneg ht (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hM).mp (not_lt.mp hk)))

lemma lower (M : ℕ) (hM : 0 < (M : ℝ)) (r τ t : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : t ≤ 0) :
    thresholdAccept M τ r ≤ Real.exp (M * (r * (Real.exp t - 1) - t * τ)) := by
  unfold thresholdAccept
  refine le_trans (Finset.sum_le_sum ?_) (tilt M r τ t hr hr1)
  intro k _
  have hm : 0 ≤ mass M r k := by unfold mass; have := sub_nonneg.mpr hr1; positivity
  split_ifs with hk
  · apply le_mul_of_one_le_right hm
    apply Real.one_le_exp
    exact mul_nonneg_of_nonpos_of_nonpos ht
      (sub_nonpos.mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hM).mp hk).le))
  · exact mul_nonneg hm (Real.exp_pos _).le

lemma neg_bound (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t^2 / 2 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h : 0 ≤ 1 - t + t^2 / 2 := by nlinarith [sq_nonneg (t-1)]
  nlinarith only [mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ht) h,
    sq_nonneg (t^2)]

lemma pos_bound (U L t : ℝ) (hu : 0 ≤ U) (hl : 0 ≤ L) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (he : 2 * L * t = L - U) :
    U * (Real.exp t - 1) ≤ U * t + L * t ^ 2 / 2 := by
  have h2 : 0 < 2 - t := by linarith
  apply (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_two_add_div_two_sub ht.le (by linarith)) 1) hu).trans
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z * t ^ 2) he, show 0 ≤ L * t ^ 3 by positivity]


lemma repeat_bound {r L δ : ℝ} (hL : 0 < L) (hr : L ≤ r) (hr1 : r ≤ 1)
    (hδ : 0 < δ) : (1 - r) ^ ⌈L⁻¹ * Real.log (1 / δ)⌉₊ ≤ δ := by
  let M := ⌈L⁻¹ * Real.log (1 / δ)⌉₊
  have hm : L⁻¹ * Real.log (1 / δ) ≤ (M : ℝ) := Nat.le_ceil _
  rw [inv_mul_le_iff₀ hL, one_div, Real.log_inv] at hm
  calc
    _ ≤ Real.exp (-r) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-r)]) M
    _ = Real.exp (M * -r) := (Real.exp_nat_mul _ _).symm
    _ ≤ δ := by
      rw [← Real.le_log_iff_exp_le hδ]
      nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) M)]

lemma midpoint (U L δ : ℝ) (hu : 0 ≤ U) (hul : U < L) (hl : L ≤ 1)
    (hd : 0 < δ) (hd1 : δ < 1) :
    (∀ r : ℝ, 0 ≤ r → r ≤ U →
      1 - thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) ∧
    (∀ r : ℝ, L ≤ r → r ≤ 1 →
      thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) := by
  let M := ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊
  let t := (L - U) / (2 * L)
  have hL := lt_of_le_of_lt hu hul
  have hgap := sub_pos.mpr hul
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hM : 0 < (M : ℝ) := by
    have : 0 < M := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr (by linarith)
  have he : 2 * L * t = L - U := by unfold t; field_simp
  have finish (z : ℝ) (hz : z ≤ -(L * t^2 / 2)) : Real.exp (M * z) ≤ δ / 2 := by
    rw [← Real.le_log_iff_exp_le (by positivity : 0 < δ / 2),
      show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv]
    refine (mul_le_mul_of_nonneg_left hz hM.le).trans ?_
    rw [mul_neg, neg_le_neg_iff]
    have hceil : 8 * L / (L - U) ^ 2 * Real.log (2 / δ) ≤ (M : ℝ) := Nat.le_ceil _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hceil
      (show 0 ≤ L * t ^ 2 / 2 by positivity))
    unfold t
    field_simp
    norm_num
  constructor
  · intro r hr hrU
    refine (upper M hM r ((L + U) / 2) t hr (by linarith) ht.le).trans (finish _ ?_)
    have hrt := mul_le_mul_of_nonneg_right hrU (sub_nonneg.mpr (Real.one_le_exp ht.le))
    nlinarith only [hrt.trans (pos_bound U L t hu hL.le ht ht' he),
      congrArg (fun z : ℝ => z * t) he]
  · intro r hr hr1
    refine (lower M hM r ((L + U) / 2) (-t) (by linarith) hr1 (by linarith)).trans (finish _ ?_)
    have hrt := mul_le_mul_of_nonpos_right hr
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
    have haux := mul_le_mul_of_nonneg_left (neg_bound t ht.le) hL.le
    nlinarith only [hrt, haux, congrArg (fun z : ℝ => z * t) he]
end BlockTails

theorem solution :
    (∀ L δ : ℝ, 0 < L → L ≤ 1 → 0 < δ → δ < 1 →
      (1 - (0 : ℝ)) ^ ⌈L⁻¹ * Real.log (1 / δ)⌉₊ = 1 ∧
        ∀ r : ℝ, L ≤ r → r ≤ 1 → (1 - r) ^ ⌈L⁻¹ * Real.log (1 / δ)⌉₊ ≤ δ) ∧
    (∀ U L δ : ℝ, 0 ≤ U → U < L → L ≤ 1 → 0 < δ → δ < 1 →
      (∀ r : ℝ, 0 ≤ r → r ≤ U →
        1 - thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) ∧
      (∀ r : ℝ, L ≤ r → r ≤ 1 →
        thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2)) := by
  refine ⟨?_, BlockTails.midpoint⟩
  intro L δ hL _ hd _
  exact ⟨by simp, fun _ hr hr1 => BlockTails.repeat_bound hL hr hr1 hd⟩
