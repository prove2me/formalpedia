-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_exp_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:52:25.350039+00:00
-- url     : https://prove2.me/submissions/c12d757b-0131-4b82-a511-b728242efacf

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_b4.hex_32.Thm_PriorAgnosticAgg_RegGen_weighted_quartic_band
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

namespace WExp

/-- `h_k(s) = exp(k s^{1/4})`. -/
noncomputable def hk (k s : ℝ) : ℝ := Real.exp (k * s ^ (1 / 4 : ℝ))

lemma hasDeriv (k : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (hk k) (Real.exp (k * s ^ (1 / 4 : ℝ)) * (k * ((1 / 4 : ℝ) * s ^ ((1 / 4 : ℝ) - 1)))) s := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl hs.ne')).const_mul k
  exact h1.exp

lemma rpow_quarter_pow {s : ℝ} (hs : 0 ≤ s) : (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num

lemma pow_rpow_quarter {a : ℝ} (ha : 0 ≤ a) : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

lemma deriv_eq (k : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (hk k) s = k / 4 * (Real.exp (k * s ^ (1 / 4 : ℝ)) / (s ^ (1 / 4 : ℝ)) ^ 3) := by
  rw [(hasDeriv k hs).deriv]
  set r := s ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs _
  have hsub : s ^ ((1 / 4 : ℝ) - 1) = r / s := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  have hs4 : s = r ^ 4 := (rpow_quarter_pow hs.le).symm
  rw [hsub]
  have : r / s = 1 / r ^ 3 := by rw [hs4]; field_simp
  rw [this]; field_simp

/-- Key one-variable comparison: for `0 < r₁ ≤ r₂ ≤ 1` and `0 < k ≤ 3`,
`e^{k r₂}/r₂³ ≤ e^{k r₁}/r₁³`. -/
lemma ratio_anti {k r₁ r₂ : ℝ} (hk0 : 0 < k) (hk3 : k ≤ 3) (h1 : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ 1) :
    Real.exp (k * r₂) / r₂ ^ 3 ≤ Real.exp (k * r₁) / r₁ ^ 3 := by
  have hr2 : 0 < r₂ := lt_of_lt_of_le h1 h12
  have hq : 0 < r₂ / r₁ := div_pos hr2 h1
  have hlog : 1 - (r₂ / r₁)⁻¹ ≤ Real.log (r₂ / r₁) := Real.one_sub_inv_le_log_of_pos hq
  have hinv : (r₂ / r₁)⁻¹ = r₁ / r₂ := by rw [inv_div]
  rw [hinv] at hlog
  have hd : r₂ - r₁ ≤ 1 - r₁ / r₂ := by
    have : 1 - r₁ / r₂ = (r₂ - r₁) / r₂ := by field_simp
    rw [this, le_div_iff₀ hr2]; nlinarith
  have hkd : k * (r₂ - r₁) ≤ 3 * Real.log (r₂ / r₁) := by nlinarith
  have hexp : Real.exp (k * (r₂ - r₁)) ≤ (r₂ / r₁) ^ 3 := by
    calc Real.exp (k * (r₂ - r₁)) ≤ Real.exp (3 * Real.log (r₂ / r₁)) := Real.exp_le_exp.2 hkd
      _ = (r₂ / r₁) ^ 3 := by
        rw [show (3:ℝ) * Real.log (r₂ / r₁) = Real.log ((r₂ / r₁) ^ 3) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by positivity)]
  have e : Real.exp (k * r₂) = Real.exp (k * r₁) * Real.exp (k * (r₂ - r₁)) := by
    rw [← Real.exp_add]; ring_nf
  rw [div_le_div_iff₀ (by positivity) (by positivity), e]
  have hE : 0 < Real.exp (k * r₁) := Real.exp_pos _
  have : Real.exp (k * (r₂ - r₁)) * r₁ ^ 3 ≤ r₂ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hexp (by positivity : (0:ℝ) ≤ r₁ ^ 3)
    rwa [div_pow, div_mul_cancel₀ _ (by positivity)] at this
  nlinarith [mul_le_mul_of_nonneg_left this hE.le]

lemma concave {k : ℝ} (hk0 : 0 < k) (hk3 : k ≤ 3) : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (hk k) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
  · unfold hk
    exact (Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1 / 4)))).continuousOn
  · rw [interior_Icc]
    intro s hs
    exact (hasDeriv k hs.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s₁ hs₁ s₂ hs₂ h12
    rw [deriv_eq k hs₁.1, deriv_eq k hs₂.1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ratio_anti hk0 hk3 (Real.rpow_pos_of_pos hs₁.1 _)
      (Real.rpow_le_rpow hs₁.1.le h12 (by norm_num))
    calc s₂ ^ (1 / 4 : ℝ) ≤ 1 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hs₂.1.le hs₂.2.le (by norm_num)
      _ = 1 := Real.one_rpow _

lemma wpos {w X Y : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hX : 0 < X) (hY : 0 < Y) :
    0 < w * X + (1 - w) * Y := by
  rcases lt_or_ge 0 w with h | h
  · have := mul_pos h hX
    nlinarith [mul_nonneg (sub_nonneg.2 hw1) hY.le]
  · have : w = 0 := le_antisymm h hw0
    subst this; simpa using hY

/-- Upper envelope: `E_{k,w} ≤ M_{4,w}` on `[0,1]²` for `0 < k ≤ 3`. -/
lemma exp_le_quartic {w k a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : 0 < k) (hk3 : k ≤ 3)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Real.log (w * Real.exp (k * a) + (1 - w) * Real.exp (k * b)) / k
      ≤ Real.sqrt (Real.sqrt (w * a ^ 4 + (1 - w) * b ^ 4)) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have ma : a ^ 4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, pow_le_one₀ a0 a1⟩
  have mb : b ^ 4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, pow_le_one₀ b0 b1⟩
  have hc := (concave hk0 hk3).2 ma mb hw0 (sub_nonneg.2 hw1) (by ring)
  simp only [smul_eq_mul, hk, pow_rpow_quarter a0, pow_rpow_quarter b0] at hc
  set Z := w * a ^ 4 + (1 - w) * b ^ 4 with hZ
  have Z0 : 0 ≤ Z := by
    have := mul_nonneg hw0 (by positivity : (0:ℝ) ≤ a ^ 4)
    have := mul_nonneg (sub_nonneg.2 hw1) (by positivity : (0:ℝ) ≤ b ^ 4); linarith
  have hsqrt : Real.sqrt (Real.sqrt Z) = Z ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Z0]; norm_num
  rw [hsqrt, div_le_iff₀ hk0]
  have hp := wpos hw0 hw1 (Real.exp_pos (k * a)) (Real.exp_pos (k * b))
  rw [Real.log_le_iff_le_exp hp]
  calc _ ≤ Real.exp (k * Z ^ (1 / 4 : ℝ)) := hc
    _ = _ := by ring_nf

/-- Lower envelope: `A_w ≤ E_{k,w}` for `k > 0` (Jensen). -/
lemma arith_le {w k a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : 0 < k) :
    w * a + (1 - w) * b ≤ Real.log (w * Real.exp (k * a) + (1 - w) * Real.exp (k * b)) / k := by
  have h := convexOn_exp.2 (Set.mem_univ (k * a)) (Set.mem_univ (k * b)) hw0 (sub_nonneg.2 hw1) (by ring)
  simp only [smul_eq_mul] at h
  have hp := wpos hw0 hw1 (Real.exp_pos (k * a)) (Real.exp_pos (k * b))
  rw [le_div_iff₀ hk0, mul_comm, Real.le_log_iff_exp_le hp]
  calc Real.exp (k * (w * a + (1 - w) * b)) = Real.exp (w * (k * a) + (1 - w) * (k * b)) := by ring_nf
    _ ≤ _ := h

lemma expw_neg {w k a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk : k ≠ 0) :
    1 - Real.log (w * Real.exp (k * (1 - a)) + (1 - w) * Real.exp (k * (1 - b))) / k
      = Real.log (w * Real.exp (-k * a) + (1 - w) * Real.exp (-k * b)) / (-k) := by
  have h : w * Real.exp (k * (1 - a)) + (1 - w) * Real.exp (k * (1 - b))
      = Real.exp k * (w * Real.exp (-k * a) + (1 - w) * Real.exp (-k * b)) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (Real.exp k) w, mul_comm (Real.exp k) (1 - w),
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hp := wpos hw0 hw1 (Real.exp_pos (-k * a)) (Real.exp_pos (-k * b))
  rw [h, Real.log_mul (Real.exp_pos k).ne' hp.ne', Real.log_exp]
  field_simp; ring

lemma measurable_expw (w k : ℝ) :
    Measurable (Function.uncurry fun x₁ x₂ : ℝ =>
      Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k) := by
  fun_prop

lemma pos_case {w k : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : 0 < k) (hk3 : k ≤ 3) :
    RegGen.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
      = ((1 / 4 : ℝ) : EReal) := by
  refine (RegGen_weighted_quartic_band.{u} w hw0 hw1).1 _ (measurable_expw w k) ?_
  intro x₁ h₁ x₂ h₂
  refine ⟨?_, exp_le_quartic hw0 hw1 hk0 hk3 h₁ h₂⟩
  have hA := arith_le (a := x₁) (b := x₂) hw0 hw1 hk0
  have hww : 0 ≤ w * (1 - w) := mul_nonneg hw0 (sub_nonneg.2 hw1)
  have hA' : 1 - (w * x₁ + (1 - w) * x₂) ≤ Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hww (sq_nonneg (x₁ - x₂))]
  linarith

end WExp

/-- **Weighted exponential means `E_{k,w}(x) = (1/k) log(w e^{k x₁} + (1-w) e^{k x₂})` are
general-minimax for every weight `w ∈ [0,1]` and every `0 < |k| ≤ 3`.** -/
theorem RegGen_weighted_exp_mean_aux (w k : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : k ≠ 0) (hk : |k| ≤ 3) :
    RegGen.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
      = ((1 / 4 : ℝ) : EReal) := by
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hk' : -k ≤ 3 := by rw [abs_of_neg hneg] at hk; linarith
    have h1 := WExp.pos_case.{u} hw0 hw1 (k := -k) (by linarith) hk'
    have h2 := (Reg_relabel_eq.{u}
      (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
      (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)).2
    have hfun : (fun x₁ x₂ : ℝ => 1 - Real.log (w * Real.exp (k * (1 - x₁)) + (1 - w) * Real.exp (k * (1 - x₂))) / k)
        = (fun x₁ x₂ => Real.log (w * Real.exp (-k * x₁) + (1 - w) * Real.exp (-k * x₂)) / (-k)) := by
      funext x₁ x₂; exact WExp.expw_neg hw0 hw1 hk0
    unfold RegGen at h1 ⊢
    rw [← h2]
    rw [hfun]; exact h1
  · have hk' : k ≤ 3 := by rw [abs_of_pos hpos] at hk; exact hk
    exact WExp.pos_case.{u} hw0 hw1 hpos hk'

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w k : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hk0 : k ≠ 0) (hk : |k| ≤ 3) :
    RegGen.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_exp_mean_aux.{u} w k hw0 hw1 hk0 hk
