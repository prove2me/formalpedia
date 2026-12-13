-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractionHConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:46:30.129781+00:00
-- url     : https://prove2.me/submissions/0b64fb74-4e09-4e35-9796-ca5f24577254

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 400000

private theorem hReverseZero (V : ℝ → ℝ) (p b x : ℝ) (hx : x < b)
    (hV : ∀ t < 0, V t = 0) :
    (∫ s in b..x, Real.exp (p*s)*V (x-s)) = 0 := by
  rw [intervalIntegral.integral_symm,neg_eq_zero,intervalIntegral.integral_of_le hx.le]
  have hE : ∀ s ∈ Ioc x b, Real.exp (p*s)*V (x-s) = 0 := by
    intro s hs
    rw [hV _ (sub_neg.mpr hs.1),mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hE,integral_zero]

theorem solution (V : ℝ → ℝ) (Vn : ℕ → ℝ → ℝ) (p : ℝ) (pn : ℕ → ℝ) (δ b x : ℝ)
    (hp : Tendsto pn atTop (𝓝 p))
    (hV0 : ∀ y < 0, V y = 0) (hVn0 : ∀ n y, y < 0 → Vn n y = 0)
    (hVC : ContinuousOn V (Ici 0)) (hVCn : ∀ n, ContinuousOn (Vn n) (Ici 0))
    (hVu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Vn V atTop (Icc a c)) :
    Tendsto (fun n => h (Vn n) δ b (pn n) x) atTop (𝓝 (h V δ b p x)) := by
  have hE := (hp.mul_const x).rexp
  by_cases hxb : x < b
  · simpa only [h,hReverseZero V p b x hxb hV0,hReverseZero (Vn _) _ b x hxb (hVn0 _),
      mul_zero,add_zero] using hE
  have hbx := le_of_not_gt hxb
  let K := x-b
  have hK : 0 ≤ K := sub_nonneg.mpr hbx
  have hU := hVu 0 K le_rfl hK
  have hF := Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one
  have hP := Metric.tendsto_nhds.mp hp 1 zero_lt_one
  let M := max |b| |x|
  have hM : 0 ≤ M := (abs_nonneg b).trans (le_max_left _ _)
  let B (s : ℝ) := Real.exp ((|p|+1)*M)*(‖V (x-s)‖+1)
  have hT : Tendsto (fun n => ∫ s in b..x, Real.exp (pn n*s)*Vn n (x-s))
      atTop (𝓝 (∫ s in b..x, Real.exp (p*s)*V (x-s))) := by
    have hc (F : ℝ → ℝ) (hF : ContinuousOn F (Ici 0)) :
        ContinuousOn (fun s => F (x-s)) (uIcc b x) :=
      hF.comp (continuous_const.sub continuous_id).continuousOn (fun s hs => by
        rw [uIcc_of_le hbx] at hs
        exact sub_nonneg.mpr hs.2)
    have hi (n : ℕ) : IntervalIntegrable (fun s => Real.exp (pn n*s)*Vn n (x-s)) volume b x :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hc _ (hVCn n)) |>.intervalIntegrable
    have hBi : IntervalIntegrable B volume b x :=
      (continuousOn_const.mul ((hc V hVC).norm.add continuousOn_const)).intervalIntegrable
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun n => (hi n).def'.aestronglyMeasurable
    · filter_upwards [hF,hP] with n hFn hPn
      refine Eventually.of_forall fun s hs => ?_
      have hs' : s ∈ Icc b x := by rw [← uIcc_of_le hbx]; exact uIoc_subset_uIcc hs
      have hy : x-s ∈ Icc 0 K := ⟨sub_nonneg.mpr hs'.2,by dsimp [K]; linarith [hs'.1]⟩
      have hFn' : ‖Vn n (x-s)‖ ≤ ‖V (x-s)‖+1 := (norm_le_norm_sub_add _ _).trans (by
        rw [add_comm (‖V (x-s)‖)]
        apply add_le_add_left
        simpa only [dist_eq_norm,norm_sub_rev] using (hFn (x-s) hy).le)
      have hPn' : |pn n| ≤ |p|+1 := by
        rw [Real.dist_eq] at hPn
        have HH := abs_add_le (pn n-p) p
        rw [sub_add_cancel] at HH
        linarith
      have hsM : |s| ≤ M := by
        apply abs_le.mpr
        constructor
        · have hm : |b| ≤ M := le_max_left _ _
          linarith [neg_le_abs b,hs'.1]
        · exact hs'.2.trans ((le_abs_self x).trans (le_max_right _ _))
      have hExp : Real.exp (pn n*s) ≤ Real.exp ((|p|+1)*M) := by
        apply Real.exp_le_exp.mpr
        calc
          pn n*s ≤ |pn n*s| := le_abs_self _
          _ = |pn n| * |s| := abs_mul _ _
          _ ≤ (|p|+1)*M := mul_le_mul hPn' hsM (abs_nonneg _) (by positivity)
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul hExp hFn' (norm_nonneg _) (Real.exp_pos _).le
    · exact hBi
    · refine Eventually.of_forall fun s hs => ?_
      have hs' : s ∈ Icc b x := by rw [← uIcc_of_le hbx]; exact uIoc_subset_uIcc hs
      have hy : x-s ∈ Icc 0 K := ⟨sub_nonneg.mpr hs'.2,by dsimp [K]; linarith [hs'.1]⟩
      exact (hp.mul_const s).rexp.mul (hU.tendsto_at hy)
  simpa only [h] using hE.add ((hp.const_mul δ).mul hT)
