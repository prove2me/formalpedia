-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P49.epsilon_affineEnvelope_convex
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:05:06.729567+00:00
-- url     : https://prove2.me/submissions/8aec9183-3547-436d-b84f-cf9ea9811d62

import Definitions.hex_1b.hex_34.Def_QAlgorithms_Papers_Independent_Information100_P49
open QAlgorithms.Papers.Independent.Information100.P49
open scoped BigOperators

lemma e38_thermal_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt thermalEntropy (Real.log (v + 1) - Real.log v) v := by
  unfold thermalEntropy
  have h1 : HasDerivAt (fun v : ℝ => (v + 1) * Real.log (v + 1))
      (1 * Real.log (v + 1) + (v + 1) * ((v + 1)⁻¹)) v := by
    have := ((hasDerivAt_id v).add_const 1).mul (((hasDerivAt_id v).add_const 1).log (by positivity))
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun v : ℝ => v * Real.log v)
      (1 * Real.log v + v * v⁻¹) v := by
    have := (hasDerivAt_id v).mul ((hasDerivAt_id v).log hv.ne')
    exact this.congr_deriv (by simp)
  have := h1.sub h2
  refine this.congr_deriv ?_
  have : (v+1)⁻¹ * (v+1) = 1 := inv_mul_cancel₀ (by positivity)
  have h' : v⁻¹ * v = 1 := inv_mul_cancel₀ hv.ne'
  nlinarith

lemma e38_thermal_cont : Continuous thermalEntropy := by
  unfold thermalEntropy
  have h1 := Real.continuous_mul_log
  have : Continuous (fun v : ℝ => (v + 1) * Real.log (v + 1)) := h1.comp (continuous_id.add continuous_const)
  exact this.sub h1

lemma e38_log_lb {v : ℝ} (hv : 0 < v) :
    1 / (v + 1 / 2) ≤ Real.log (v + 1) - Real.log v := by
  set x : ℝ := 1 / (2 * v + 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have habs : |x| < 1 := by rw [abs_of_pos hx0]; exact hx1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have e1 : 1 + x = (2*v+2) / (2*v+1) := by rw [hx]; field_simp; ring
  have e2 : 1 - x = (2*v) / (2*v+1) := by rw [hx]; field_simp; ring
  have : Real.log (1 + x) - Real.log (1 - x) = Real.log (v+1) - Real.log v := by
    rw [← Real.log_div (by positivity) (by rw [e2]; positivity), e1, e2]
    rw [div_div_div_cancel_right₀ (by positivity)]
    rw [show 2*v+2 = 2*(v+1) by ring, show 2*v = 2*v by rfl, mul_div_mul_left _ _ (two_ne_zero)]
    exact Real.log_div (by positivity) hv.ne'
  rw [← this]
  simp at h0
  have : 1 / (v + 1/2) = 2 * x := by rw [hx]; field_simp
  linarith

noncomputable def e38S (C k t : ℝ) : ℝ := C + k * (t + 1 / t)
noncomputable def e38S1 (k t : ℝ) : ℝ := k * (1 - 1 / t ^ 2)
noncomputable def e38R (C k t : ℝ) : ℝ := Real.sqrt (e38S C k t)
noncomputable def e38phi (C k t : ℝ) : ℝ := symplecticEntropy (e38R C k t)
noncomputable def e38D (C k t : ℝ) : ℝ :=
  (Real.log ((e38R C k t - 1) / 2 + 1) - Real.log ((e38R C k t - 1) / 2)) *
    (e38S1 k t / (2 * e38R C k t) / 2)

lemma e38_S_deriv (C k : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (e38S C k) (e38S1 k t) t := by
  unfold e38S e38S1
  have h := ((hasDerivAt_id t).add (hasDerivAt_inv ht.ne')).const_mul k |>.const_add C
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [one_div]; simp; left; ring
  · exact Filter.Eventually.of_forall (fun x => by simp [one_div])

lemma e38_S1_deriv (k : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (e38S1 k) (2 * k / t ^ 3) t := by
  unfold e38S1
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 := ((h1.inv (by positivity))).const_mul k
  have h3 := (h2.const_sub k)
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq ?_
  · field_simp
  · exact Filter.Eventually.of_forall (fun x => by simp [one_div]; ring)

lemma e38_R_deriv (C k : ℝ) {t : ℝ} (ht : 0 < t) (hS : 0 < e38S C k t) :
    HasDerivAt (e38R C k) (e38S1 k t / (2 * e38R C k t)) t := by
  unfold e38R
  exact ((e38_S_deriv C k ht).sqrt hS.ne')

lemma e38_phi_deriv (C k : ℝ) {t : ℝ} (ht : 0 < t) (hS : 1 < e38S C k t) :
    HasDerivAt (e38phi C k) (e38D C k t) t := by
  have hS0 : 0 < e38S C k t := by linarith
  have hR := e38_R_deriv C k ht hS0
  have hR1 : 1 < e38R C k t := by
    unfold e38R; rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hS
  have hv : 0 < (e38R C k t - 1) / 2 := by linarith
  have h1 := (e38_thermal_deriv hv).comp t (((hR.sub_const 1).div_const 2))
  unfold e38phi symplecticEntropy e38D
  refine h1.congr_deriv ?_
  ring

lemma e38_key (Lg R S1 S2 : ℝ) (hR : 1 < R) (hLg : 2 / R ≤ Lg)
    (hineq : S1 ^ 2 * (2 * R ^ 2 - 1) ≤ 2 * S2 * R ^ 2 * (R ^ 2 - 1)) :
    0 ≤ (S1 / (2 * R) / 2 * (1 / ((R - 1) / 2 + 1) - 1 / ((R - 1) / 2))) * (S1 / (2 * R) / 2)
      + Lg * ((S2 * (2 * R) - S1 * (2 * (S1 / (2 * R)))) / (2 * R) ^ 2 / 2) := by
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have e1 : (S1 / (2 * R) / 2 * (1 / ((R - 1) / 2 + 1) - 1 / ((R - 1) / 2))) * (S1 / (2 * R) / 2)
      = - S1 ^ 2 / (4 * R ^ 2 * (R ^ 2 - 1)) := by
    have : R - 1 ≠ 0 := by linarith
    have : R + 1 ≠ 0 := by linarith
    have : 1 + R ≠ 0 := by linarith
    have a1 : 1 / ((R - 1) / 2 + 1) = 2 / (R + 1) := by rw [show (R - 1) / 2 + 1 = (R + 1) / 2 by ring]; field_simp
    have a2 : 1 / ((R - 1) / 2) = 2 / (R - 1) := by field_simp
    rw [a1, a2]
    field_simp
    ring
  have e2 : (S2 * (2 * R) - S1 * (2 * (S1 / (2 * R)))) / (2 * R) ^ 2 / 2
      = (2 * R ^ 2 * S2 - S1 ^ 2) / (8 * R ^ 3) := by
    field_simp
    ring
  rw [e1, e2]
  have hpos : 0 ≤ 2 * R ^ 2 * S2 - S1 ^ 2 := by nlinarith [sq_nonneg S1, sq_nonneg R]
  have hLg' : 2 / R * ((2 * R ^ 2 * S2 - S1 ^ 2) / (8 * R ^ 3)) ≤ Lg * ((2 * R ^ 2 * S2 - S1 ^ 2) / (8 * R ^ 3)) :=
    mul_le_mul_of_nonneg_right hLg (by positivity)
  have : S1 ^ 2 / (4 * R ^ 2 * (R ^ 2 - 1)) ≤ 2 / R * ((2 * R ^ 2 * S2 - S1 ^ 2) / (8 * R ^ 3)) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 2 / R * ((2 * R ^ 2 * S2 - S1 ^ 2) / (8 * R ^ 3)) * (4 * R ^ 2 * (R ^ 2 - 1))
        = (2 * R ^ 2 * S2 - S1 ^ 2) * (R ^ 2 - 1) / R ^ 2 := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [hineq]
  have e3 : -S1 ^ 2 / (4 * R ^ 2 * (R ^ 2 - 1)) = - (S1 ^ 2 / (4 * R ^ 2 * (R ^ 2 - 1))) := by ring
  rw [e3]
  linarith

lemma e38_S_lb {C k t : ℝ} (hC : 0 < C) (hk : 0 < k) (ht : 0 < t) :
    k * (1 + t ^ 2) / t ≤ e38S C k t := by
  unfold e38S
  have : k * (1 + t ^ 2) / t = k * (t + 1 / t) := by field_simp; ring
  rw [this]; linarith

lemma e38_S_lb1 {C k t : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) (ht : 0 < t) :
    k * (1 - t) ^ 2 / t ≤ e38S C k t - 1 := by
  unfold e38S
  have : k * (1 - t) ^ 2 / t = k * (t + 1 / t) - 2 * k := by field_simp; ring
  rw [this]; linarith

lemma e38_ineq {C k t : ℝ} (hC : 0 < C) (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k)
    (ht0 : 0 < t) (ht1 : t < 1) :
    e38S1 k t ^ 2 * (2 * e38S C k t - 1) ≤
      2 * (2 * k / t ^ 3) * e38S C k t * (e38S C k t - 1) := by
  have hA := e38_S_lb hC hk ht0
  have hB := e38_S_lb1 hk hS1 ht0
  set S := e38S C k t with hSdef
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hA
  have hS1p : 0 < S - 1 := lt_of_lt_of_le (by positivity) hB
  have hsq : e38S1 k t ^ 2 = k ^ 2 * (1 - t ^ 2) ^ 2 / t ^ 4 := by
    unfold e38S1; field_simp; ring
  have h1 : e38S1 k t ^ 2 ≤ k * (1 - t ^ 2) / t ^ 3 * S := by
    rw [hsq]
    have : k * (1 - t ^ 2) / t ^ 3 * (k * (1 + t ^ 2) / t) = k ^ 2 * (1 - t ^ 2) * (1 + t ^ 2) / t ^ 4 := by
      field_simp
    calc k ^ 2 * (1 - t ^ 2) ^ 2 / t ^ 4 ≤ k ^ 2 * (1 - t ^ 2) * (1 + t ^ 2) / t ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 ≤ 1 - t ^ 2 := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg k) this, sq_nonneg t, mul_nonneg (mul_nonneg (sq_nonneg k) this) (sq_nonneg t)]
      _ = k * (1 - t ^ 2) / t ^ 3 * (k * (1 + t ^ 2) / t) := this.symm
      _ ≤ k * (1 - t ^ 2) / t ^ 3 * S := by
          apply mul_le_mul_of_nonneg_left hA
          have : 0 ≤ 1 - t ^ 2 := by nlinarith
          positivity
  have h2 : e38S1 k t ^ 2 ≤ k * (1 + t) ^ 2 / t ^ 3 * (S - 1) := by
    rw [hsq]
    have : k * (1 + t) ^ 2 / t ^ 3 * (k * (1 - t) ^ 2 / t) = k ^ 2 * (1 - t ^ 2) ^ 2 / t ^ 4 := by
      field_simp; ring
    calc k ^ 2 * (1 - t ^ 2) ^ 2 / t ^ 4 = k * (1 + t) ^ 2 / t ^ 3 * (k * (1 - t) ^ 2 / t) := this.symm
      _ ≤ k * (1 + t) ^ 2 / t ^ 3 * (S - 1) := mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 hS1p.le
  have h4 := mul_le_mul_of_nonneg_right h2 hSp.le
  have e : e38S1 k t ^ 2 * (2 * S - 1) = e38S1 k t ^ 2 * (S - 1) + e38S1 k t ^ 2 * S := by ring
  rw [e]
  have h5 : k * (1 - t ^ 2) / t ^ 3 * S * (S - 1) + k * (1 + t) ^ 2 / t ^ 3 * (S - 1) * S
      = k / t ^ 3 * (2 + 2 * t) * (S * (S - 1)) := by field_simp; ring
  have h6 : k / t ^ 3 * (2 + 2 * t) * (S * (S - 1)) ≤ 2 * (2 * k / t ^ 3) * S * (S - 1) := by
    have : 2 * (2 * k / t ^ 3) * S * (S - 1) = k / t ^ 3 * 4 * (S * (S - 1)) := by field_simp; ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : 0 ≤ k / t ^ 3 := by positivity
    nlinarith
  linarith

lemma e38_S_gt1 {C k t : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) (ht0 : 0 < t) (ht1 : t < 1) :
    1 < e38S C k t := by
  have := e38_S_lb1 hk hS1 ht0
  have : 0 < k * (1 - t) ^ 2 / t := by
    have : 0 < 1 - t := by linarith
    positivity
  linarith

lemma e38_D_deriv {C k t : ℝ} (hC : 0 < C) (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ E, 0 ≤ E ∧ HasDerivAt (e38D C k) E t := by
  have hS := e38_S_gt1 hk hS1 ht0 ht1
  have hS0 : 0 < e38S C k t := by linarith
  have hR := e38_R_deriv C k ht0 hS0
  have hR1 : 1 < e38R C k t := by
    unfold e38R; rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hS
  have hv : 0 < (e38R C k t - 1) / 2 := by linarith
  have hv' := (hR.sub_const 1).div_const 2
  have hl1 := (hv'.add_const 1).log (by linarith)
  have hl2 := hv'.log hv.ne'
  have hLg := hl1.sub hl2
  have hW := ((e38_S1_deriv k ht0).div (hR.const_mul 2) (by positivity)).div_const 2
  have hD := hLg.mul hW
  have hD' : HasDerivAt (e38D C k)
      ((e38S1 k t / (2 * e38R C k t) / 2 * (1 / ((e38R C k t - 1) / 2 + 1) - 1 / ((e38R C k t - 1) / 2)))
        * (e38S1 k t / (2 * e38R C k t) / 2)
      + (Real.log ((e38R C k t - 1) / 2 + 1) - Real.log ((e38R C k t - 1) / 2)) *
        ((2 * k / t ^ 3 * (2 * e38R C k t) - e38S1 k t * (2 * (e38S1 k t / (2 * e38R C k t)))) /
          (2 * e38R C k t) ^ 2 / 2)) t := by
    have h2 : e38D C k = (((fun y => Real.log ((e38R C k y - 1) / 2 + 1)) - fun y => Real.log ((e38R C k y - 1) / 2)) * fun x =>
      (e38S1 k / fun y => 2 * e38R C k y) x / 2) := by
      ext x; simp [e38D, Pi.div_apply]
    rw [h2]
    refine hD.congr_deriv ?_
    simp only [Pi.div_apply, Pi.sub_apply]
    ring
  refine ⟨_, ?_, hD'⟩
  have hkey := e38_key (Real.log ((e38R C k t - 1) / 2 + 1) - Real.log ((e38R C k t - 1) / 2))
    (e38R C k t) (e38S1 k t) (2 * k / t ^ 3) hR1 ?_ ?_
  · exact hkey
  · have := e38_log_lb hv
    have e : (e38R C k t - 1) / 2 + 1 / 2 = e38R C k t / 2 := by ring
    rw [e] at this
    convert this using 1
    field_simp
  · have hsq : e38R C k t ^ 2 = e38S C k t := by
      unfold e38R; exact Real.sq_sqrt hS0.le
    rw [hsq]
    exact e38_ineq hC hk hS1 ht0 ht1

lemma e38_phi_cont (C k : ℝ) : ContinuousOn (e38phi C k) (Set.Ioi 0) := by
  unfold e38phi symplecticEntropy e38R e38S
  have h : ContinuousOn (fun t : ℝ => Real.sqrt (C + k * (t + 1 / t))) (Set.Ioi 0) := by
    apply Real.continuous_sqrt.comp_continuousOn
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.add continuousOn_id
    exact continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)
  exact e38_thermal_cont.comp_continuousOn ((h.sub continuousOn_const).div_const 2)

lemma e38_phi_hasDeriv {C k t : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k)
    (ht0 : 0 < t) (ht1 : t < 1) : HasDerivAt (e38phi C k) (e38D C k t) t :=
  e38_phi_deriv C k ht0 (e38_S_gt1 hk hS1 ht0 ht1)

lemma e38_D_nonpos {C k t : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k)
    (ht0 : 0 < t) (ht1 : t < 1) : e38D C k t ≤ 0 := by
  have hS := e38_S_gt1 hk hS1 ht0 ht1
  have hR1 : 1 < e38R C k t := by
    unfold e38R; rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hS
  have hv : 0 < (e38R C k t - 1) / 2 := by linarith
  have hL : 0 ≤ Real.log ((e38R C k t - 1) / 2 + 1) - Real.log ((e38R C k t - 1) / 2) := by
    have := Real.log_le_log hv (show (e38R C k t - 1) / 2 ≤ (e38R C k t - 1) / 2 + 1 by linarith)
    linarith
  have hS1n : e38S1 k t ≤ 0 := by
    unfold e38S1
    have : 1 ≤ 1 / t ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  unfold e38D
  apply mul_nonpos_of_nonneg_of_nonpos hL
  have : 0 < e38R C k t := by linarith
  have : e38S1 k t / (2 * e38R C k t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hS1n (by positivity)
  linarith

lemma e38_convex {C k : ℝ} (hC : 0 < C) (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) :
    ConvexOn ℝ (Set.Ioc 0 1) (e38phi C k) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioc 0 1)
  · exact (e38_phi_cont C k).mono (fun x hx => hx.1)
  · rw [interior_Ioc]
    intro t ht
    exact (e38_phi_hasDeriv hk hS1 ht.1 ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    have hev : deriv (e38phi C k) =ᶠ[nhds t] e38D C k := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact (e38_phi_hasDeriv hk hS1 hx.1 hx.2).deriv
    obtain ⟨E, _, hE⟩ := e38_D_deriv hC hk hS1 ht.1 ht.2
    exact (hE.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    have hev : deriv (e38phi C k) =ᶠ[nhds t] e38D C k := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact (e38_phi_hasDeriv hk hS1 hx.1 hx.2).deriv
    obtain ⟨E, hE0, hE⟩ := e38_D_deriv hC hk hS1 ht.1 ht.2
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [hev.deriv_eq, hE.deriv]
    exact hE0

lemma e38_anti {C k : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) :
    AntitoneOn (e38phi C k) (Set.Ioc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
  · exact (e38_phi_cont C k).mono (fun x hx => hx.1)
  · rw [interior_Ioc]
    intro t ht
    exact (e38_phi_hasDeriv hk hS1 ht.1 ht.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro t ht
    rw [(e38_phi_hasDeriv hk hS1 ht.1 ht.2).deriv]
    exact e38_D_nonpos hk hS1 ht.1 ht.2

noncomputable def e38C (c : CanonicalParameters) : ℝ := |c.tau| ^ 2 + c.y ^ 2
noncomputable def e38K (c : CanonicalParameters) : ℝ := |c.tau| * c.y

lemma e38_hC (c : CanonicalParameters) : 0 < e38C c := by
  unfold e38C; have := c.y_pos; positivity
lemma e38_hk (c : CanonicalParameters) : 0 < e38K c := by
  unfold e38K
  have := abs_pos.2 c.tau_ne_zero
  have := c.y_pos; positivity
lemma e38_hS (c : CanonicalParameters) : 1 ≤ e38C c + 2 * e38K c := by
  unfold e38C e38K
  have h1 : 1 ≤ |c.tau| + c.y := by
    have := c.cp
    have h2 : |c.tau| + |1 - c.tau| ≥ |c.tau + (1 - c.tau)| := abs_add_le _ _
    simp at h2
    linarith
  nlinarith [sq_nonneg (|c.tau| + c.y)]

lemma e38_out1 (c : CanonicalParameters) {q : ℝ} (hq : 0 < q) :
    outputEntropy c q (1 / q) = e38phi (e38C c) (e38K c) (c.xi * q) := by
  have hx := c.xi_pos
  unfold outputEntropy e38phi e38R e38S e38C e38K
  congr 3
  field_simp
  ring

lemma e38_out2 (c : CanonicalParameters) {q : ℝ} (hq : 0 < q) :
    outputEntropy c (1 / q) q = e38phi (e38C c) (e38K c) (q / c.xi) := by
  have hx := c.xi_pos
  unfold outputEntropy e38phi e38R e38S e38C e38K
  congr 3
  field_simp
  ring

lemma e38_symm (C k : ℝ) {t : ℝ} (ht : 0 < t) : e38phi C k (1 / t) = e38phi C k t := by
  unfold e38phi e38R e38S
  congr 3
  simp only [one_div, inv_inv]
  ring

lemma e38_phi_one (c : CanonicalParameters) :
    e38phi (e38C c) (e38K c) 1 = symplecticEntropy (|c.tau| + c.y) := by
  unfold e38phi e38R e38S e38C e38K
  congr 1
  have : |c.tau| ^ 2 + c.y ^ 2 + |c.tau| * c.y * (1 + 1 / 1) = (|c.tau| + c.y) ^ 2 := by ring
  rw [this]
  exact Real.sqrt_sq (by have := abs_nonneg c.tau; have := c.y_pos; linarith)

noncomputable def e38Psi (C k t : ℝ) : ℝ := e38phi C k (min t 1)

lemma e38_Psi_anti {C k : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) :
    AntitoneOn (e38Psi C k) (Set.Ioi 0) := by
  intro s hs t ht hst
  unfold e38Psi
  apply e38_anti hk hS1
  · exact ⟨lt_min hs zero_lt_one, min_le_right _ _⟩
  · exact ⟨lt_min ht zero_lt_one, min_le_right _ _⟩
  · exact min_le_min hst le_rfl

lemma e38_Psi_ge {C k : ℝ} (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) {t : ℝ} (ht : 0 < t) :
    e38phi C k 1 ≤ e38Psi C k t := by
  unfold e38Psi
  apply e38_anti hk hS1
  · exact ⟨lt_min ht zero_lt_one, min_le_right _ _⟩
  · exact ⟨zero_lt_one, le_rfl⟩
  · exact min_le_right _ _

lemma e38_Psi_convex {C k : ℝ} (hC : 0 < C) (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k) :
    ConvexOn ℝ (Set.Ioi 0) (e38Psi C k) := by
  have hconc : ConcaveOn ℝ (Set.Ioi (0:ℝ)) (fun t : ℝ => min t 1) :=
    (concaveOn_id (convex_Ioi 0)).inf (concaveOn_const 1 (convex_Ioi 0))
  have himg : (fun t : ℝ => min t 1) '' Set.Ioi 0 = Set.Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨lt_min ht zero_lt_one, min_le_right _ _⟩
    · intro hx
      exact ⟨x, hx.1, min_eq_left hx.2⟩
  have h1 : ConvexOn ℝ ((fun t : ℝ => min t 1) '' Set.Ioi 0) (e38phi C k) := by
    rw [himg]; exact e38_convex hC hk hS1
  have h2 : AntitoneOn (e38phi C k) ((fun t : ℝ => min t 1) '' Set.Ioi 0) := by
    rw [himg]; exact e38_anti hk hS1
  exact h1.comp_concaveOn hconc h2

lemma e38_eps (c : CanonicalParameters) {z w : ℝ} (h : (z, w) ∈ momentDomain) :
    momentEntropy c z w = e38Psi (e38C c) (e38K c) (c.xi * z) +
      e38Psi (e38C c) (e38K c) (w / c.xi) - e38phi (e38C c) (e38K c) 1 := by
  obtain ⟨hz, hw, hzw⟩ := h
  have hx := c.xi_pos
  have hx1 := c.xi_le_one
  set φ := e38phi (e38C c) (e38K c) with hφ
  have hs : 0 < selectedSqueezing c z w := by
    unfold selectedSqueezing
    exact lt_min hz (lt_max_of_lt_right (by positivity))
  unfold momentEntropy
  rw [e38_out1 c hs]
  unfold e38Psi
  have h1w : 1 / w ≤ z := by rw [div_le_iff₀ hw]; linarith
  rcases le_or_gt w c.xi with hwx | hwx
  · have hmax : max (1 / w) (1 / c.xi) = 1 / w :=
      max_eq_left (one_div_le_one_div_of_le hw hwx)
    have hsel : selectedSqueezing c z w = 1 / w := by
      unfold selectedSqueezing; rw [hmax]; exact min_eq_right h1w
    rw [hsel]
    have e1 : min (c.xi * z) 1 = 1 := by
      apply min_eq_right
      have : 1 / c.xi ≤ z := le_trans (one_div_le_one_div_of_le hw hwx) h1w
      rw [div_le_iff₀ hx] at this; linarith
    have e2 : min (w / c.xi) 1 = w / c.xi := min_eq_left (by rw [div_le_one hx]; exact hwx)
    rw [e1, e2]
    have : c.xi * (1 / w) = 1 / (w / c.xi) := by field_simp
    rw [this, e38_symm _ _ (by positivity)]
    ring
  · have hmax : max (1 / w) (1 / c.xi) = 1 / c.xi :=
      max_eq_right (one_div_le_one_div_of_le hx hwx.le)
    have e2 : min (w / c.xi) 1 = 1 := by
      apply min_eq_right; rw [le_div_iff₀ hx]; linarith
    have hsel : selectedSqueezing c z w = min z (1 / c.xi) := by
      unfold selectedSqueezing; rw [hmax]
    rw [hsel, e2]
    rcases le_or_gt z (1 / c.xi) with hz1 | hz1
    · have e1 : min (c.xi * z) 1 = c.xi * z := min_eq_left (by rw [le_div_iff₀ hx] at hz1; linarith)
      rw [min_eq_left hz1, e1]; ring
    · have e1 : min (c.xi * z) 1 = 1 := min_eq_right (by rw [div_lt_iff₀ hx] at hz1; linarith)
      rw [min_eq_right hz1.le, e1]
      have : c.xi * (1 / c.xi) = 1 := by field_simp
      rw [this]; ring

lemma e38_tangent {C k : ℝ} (hC : 0 < C) (hk : 0 < k) (hS1 : 1 ≤ C + 2 * k)
    {t0 s : ℝ} (ht0 : 0 < t0) (ht1 : t0 < 1) (hs : 0 < s) :
    e38Psi C k t0 + deriv (e38phi C k) t0 * (s - t0) ≤ e38Psi C k s := by
  have hcv := e38_Psi_convex hC hk hS1
  have hd : HasDerivAt (e38Psi C k) (deriv (e38phi C k) t0) t0 := by
    have h := e38_phi_hasDeriv hk hS1 ht0 ht1
    have hev : e38phi C k =ᶠ[nhds t0] e38Psi C k := by
      filter_upwards [Iio_mem_nhds ht1] with x hx
      unfold e38Psi; rw [min_eq_left hx.le]
    rw [h.deriv]
    exact h.congr_of_eventuallyEq hev.symm
  have h0 : (t0 : ℝ) ∈ Set.Ioi (0:ℝ) := ht0
  have hs' : s ∈ Set.Ioi (0:ℝ) := hs
  rcases lt_trichotomy s t0 with h | h | h
  · have := hcv.slope_le_of_hasDerivAt hs' h0 h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith
  · subst h; simp
  · have := hcv.le_slope_of_hasDerivAt h0 hs' h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    nlinarith

lemma e38_dom_convex : Convex ℝ momentDomain := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hq1, hq2, hq3⟩ := hq
  simp only [momentDomain, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_⟩
  · rcases ha.eq_or_lt with h | h
    · subst h; simp; linarith
    · positivity
  · rcases ha.eq_or_lt with h | h
    · subst h; simp; linarith
    · positivity
  · have hx : p.1 * q.2 + q.1 * p.2 ≥ 2 := by
      nlinarith [sq_nonneg (p.1 * q.2 - q.1 * p.2), mul_pos hp1 hq2, mul_pos hq1 hp2,
        sq_nonneg (p.1 * q.2 + q.1 * p.2)]
    have : (a * p.1 + (1 - a) * q.1) * (a * p.2 + (1 - a) * q.2) =
        a ^ 2 * (p.1 * p.2) + (1 - a) ^ 2 * (q.1 * q.2) + a * (1 - a) * (p.1 * q.2 + q.1 * p.2) := by ring
    rw [this]
    have h1 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
    nlinarith [mul_le_mul_of_nonneg_left hx h1, mul_le_mul_of_nonneg_left hp3 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hq3 (sq_nonneg (1 - a))]

theorem solution (c : CanonicalParameters) :
    (∀ z w : ℝ, (z, w) ∈ momentDomain →
      (momentEntropy c z w : EReal) = sSup (affineEntropyValues c z w)) ∧
    ConvexOn ℝ momentDomain (fun q => momentEntropy c q.1 q.2) ∧
    (∀ z w z2 : ℝ, (z, w) ∈ momentDomain → z ≤ z2 →
      momentEntropy c z2 w ≤ momentEntropy c z w) ∧
    (∀ z w w2 : ℝ, (z, w) ∈ momentDomain → w ≤ w2 →
      momentEntropy c z w2 ≤ momentEntropy c z w) := by
  have hC := e38_hC c
  have hk := e38_hk c
  have hS := e38_hS c
  have hx := c.xi_pos
  have hanti := e38_Psi_anti hk hS
  have hge := fun {t : ℝ} (ht : 0 < t) => e38_Psi_ge hk hS ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w hzw
    have hz := hzw.1
    have hw := hzw.2.1
    have hzw1 := hzw.2.2
    have heps := e38_eps c hzw
    have hP1 : ∀ t : ℝ, 1 ≤ t → e38Psi (e38C c) (e38K c) t = e38phi (e38C c) (e38K c) 1 := by
      intro t ht; unfold e38Psi; rw [min_eq_right ht]
    have hP2 : ∀ t : ℝ, t ≤ 1 → e38Psi (e38C c) (e38K c) t = e38phi (e38C c) (e38K c) t := by
      intro t ht; unfold e38Psi; rw [min_eq_left ht]
    have hz' : 0 < c.xi * z := by positivity
    have hw' : 0 < w / c.xi := by positivity
    apply le_antisymm
    · -- attained
      rcases lt_or_ge (c.xi * z) 1 with h1 | h1
      · have hw1 : 1 ≤ w / c.xi := by
          rw [le_div_iff₀ hx]
          by_contra hcon
          push_neg at hcon
          nlinarith [mul_pos hz hx]
        apply le_sSup
        right; left
        refine ⟨z, hz, ?_, ?_⟩
        · rw [lt_div_iff₀ hx]; linarith
        · congr 1
          simp only [sub_self, mul_zero, add_zero]
          rw [heps, hP1 _ hw1, hP2 _ h1.le, e38_out1 c hz]; ring
      · rcases lt_or_ge (w / c.xi) 1 with h2 | h2
        · apply le_sSup
          right; right
          refine ⟨w, hw, ?_, ?_⟩
          · rwa [div_lt_one hx] at h2
          · congr 1
            simp only [sub_self, mul_zero, add_zero]
            rw [heps, hP1 _ h1, hP2 _ h2.le, e38_out2 c hw]; ring
        · apply le_sSup
          left
          congr 1
          rw [heps, hP1 _ h1, hP1 _ h2, e38_phi_one c]; ring
    · apply sSup_le
      have hlow : e38phi (e38C c) (e38K c) 1 ≤ momentEntropy c z w := by
        rw [heps]; linarith [hge hz', hge hw']
      rintro a (ha | ⟨u, hu0, hu1, rfl⟩ | ⟨v, hv0, hv1, rfl⟩)
      · subst ha
        rw [← e38_phi_one c]
        exact_mod_cast hlow
      · have hu1' : c.xi * u < 1 := by rwa [lt_div_iff₀ hx, mul_comm] at hu1
        have hD := e38_phi_hasDeriv hk hS (show 0 < c.xi * u by positivity) hu1'
        have hf : HasDerivAt (fun q => outputEntropy c q (1 / q))
            (deriv (e38phi (e38C c) (e38K c)) (c.xi * u) * c.xi) u := by
          have h2 : HasDerivAt (fun q => c.xi * q) c.xi u := by
            simpa using (hasDerivAt_id u).const_mul c.xi
          have := HasDerivAt.comp u hD h2
          rw [← hD.deriv] at this
          refine this.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hu0] with q hq
          simp only [Function.comp]
          exact e38_out1 c hq
        rw [hf.deriv, e38_out1 c hu0]
        have ht := e38_tangent hC hk hS (show 0 < c.xi * u by positivity) hu1' hz'
        have e : e38phi (e38C c) (e38K c) (c.xi * u) = e38Psi (e38C c) (e38K c) (c.xi * u) := by
          rw [hP2 _ hu1'.le]
        have : e38phi (e38C c) (e38K c) (c.xi * u) +
            deriv (e38phi (e38C c) (e38K c)) (c.xi * u) * c.xi * (z - u) ≤ momentEntropy c z w := by
          rw [heps]
          have e3 : deriv (e38phi (e38C c) (e38K c)) (c.xi * u) * c.xi * (z - u) =
              deriv (e38phi (e38C c) (e38K c)) (c.xi * u) * (c.xi * z - c.xi * u) := by ring
          rw [e3, e]
          linarith [hge hw']
        exact_mod_cast this
      · have hv1' : v / c.xi < 1 := by rwa [div_lt_one hx]
        have hD := e38_phi_hasDeriv hk hS (show 0 < v / c.xi by positivity) hv1'
        have hf : HasDerivAt (fun q => outputEntropy c (1 / q) q)
            (deriv (e38phi (e38C c) (e38K c)) (v / c.xi) * (1 / c.xi)) v := by
          have h2 : HasDerivAt (fun q => q / c.xi) (1 / c.xi) v := by
            simpa using (hasDerivAt_id v).div_const c.xi
          have := HasDerivAt.comp v hD h2
          rw [← hD.deriv] at this
          refine this.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hv0] with q hq
          simp only [Function.comp]
          exact e38_out2 c hq
        rw [hf.deriv, e38_out2 c hv0]
        have ht := e38_tangent hC hk hS (show 0 < v / c.xi by positivity) hv1' hw'
        have e : e38phi (e38C c) (e38K c) (v / c.xi) = e38Psi (e38C c) (e38K c) (v / c.xi) := by
          rw [hP2 _ hv1'.le]
        have : e38phi (e38C c) (e38K c) (v / c.xi) +
            deriv (e38phi (e38C c) (e38K c)) (v / c.xi) * (1 / c.xi) * (w - v) ≤ momentEntropy c z w := by
          rw [heps]
          have e3 : deriv (e38phi (e38C c) (e38K c)) (v / c.xi) * (1 / c.xi) * (w - v) =
              deriv (e38phi (e38C c) (e38K c)) (v / c.xi) * (w / c.xi - v / c.xi) := by ring
          rw [e3, e]
          linarith [hge hz']
        exact_mod_cast this
  · have hdom := e38_dom_convex
    have g1 : ConvexOn ℝ momentDomain (fun q : ℝ × ℝ => e38Psi (e38C c) (e38K c) (c.xi * q.1)) := by
      have h := (e38_Psi_convex hC hk hS).comp_linearMap (c.xi • LinearMap.fst ℝ ℝ ℝ)
      refine (h.subset ?_ hdom).congr ?_
      · intro q hq
        have := hq.1
        simp only [Set.mem_preimage, LinearMap.smul_apply, LinearMap.fst_apply, smul_eq_mul, Set.mem_Ioi]
        positivity
      · intro q _
        simp
    have g2 : ConvexOn ℝ momentDomain (fun q : ℝ × ℝ => e38Psi (e38C c) (e38K c) (q.2 / c.xi)) := by
      have h := (e38_Psi_convex hC hk hS).comp_linearMap (c.xi⁻¹ • LinearMap.snd ℝ ℝ ℝ)
      refine (h.subset ?_ hdom).congr ?_
      · intro q hq
        have := hq.2.1
        simp only [Set.mem_preimage, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, Set.mem_Ioi]
        positivity
      · intro q _
        simp [div_eq_inv_mul]
    have g3 := (g1.add g2).add (convexOn_const (-(e38phi (e38C c) (e38K c) 1)) hdom)
    refine g3.congr ?_
    intro q hq
    have := e38_eps c (show (q.1, q.2) ∈ momentDomain from hq)
    simp only [Pi.add_apply]
    rw [this]; ring
  · intro z w z2 hzw hz
    have h2 : (z2, w) ∈ momentDomain := ⟨by linarith [hzw.1], hzw.2.1, by nlinarith [hzw.2.2, hzw.2.1]⟩
    rw [e38_eps c hzw, e38_eps c h2]
    have := @hanti (c.xi * z) (Set.mem_Ioi.2 (by have := hzw.1; positivity))
      (c.xi * z2) (Set.mem_Ioi.2 (by have := hzw.1; nlinarith)) (by nlinarith)
    linarith
  · intro z w w2 hzw hw
    have h2 : (z, w2) ∈ momentDomain := ⟨hzw.1, by linarith [hzw.2.1], by nlinarith [hzw.2.2, hzw.1]⟩
    rw [e38_eps c hzw, e38_eps c h2]
    have := @hanti (w / c.xi) (Set.mem_Ioi.2 (by have := hzw.2.1; positivity))
      (w2 / c.xi) (Set.mem_Ioi.2 (by have := hzw.2.1; apply div_pos <;> linarith))
      (div_le_div_of_nonneg_right hw hx.le)
    linarith
