-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P26.btz_geodesic_turns_before_horizon
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T10:23:31.26351+00:00
-- url     : https://prove2.me/submissions/18f72d8c-3448-401f-bd29-230d09f15f11

import Definitions.hex_06.hex_6f.Def_QAlgorithms_Papers_Independent_Intakethird100_P26
noncomputable section

open Set Filter Topology QAlgorithms.Papers.Independent.Intakethird100.P26

lemma btz_fderiv_v0 (l r : ℝ) (q w : Fin 2 → ℝ) :
    fderiv ℝ (fun v => btzSliceEnergy l r q v) w (Pi.single 0 1) = w 0 := by
  have hd : DifferentiableAt ℝ (fun v => btzSliceEnergy l r q v) w := by
    unfold btzSliceEnergy; fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  have : HasDerivAt (fun t : ℝ => btzSliceEnergy l r q (w + t • Pi.single 0 1)) (w 0) 0 := by
    unfold btzSliceEnergy
    simp
    have := ((hasDerivAt_id (0:ℝ)).const_add (w 0)).pow 2
    exact ((this.add_const (r ^ 2 * Real.cosh (q 0 / l) ^ 2 * w 1 ^ 2)).div_const 2).congr_deriv (by simp)
  exact this.deriv

lemma btz_fderiv_v1 (l r : ℝ) (q w : Fin 2 → ℝ) :
    fderiv ℝ (fun v => btzSliceEnergy l r q v) w (Pi.single 1 1) =
      r ^ 2 * Real.cosh (q 0 / l) ^ 2 * w 1 := by
  have hd : DifferentiableAt ℝ (fun v => btzSliceEnergy l r q v) w := by
    unfold btzSliceEnergy; fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  have : HasDerivAt (fun t : ℝ => btzSliceEnergy l r q (w + t • Pi.single 1 1))
      (r ^ 2 * Real.cosh (q 0 / l) ^ 2 * w 1) 0 := by
    unfold btzSliceEnergy
    simp
    have := (((hasDerivAt_id (0:ℝ)).const_add (w 1)).pow 2).const_mul (r ^ 2 * Real.cosh (q 0 / l) ^ 2)
    exact ((this.const_add (w 0 ^ 2)).div_const 2).congr_deriv (by simp; ring)
  exact this.deriv

lemma btz_fderiv_q0 (l r : ℝ) (p v : Fin 2 → ℝ) :
    fderiv ℝ (fun q => btzSliceEnergy l r q v) p (Pi.single 0 1) =
      r ^ 2 * Real.cosh (p 0 / l) * Real.sinh (p 0 / l) / l * v 1 ^ 2 := by
  have hd : DifferentiableAt ℝ (fun q => btzSliceEnergy l r q v) p := by
    unfold btzSliceEnergy; fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  have : HasDerivAt (fun t : ℝ => btzSliceEnergy l r (p + t • Pi.single 0 1) v)
      (r ^ 2 * Real.cosh (p 0 / l) * Real.sinh (p 0 / l) / l * v 1 ^ 2) 0 := by
    unfold btzSliceEnergy
    simp
    have h1 := ((((hasDerivAt_id (0:ℝ)).const_add (p 0)).div_const l).cosh.pow 2)
    have := ((h1.const_mul (r ^ 2)).mul_const (v 1 ^ 2)).const_add (v 0 ^ 2)
    exact (this.div_const 2).congr_deriv (by simp; ring)
  exact this.deriv

lemma btz_fderiv_q1 (l r : ℝ) (p v : Fin 2 → ℝ) :
    fderiv ℝ (fun q => btzSliceEnergy l r q v) p (Pi.single 1 1) = 0 := by
  have hd : DifferentiableAt ℝ (fun q => btzSliceEnergy l r q v) p := by
    unfold btzSliceEnergy; fun_prop
  rw [← hd.lineDeriv_eq_fderiv]
  unfold lineDeriv
  unfold btzSliceEnergy
  simp

lemma btz_sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous fun y => y * Real.cosh y - Real.sinh y).continuousOn
    · exact (by fun_prop : Differentiable ℝ fun y => y * Real.cosh y - Real.sinh y).differentiableOn
    · intro z hz
      rw [interior_Ici] at hz
      have h : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (z * Real.sinh z) z :=
        (((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)).congr_deriv
          (by simp)
      rw [h.deriv]
      exact mul_nonneg hz.le (Real.sinh_nonneg_iff.2 hz.le)
  have := hmono (mem_Ici.2 le_rfl) hy hy
  simp at this
  linarith

theorem solution (l rplus rho0 a b : ℝ) (hl : 0 < l) (hrplus : 0 < rplus)
    (hrho0 : 0 < rho0) (hab : a < b)
    (x : ℝ → (Fin 2 → ℝ))
    (hgeo : IsBTZSliceGeodesic l rplus a b x)
    (hcutoff : ∀ t ∈ Icc a b, 0 ≤ x t 0 ∧ x t 0 ≤ rho0)
    (hstart : x a 0 = rho0) (hend : x b 0 = rho0)
    (hdistinct : (↑(x a 1) : AddCircle (2 * Real.pi)) ≠
      (↑(x b 1) : AddCircle (2 * Real.pi))) :
    ∃ t ∈ Ioo a b,
      0 < x t 0 ∧ x t 0 < rho0 ∧ deriv (fun s => x s 0) t = 0 ∧
        ∀ s ∈ Icc a b, x t 0 ≤ x s 0 := by
  obtain ⟨hcd, hel⟩ := hgeo
  have hc : 0 < rplus ^ 2 := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun s => deriv x s 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s => deriv x s 1 := ⟨_, rfl⟩
  have hxd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t := fun t ht =>
    (hcd.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hdx : ContDiffOn ℝ 1 (deriv x) (Ioo a b) :=
    (hcd.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdxd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv x) t := fun t ht =>
    (hdx.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hρd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => x s 0) (u t) t := fun t ht => by
    subst hu; exact hasDerivAt_pi.1 (hxd t ht).hasDerivAt 0
  have hφd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => x s 1) (w t) t := fun t ht => by
    subst hw; exact hasDerivAt_pi.1 (hxd t ht).hasDerivAt 1
  have hud : ∀ t ∈ Ioo a b, HasDerivAt u (deriv u t) t := fun t ht => by
    have := hasDerivAt_pi.1 (hdxd t ht).hasDerivAt 0
    subst hu; exact this.differentiableAt.hasDerivAt
  have hwd : ∀ t ∈ Ioo a b, HasDerivAt w (deriv w t) t := fun t ht => by
    have := hasDerivAt_pi.1 (hdxd t ht).hasDerivAt 1
    subst hw; exact this.differentiableAt.hasDerivAt
  have hρc : ContinuousOn (fun s => x s 0) (Icc a b) :=
    (continuous_apply 0).comp_continuousOn hcd.continuousOn
  have hφc : ContinuousOn (fun s => x s 1) (Icc a b) :=
    (continuous_apply 1).comp_continuousOn hcd.continuousOn
  -- Euler–Lagrange equations
  have hA : ∀ t ∈ Ioo a b, deriv u t =
      rplus ^ 2 * Real.cosh (x t 0 / l) * Real.sinh (x t 0 / l) / l * w t ^ 2 := by
    intro t ht
    have := hel t ht 0
    simp only [btz_fderiv_v0, btz_fderiv_q0] at this
    subst hu hw; exact this
  have hB : ∀ t ∈ Ioo a b,
      deriv (fun s => rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s) t = 0 := by
    intro t ht
    have := hel t ht 1
    simp only [btz_fderiv_v1, btz_fderiv_q1] at this
    subst hw; exact this
  have hJd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s)
      (rplus ^ 2 * (2 * Real.cosh (x t 0 / l) * (Real.sinh (x t 0 / l) * (u t / l))) * w t +
        rplus ^ 2 * Real.cosh (x t 0 / l) ^ 2 * deriv w t) t := fun t ht =>
    (((((hρd t ht).div_const l).cosh.pow 2).const_mul (rplus ^ 2)).mul (hwd t ht)).congr_deriv
      (by simp)
  have hB' : ∀ t ∈ Ioo a b,
      rplus ^ 2 * (2 * Real.cosh (x t 0 / l) * (Real.sinh (x t 0 / l) * (u t / l))) * w t +
        rplus ^ 2 * Real.cosh (x t 0 / l) ^ 2 * deriv w t = 0 := fun t ht =>
    (hJd t ht).deriv ▸ hB t ht
  have hJc : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s =
        rplus ^ 2 * Real.cosh (x t 0 / l) ^ 2 * w t := fun s hs t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hJd y hy).differentiableAt.differentiableWithinAt) (fun y hy => hB y hy) hs ht
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  -- the angular momentum is nonzero
  have hwne : ∀ s ∈ Ioo a b, w s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s0, hs0, hws0⟩ := hcon
    have hw0 : ∀ s ∈ Ioo a b, w s = 0 := by
      intro s hs
      have h1 := hJc s hs s0 hs0
      rw [hws0, mul_zero] at h1
      have : 0 < rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 := by positivity
      rcases mul_eq_zero.1 h1 with h | h
      · linarith
      · exact h
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => x s 1) w hab hφc
      (fun t ht => hφd t ht)
    rw [hw0 ξ hξ, eq_comm, div_eq_zero_iff, sub_eq_zero] at hslope
    rcases hslope with h | h
    · exact hdistinct (by rw [h])
    · linarith
  -- the minimum
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hρc
  have hmin' : ∀ s ∈ Icc a b, x t0 0 ≤ x s 0 := fun s hs => hmin hs
  have hlt : x t0 0 < rho0 := by
    by_contra hcon
    have heq : ∀ s ∈ Icc a b, x s 0 = rho0 := fun s hs =>
      le_antisymm (hcutoff s hs).2 (le_trans (not_lt.1 hcon) (hmin' s hs))
    have hu0 : ∀ s ∈ Ioo a b, u s = 0 := by
      intro s hs
      have h2 : HasDerivAt (fun s => x s 0) 0 s :=
        (hasDerivAt_const s rho0).congr_of_eventuallyEq
          (by filter_upwards [Icc_mem_nhds hs.1 hs.2] with y hy using heq y hy)
      exact (hρd s hs).unique h2
    have hdu : deriv u ((a + b) / 2) = 0 := by
      have : u =ᶠ[𝓝 ((a + b) / 2)] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy using hu0 y hy
      rw [this.deriv_eq]; simp
    have h3 := hA _ hm
    rw [hdu, heq _ (Ioo_subset_Icc_self hm)] at h3
    have : 0 < rplus ^ 2 * Real.cosh (rho0 / l) * Real.sinh (rho0 / l) / l * w ((a + b) / 2) ^ 2 := by
      have := hwne _ hm
      have := Real.sinh_pos_iff.2 (div_pos hrho0 hl)
      positivity
    linarith
  have ht0' : t0 ∈ Ioo a b :=
    ⟨ht0.1.lt_of_ne (by rintro rfl; linarith), ht0.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hderiv0 : deriv (fun s => x s 0) t0 = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds ht0'.1 ht0'.2)).deriv_eq_zero
  refine ⟨t0, ht0', ?_, hlt, hderiv0, hmin'⟩
  rcases (hcutoff t0 ht0).1.lt_or_eq with h | h
  · exact h
  exfalso
  have hut0 : u t0 = 0 := by rw [← (hρd t0 ht0').deriv]; exact hderiv0
  -- conserved energy
  have hHd : ∀ s ∈ Ioo a b, HasDerivAt
      (fun s => u s ^ 2 + rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s ^ 2) 0 s := by
    intro s hs
    refine ((((hud s hs).pow 2).add (((((hρd s hs).div_const l).cosh.pow 2).const_mul
      (rplus ^ 2)).mul ((hwd s hs).pow 2)))).congr_deriv ?_
    rw [hA s hs]
    simp only [Pi.pow_apply]
    linear_combination (2 * w s) * hB' s hs
  have hHc : ∀ s ∈ Ioo a b, u s ^ 2 + rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s ^ 2 =
      rplus ^ 2 * w t0 ^ 2 := by
    intro s hs
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy => (hHd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hHd y hy).deriv) hs ht0'
    rw [this, hut0, ← h]; simp
  have hJ0 : ∀ s ∈ Ioo a b, Real.cosh (x s 0 / l) ^ 2 * w s = w t0 := by
    intro s hs
    have := hJc s hs t0 ht0'
    rw [← h, zero_div, Real.cosh_zero, one_pow, mul_one] at this
    exact mul_left_cancel₀ hc.ne' (by rw [← mul_assoc]; exact this)
  set K := Real.sqrt (rplus ^ 2 * w t0 ^ 2) / l with hK
  have hK0 : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) hl.le
  have hK2 : K ^ 2 = rplus ^ 2 * w t0 ^ 2 / l ^ 2 := by
    rw [hK, div_pow, Real.sq_sqrt (by positivity)]
  have hbound : ∀ s ∈ Ioo a b, u s ≤ K * x s 0 := by
    intro s hs
    have hx0 : 0 ≤ x s 0 := (hcutoff s (Ioo_subset_Icc_self hs)).1
    have hy : 0 ≤ x s 0 / l := div_nonneg hx0 hl.le
    have hS := btz_sinh_le_mul_cosh hy
    have hS0 : 0 ≤ Real.sinh (x s 0 / l) := Real.sinh_nonneg_iff.2 hy
    have hCpos : 0 < Real.cosh (x s 0 / l) ^ 2 := by positivity
    have hH := hHc s hs
    have hJ := hJ0 s hs
    have hcs := Real.cosh_sq (x s 0 / l)
    have key : u s ^ 2 * Real.cosh (x s 0 / l) ^ 2 =
        rplus ^ 2 * w t0 ^ 2 * Real.sinh (x s 0 / l) ^ 2 := by
      have e1 : u s ^ 2 = rplus ^ 2 * w t0 ^ 2 -
          rplus ^ 2 * Real.cosh (x s 0 / l) ^ 2 * w s ^ 2 := by linarith
      have e2 : Real.sinh (x s 0 / l) ^ 2 = Real.cosh (x s 0 / l) ^ 2 - 1 := by linarith
      rw [e1, e2, ← hJ]; ring
    have hsq : u s ^ 2 ≤ (K * x s 0) ^ 2 := by
      rw [mul_pow, hK2]
      have h1 : Real.sinh (x s 0 / l) ^ 2 ≤ (x s 0 / l) ^ 2 * Real.cosh (x s 0 / l) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hS0 hS 2
      have h2 : u s ^ 2 * Real.cosh (x s 0 / l) ^ 2 ≤
          (rplus ^ 2 * w t0 ^ 2 / l ^ 2 * x s 0 ^ 2) * Real.cosh (x s 0 / l) ^ 2 := by
        rw [key]
        have e3 : rplus ^ 2 * w t0 ^ 2 / l ^ 2 * x s 0 ^ 2 =
            rplus ^ 2 * w t0 ^ 2 * (x s 0 / l) ^ 2 := by ring
        rw [e3]
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ rplus ^ 2 * w t0 ^ 2)
        linarith
      exact le_of_mul_le_mul_right h2 hCpos
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hK0 hx0)).2
  have hsub : ∀ s ∈ Ioo t0 b, s ∈ Ioo a b := fun s hs => ⟨ht0'.1.trans hs.1, hs.2⟩
  have hgd : ∀ s ∈ Ioo t0 b, HasDerivAt (fun s => x s 0 * Real.exp (-K * s))
      (u s * Real.exp (-K * s) + x s 0 * (Real.exp (-K * s) * (-K * 1))) s := fun s hs =>
    (hρd s (hsub s hs)).mul (((hasDerivAt_id' s).const_mul (-K)).exp)
  have hanti : AntitoneOn (fun s => x s 0 * Real.exp (-K * s)) (Icc t0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t0 b)
    · exact (hρc.mono (Icc_subset_Icc ht0.1 le_rfl)).mul
        (by fun_prop : Continuous fun s => Real.exp (-K * s)).continuousOn
    · rw [interior_Icc]; exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hgd s hs).deriv]
      have := hbound s (hsub s hs)
      have := Real.exp_pos (-K * s)
      nlinarith
  have hfin := hanti ⟨le_rfl, ht0'.2.le⟩ ⟨ht0'.2.le, le_rfl⟩ ht0'.2.le
  simp only at hfin
  rw [← h, hend, zero_mul] at hfin
  have := mul_pos hrho0 (Real.exp_pos (-K * b))
  linarith
