-- Prove2me | solution 1 for SFTvsICL.proposition_g_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:28:47.408481+00:00
-- url     : https://prove2.me/submissions/532aa6da-956f-43ce-8f07-98e548972bd4

import Mathlib

open Set

set_option maxHeartbeats 800000 in
theorem solution (e f g : ℝ) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    let xmax : ℝ := e / (f * Real.sqrt g)
    (∀ x ∈ Ioc 0 xmax, ∃! H : ℝ, g ≤ H ∧ e * x / Real.sqrt H - f * x ^ 2 = Real.sqrt (H - g)) ∧
    ∃ xs : ℝ, xs < xmax ∧ ∀ Hs : ℝ → ℝ,
      (∀ x ∈ Ioc 0 xmax, g ≤ Hs x ∧ e * x / Real.sqrt (Hs x) - f * x ^ 2 = Real.sqrt (Hs x - g)) →
        MonotoneOn Hs (Ioc 0 xs) ∧ AntitoneOn Hs (Ioc xs xmax) := by
  intro xmax
  have sg := Real.sqrt_pos.mpr hg
  have hm : 0 < xmax := by unfold xmax; positivity
  let L := fun x H => e*x / Real.sqrt H - f*x^2 - Real.sqrt (H-g)
  have anti (x : ℝ) (hx : 0 < x) : StrictAntiOn (L x) (Ici g) := by
    intro y hy z _ hyz
    have gy : g ≤ y := hy
    unfold L
    have hdiv := div_lt_div_of_pos_left (mul_pos he hx)
      (Real.sqrt_pos.mpr (hg.trans_le gy)) (Real.sqrt_lt_sqrt (hg.le.trans gy) hyz)
    linarith only [hdiv, Real.sqrt_le_sqrt (show y-g ≤ z-g by linarith)]
  have root (x : ℝ) (hx : x ∈ Ioc 0 xmax) :
      ∃! H : ℝ, g ≤ H ∧ e*x / Real.sqrt H - f*x^2 = Real.sqrt (H-g) := by
    obtain ⟨hx0,hxm⟩ := hx
    let a := e*x / Real.sqrt g
    let b := g + a^2
    have ha : 0 < a := by unfold a; positivity
    have hb : g ≤ b := by unfold b; exact le_add_of_nonneg_right (sq_nonneg _)
    have lower : 0 ≤ L x g := by
      have h1 := (le_div_iff₀ (mul_pos hf sg)).mp hxm
      simp only [L, sub_self, Real.sqrt_zero, sub_zero, sub_nonneg]
      rw [le_div_iff₀ sg]
      nlinarith only [mul_le_mul_of_nonneg_right h1 hx0.le]
    have upper : L x b ≤ 0 := by
      have h2 : e*x / Real.sqrt b ≤ a := div_le_div_of_nonneg_left (by positivity) sg (Real.sqrt_le_sqrt hb)
      unfold L
      rw [show b-g=a^2 by unfold b;ring,Real.sqrt_sq ha.le]
      linarith [show 0 < f*x^2 by positivity]
    have hc : ContinuousOn (L x) (Icc g b) := by
      intro H hH
      have hp := hg.trans_le hH.1
      unfold L
      fun_prop (disch := positivity)
    obtain ⟨H,hH,hz⟩ := intermediate_value_Icc' hb hc (show (0:ℝ) ∈ Icc _ _ from ⟨upper,lower⟩)
    refine ⟨H, ⟨hH.1,sub_eq_zero.mp hz⟩, ?_⟩
    intro Y hY
    apply (anti x hx0).injOn (mem_Ici.mpr hY.1) (mem_Ici.mpr hH.1)
    exact (sub_eq_zero.mpr hY.2).trans hz.symm
  refine ⟨root, ?_⟩
  let T (x : ℝ) := g + (f*x^2)^2
  let W (x : ℝ) := 2*f*x * Real.sqrt (T x)
  have hc : ContinuousOn W (Icc 0 xmax) := by unfold W T; fun_prop
  have hl : W 0 < e := by simpa [W] using he
  have hu : e < W xmax := by
    have H := Real.sqrt_le_sqrt (show g ≤ T xmax by unfold T; linarith [sq_nonneg (f*xmax^2)])
    have J : xmax * (f * Real.sqrt g) = e := div_mul_cancel₀ _ (by positivity)
    unfold W
    nlinarith only [he,J,mul_le_mul_of_nonneg_left H (mul_pos hf hm).le]
  obtain ⟨s,hs,eS⟩ := intermediate_value_Icc hm.le hc (show e ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  have hs0 := hs.1.lt_of_ne (fun e0 => hl.ne (e0.symm ▸ eS))
  have hsm := hs.2.lt_of_ne (fun e0 => hu.ne (e0 ▸ eS.symm))
  refine ⟨s,hsm,fun H hH => ?_⟩
  have hroot (x) (hx : x ∈ Ioc 0 xmax) : L x (H x) = 0 := sub_eq_zero.mpr (hH x hx).2
  have peak (x) (hx : x ∈ Ioc 0 xmax) : H x ≤ T s := by
    by_contra! hh
    have hT : g ≤ T s := le_add_of_nonneg_right (sq_nonneg _)
    have lt := anti x hx.1 (mem_Ici.mpr hT) (mem_Ici.mpr (hH x hx).1) hh
    rw [hroot x hx] at lt
    have pos := Real.sqrt_pos.mpr (hg.trans_le hT)
    have line : e*x/Real.sqrt (T s) = 2*f*s*x := by
      rw [div_eq_iff pos.ne',← eS];unfold W;ring
    unfold L at lt
    rw [line, show T s-g=(f*s^2)^2 by unfold T;ring, Real.sqrt_sq (by positivity : 0 ≤ f*s^2)] at lt
    linarith only [lt, mul_nonneg hf.le (sq_nonneg (s-x))]
  have hit : H s = T s := by
    have hT : g ≤ T s := le_add_of_nonneg_right (sq_nonneg _)
    apply (anti s hs0).injOn (mem_Ici.mpr (hH s ⟨hs0,hsm.le⟩).1) (mem_Ici.mpr hT)
    rw [hroot s ⟨hs0,hsm.le⟩]
    have pos := Real.sqrt_pos.mpr (hg.trans_le hT)
    unfold L
    rw [show T s-g=(f*s^2)^2 by unfold T;ring, Real.sqrt_sq (by positivity : 0 ≤ f*s^2)]
    have line : e*s/Real.sqrt (T s) = 2*f*s*s := by
      rw [div_eq_iff pos.ne',← eS];unfold W;ring
    rw [line];ring
  have compare (x y : ℝ) (hx : x ∈ Ioc 0 xmax) (hy : y ∈ Ioc 0 xmax)
      (between : (x ≤ y ∧ y ≤ s) ∨ (s ≤ y ∧ y ≤ x)) : H x ≤ H y := by
    by_contra! hh
    have neg := anti y hy.1 (mem_Ici.mpr (hH y hy).1) (mem_Ici.mpr (hH x hx).1) hh
    rw [hroot y hy] at neg
    have nonneg := (anti s hs0).antitoneOn (mem_Ici.mpr (hH x hx).1)
      (mem_Ici.mpr (hH s ⟨hs0,hsm.le⟩).1) (by rw [hit]; exact peak x hx)
    rw [hroot s ⟨hs0,hsm.le⟩] at nonneg
    have atx := hroot x hx
    unfold L at *
    simp only [div_eq_mul_inv] at neg nonneg atx
    rcases between with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hxy : x < y := h1.lt_of_ne (by rintro rfl; exact lt_irrefl _ hh)
      linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr (hxy.trans_le h2)) neg,
        mul_nonneg (sub_nonneg.mpr h1) nonneg, congrArg ((s-y)*·) atx,
        mul_nonneg hf.le (mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (h1.trans h2))))]
    · have hxy : y < x := h2.lt_of_ne (by rintro rfl; exact lt_irrefl _ hh)
      linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr (h1.trans_lt hxy)) neg,
        mul_nonneg (sub_nonneg.mpr h2) nonneg, congrArg ((y-s)*·) atx,
        mul_nonneg hf.le (mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (h1.trans h2))))]
  exact ⟨fun x hx y hy hxy => compare x y ⟨hx.1,hx.2.trans hsm.le⟩ ⟨hy.1,hy.2.trans hsm.le⟩ (.inl ⟨hxy,hy.2⟩),
    fun x hx y hy hxy => compare y x ⟨hs0.trans hy.1,hy.2⟩ ⟨hs0.trans hx.1,hx.2⟩ (.inr ⟨hx.1.le,hxy⟩)⟩
