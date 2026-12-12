-- Prove2me | solution 1 for Figure8.lagrange_circle_isSolution
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-11T23:09:25.29763+00:00
-- url     : https://prove2.me/submissions/e5481dcf-42cb-49ff-a07c-55cb3cef40e4

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate Complex

namespace Figure8Sol
open Figure8

theorem hasDerivAt_circ (r ω c s : ℝ) :
    HasDerivAt (fun s => circ r ω (s + c)) ((ω : ℂ) * I * circ r ω (s + c)) s := by
  unfold circ
  have h1 : HasDerivAt (fun s : ℝ => (((ω * (s + c) : ℝ) : ℂ) * I)) ((ω : ℂ) * I) s := by
    have : HasDerivAt (fun s : ℝ => ω * (s + c)) ω s := by
      simpa using ((hasDerivAt_id s).add_const c).const_mul ω
    simpa using this.ofReal_comp.mul_const I
  have h2 := (h1.cexp).const_mul (r : ℂ)
  exact h2.congr_deriv (by ring)

theorem deriv_circ (r ω c : ℝ) :
    deriv (fun s => circ r ω (s + c)) = fun s => (ω : ℂ) * I * circ r ω (s + c) := by
  funext s; exact (hasDerivAt_circ r ω c s).deriv

theorem deriv2_circ (r ω c s : ℝ) :
    deriv (deriv fun s => circ r ω (s + c)) s = -((ω : ℂ) ^ 2) * circ r ω (s + c) := by
  rw [deriv_circ]
  rw [((hasDerivAt_circ r ω c s).const_mul ((ω : ℂ) * I)).deriv]
  ring_nf
  rw [I_sq]; ring

/-- The three cube roots of unity. -/
noncomputable def ζ : Fin 3 → ℂ := ![1, ⟨-1/2, √3/2⟩, ⟨-1/2, -(√3/2)⟩]

theorem exp_I_eq (θ : ℝ) : Complex.exp ((θ : ℂ) * I) = ⟨Real.cos θ, Real.sin θ⟩ := by
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem circ_shift (r T t : ℝ) (hT : T ≠ 0) (k : Fin 3) :
    circ r (2 * Real.pi / T) (t + (k.val : ℝ) * T / 3) = circ r (2 * Real.pi / T) t * ζ k := by
  unfold circ
  have : ((2 * Real.pi / T * (t + (k.val : ℝ) * T / 3) : ℝ) : ℂ) * I
      = ((2 * Real.pi / T * t : ℝ) : ℂ) * I + ((2 * Real.pi * k.val / 3 : ℝ) : ℂ) * I := by
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
    push_cast; field_simp
  rw [this, Complex.exp_add, exp_I_eq (2 * Real.pi * k.val / 3)]
  have hz : (⟨Real.cos (2 * Real.pi * k.val / 3), Real.sin (2 * Real.pi * k.val / 3)⟩ : ℂ) = ζ k := by
    fin_cases k
    · simp [ζ]; apply Complex.ext <;> simp
    · have h1 : 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 := by push_cast; ring
      simp only [ζ]
      rw [h1, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      apply Complex.ext <;> simp <;> norm_num
    · have h1 : 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi := by push_cast; ring
      simp only [ζ]
      rw [h1, Real.cos_add_pi,
        Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
      apply Complex.ext <;> simp <;> norm_num
  rw [hz]; ring

theorem ζ_sum : ζ 0 + ζ 1 + ζ 2 = 0 := by
  simp [ζ]; try (apply Complex.ext <;> simp <;> ring)

theorem norm_ζ_sub {i j : Fin 3} (h : i ≠ j) : ‖ζ j - ζ i‖ = √3 := by
  have h3 : (0:ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp at h <;>
  · simp only [ζ, Complex.norm_def, Complex.normSq_apply]
    simp
    try (rw [Real.sqrt_eq_iff_mul_self_eq] <;> nlinarith)

theorem norm_circ (r ω t : ℝ) (hr : 0 < r) : ‖circ r ω t‖ = r := by
  simp only [circ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_one]

/-- **The Lagrange circle.** Three bodies equally spaced on a circle of radius `r`, turning at
angular speed `ω = 2π / T` with `ω² r³ √3 = 1`, solve Newton's equations as a choreography.
This checks the conventions of `accel` and `choreography`. -/
theorem lagrange_circle_isSolution' (r T : ℝ) (hr : 0 < r) (hT : 0 < T)
    (hrel : r ^ 3 * (2 * Real.pi / T) ^ 2 * √3 = 1) :
    IsSolution (choreography 3 (circ r (2 * Real.pi / T)) T) := by
  set ω := 2 * Real.pi / T with hω
  have hq : ∀ t k, choreography 3 (circ r ω) T t k = circ r ω t * ζ k := by
    intro t k
    simp only [choreography, Nat.cast_ofNat]
    exact circ_shift r T t hT.ne' k
  have hw : ∀ t, circ r ω t ≠ 0 := by
    intro t h; have := norm_circ r ω t hr; rw [h, norm_zero] at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t i j hij h
    rw [hq, hq] at h
    have := mul_left_cancel₀ (hw t) h
    have hn := norm_ζ_sub hij
    rw [this, sub_self, norm_zero] at hn
    have : (0:ℝ) < √3 := by positivity
    linarith
  · intro i
    simp only [choreography, circ]
    have h1 : ContDiff ℝ 2 fun t : ℝ => (((ω * (t + (i.val : ℝ) * T / ((3 : ℕ) : ℝ)) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
    exact contDiff_const.mul ((h1.mul contDiff_const).cexp)
  · intro t i
    have hd : deriv (deriv fun s => choreography 3 (circ r ω) T s i) t
        = -((ω : ℂ) ^ 2) * circ r ω (t + (i.val : ℝ) * T / 3) := by
      simp only [choreography, Nat.cast_ofNat]
      exact deriv2_circ r ω _ t
    rw [hd, circ_shift r T t hT.ne' i]
    set w := circ r ω t
    have hwn : ‖w‖ = r := norm_circ r ω t hr
    set D : ℝ := (r * √3) ^ 3
    have hterm : ∀ j, (choreography 3 (circ r ω) T t j - choreography 3 (circ r ω) T t i) /
        ((‖choreography 3 (circ r ω) T t j - choreography 3 (circ r ω) T t i‖ ^ 3 : ℝ) : ℂ)
        = (w * ζ j - w * ζ i) / (D : ℂ) := by
      intro j
      rw [hq, hq]
      by_cases hij : i = j
      · subst hij; simp
      · rw [← mul_sub, norm_mul, hwn, norm_ζ_sub hij]
    unfold accel
    rw [Finset.sum_erase _ (by simp), Finset.sum_congr rfl (fun j _ => hterm j), Fin.sum_univ_three]
    have hD : (D : ℂ) = (3 * √3 * r ^ 3 : ℝ) := by
      congr 1; simp only [D]; rw [mul_pow]
      have : √3 ^ 3 = 3 * √3 := by
        rw [pow_succ, Real.sq_sqrt (by norm_num)]
      rw [this]; ring
    have hω2r : ω ^ 2 = 3 * (3 * √3 * r ^ 3)⁻¹ := by
      have : √3 * r ^ 3 ≠ 0 := by positivity
      field_simp; linear_combination hrel
    have hω2 : (ω : ℂ) ^ 2 = 3 * (3 * (√3 : ℂ) * (r : ℂ) ^ 3)⁻¹ := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hω2r
      push_cast at this; exact this
    have hsum := ζ_sum
    rw [hD, hω2]
    push_cast
    simp only [div_eq_mul_inv]
    fin_cases i <;> simp <;>
      linear_combination (-(3 * (√3 : ℂ) * (r : ℂ) ^ 3)⁻¹ * w) * hsum


end Figure8Sol

theorem solution (r T : ℝ) (hr : 0 < r) (hT : 0 < T)
    (hrel : r ^ 3 * (2 * Real.pi / T) ^ 2 * √3 = 1) :
    Figure8.IsSolution (Figure8.choreography 3 (Figure8.circ r (2 * Real.pi / T)) T) :=
  Figure8Sol.lagrange_circle_isSolution' r T hr hT hrel
