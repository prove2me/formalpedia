-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_trajR_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:44.074284+00:00
-- url     : https://prove2.me/submissions/fd12953b-a591-4573-9856-11f98413c2e2

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_trajprops
open FluidGreedyMatching.CliqueBomb

lemma gamma_pos (r : ℝ) (hr : 0 < r) : 0 < gamma r := by unfold gamma; positivity

lemma theta_deriv (r : ℝ) : HasDerivAt theta (Real.sqrt 3 / (2 * gamma r)) r := by
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : HasDerivAt (fun x : ℝ => (2 * x + 3) / Real.sqrt 3) (2 / Real.sqrt 3) r := by
    have := ((hasDerivAt_id r).const_mul 2).add_const 3 |>.div_const (Real.sqrt 3)
    simpa using this
  have := hu.arctan
  unfold theta
  convert this using 1
  have hg : 0 < 3 + (2 * r + 3) ^ 2 := by positivity
  unfold gamma
  field_simp
  rw [hs, div_eq_iff (by nlinarith)]
  ring


lemma gamma_deriv (r : ℝ) : HasDerivAt gamma (2 * r + 3) r := by
  have h1 := hasDerivAt_pow 2 r
  have h2 := (hasDerivAt_id' r).const_mul 3
  have h4 : HasDerivAt (fun x : ℝ => x ^ 2 + 3 * x + 3) (2 * r + 3) r :=
    ((h1.add h2).add_const 3).congr_deriv (by norm_num)
  exact h4

lemma hub_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt hubAsRatio (-(hubAsRatio r) * ((r ^ 2 + 4 * r + 6) / (r * gamma r))) r := by
  have hg := gamma_pos r hr
  have h3 : (0:ℝ) < Real.sqrt 3 := by positivity
  have hP : HasDerivAt (fun x : ℝ => x⁻¹ ^ 2) (2 * r⁻¹ * (-(r ^ 2)⁻¹)) r := by
    have := (hasDerivAt_inv hr.ne').pow 2
    exact this.congr_deriv (by norm_num)
  have hA : HasDerivAt (fun x => Real.sqrt (gamma x / 7)) ((2 * r + 3) / 7 / (2 * Real.sqrt (gamma r / 7))) r :=
    ((gamma_deriv r).div_const 7).sqrt (by positivity)
  have hE : HasDerivAt (fun x => Real.exp ((theta x - theta 1) / Real.sqrt 3))
      (Real.exp ((theta r - theta 1) / Real.sqrt 3) * (Real.sqrt 3 / (2 * gamma r) / Real.sqrt 3)) r :=
    (((theta_deriv r).sub_const (theta 1)).div_const (Real.sqrt 3)).exp
  have hS : 0 < Real.sqrt (gamma r / 7) := by positivity
  have hS2 : Real.sqrt (gamma r / 7) ^ 2 = gamma r / 7 := Real.sq_sqrt (by positivity)
  have hA' : (2 * r + 3) / 7 / (2 * Real.sqrt (gamma r / 7)) =
      Real.sqrt (gamma r / 7) * (2 * r + 3) / (2 * gamma r) := by
    field_simp
    nlinarith [hS2]
  rw [hA'] at hA
  have key : HasDerivAt (fun x => x⁻¹ ^ 2 * Real.sqrt (gamma x / 7) *
      Real.exp ((theta x - theta 1) / Real.sqrt 3)) _ r := (hP.mul hA).mul hE
  simp only [Pi.mul_apply] at key
  unfold hubAsRatio
  convert key using 1
  · unfold gamma at *
    field_simp
    ring


/-- target derivative vector -/
noncomputable def Dvec (r h w : ℝ) : Vec 8 :=
  ![-h * ((r ^ 2 + 4 * r + 6) / (r * gamma r)), -h * ((r ^ 2 + 4 * r + 6) / (r * gamma r)),
    -w * ((r + 2) / (r * gamma r)), -w * ((r + 2) / (r * gamma r)),
    2 * (r * h) * (-h * (r + 3) / gamma r),
    (-h * (r + 3) / gamma r) * (1 - 2 * (r * h)),
    (-h * (r + 3) / gamma r) * (1 - 2 * (r * h)),
    h * (2 * (r + 2) ^ 2 / (r * gamma r))]

lemma alg (r h w μ : ℝ) (hr : 0 < r) (hh : 0 < h) (hw : 0 ≤ w) (i : Fin 8) :
    ((activeMass (![h, h, w, w, (r*h)^2, r*h - (r*h)^2, r*h - (r*h)^2, μ] : Vec 8) *
      ((r + 2) / (r * gamma r))) •
      limDrift true (![h, h, w, w, (r*h)^2, r*h - (r*h)^2, r*h - (r*h)^2, μ] : Vec 8)) i =
      Dvec r h w i := by
  have hg := gamma_pos r hr
  have hu : 0 < h + h + w + w + 2 * (r*h)^2 + (r*h - (r*h)^2) + (r*h - (r*h)^2) := by nlinarith
  have hη : 0 < 1 * h + h + (r*h)^2 + (r*h - (r*h)^2) := by nlinarith
  have hη' : 0 < 1 * h + h + (r*h)^2 + (r*h - (r*h)^2) := hη
  unfold gamma at *
  have e1 : h * 2 + h * r * 2 + w * 2 ≠ 0 := by nlinarith
  have e2 : 2 + r ≠ 0 := by linarith
  have e3 : r ^ 2 + 3 * r + 3 ≠ 0 := by linarith
  have e4 : r ≠ 0 := hr.ne'
  have e5 : h ≠ 0 := hh.ne'
  have e6 := hu.ne'
  have e7 : h + h + r * h ≠ 0 := by nlinarith
  have hU : h + h + w + w + 2 * (r * h) ^ 2 + (r * h - (r * h) ^ 2) + (r * h - (r * h) ^ 2)
      = 2 * (h + w + r * h) := by ring
  have hE : h + h + r * h = h * (2 + r) := by ring
  have e8 : h + w + r * h ≠ 0 := by nlinarith
  fin_cases i <;>
  simp [limDrift, activeMass, Dvec, gamma] <;>
  · rw [hU]
    try rw [hE]
    field_simp
    try ring


noncomputable def wf (r : ℝ) : ℝ := (gamma r / (7 * r ^ 2)) ^ ((1 : ℝ) / 3)

lemma trajR_eq (r : ℝ) : trajR r = ![hubAsRatio r, hubAsRatio r, wf r, wf r,
    (r * hubAsRatio r) ^ 2, r * hubAsRatio r - (r * hubAsRatio r) ^ 2,
    r * hubAsRatio r - (r * hubAsRatio r) ^ 2, ∫ x in (1 : ℝ)..r, exactIntegrand x] := rfl

lemma wf_pos (r : ℝ) (hr : 0 < r) : 0 < wf r := by
  have := gamma_pos r hr
  unfold wf; positivity

lemma hub_pos (r : ℝ) (hr : 0 < r) : 0 < hubAsRatio r := by
  have := gamma_pos r hr
  unfold hubAsRatio; positivity

lemma wf_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt wf (-wf r * ((r + 2) / (r * gamma r))) r := by
  have hg := gamma_pos r hr
  have h7 : HasDerivAt (fun x : ℝ => 7 * x ^ 2) (7 * (2 * r)) r := by
    have := (hasDerivAt_pow 2 r).const_mul 7
    exact this.congr_deriv (by norm_num)
  have hf : HasDerivAt (fun x => gamma x / (7 * x ^ 2)) _ r :=
    (gamma_deriv r).div h7 (by positivity)
  have hfr : gamma r / (7 * r ^ 2) ≠ 0 := by positivity
  have h2 := hf.rpow_const (p := (1 : ℝ) / 3) (Or.inl hfr)
  rw [Real.rpow_sub_one hfr] at h2
  unfold wf
  refine h2.congr_deriv ?_
  have hW : 0 < (gamma r / (7 * r ^ 2)) ^ ((1:ℝ) / 3) := by positivity
  generalize (gamma r / (7 * r ^ 2)) ^ ((1:ℝ) / 3) = W at *
  unfold gamma at *
  field_simp
  ring

lemma q_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => x * hubAsRatio x) (-hubAsRatio r * (r + 3) / gamma r) r := by
  have hg := gamma_pos r hr
  refine ((hasDerivAt_id' r).mul (hub_deriv r hr)).congr_deriv ?_
  unfold gamma at *
  field_simp
  ring

lemma exactIntegrand_contAt (r : ℝ) (hr : 0 < r) : ContinuousAt exactIntegrand r := by
  have hg := gamma_pos r hr
  have h1 := (hub_deriv r hr).continuousAt
  unfold exactIntegrand
  refine h1.mul (ContinuousAt.div (by fun_prop) ?_ ?_)
  · unfold gamma; fun_prop
  · exact (mul_pos hr hg).ne'

lemma exactIntegrand_contOn : ContinuousOn exactIntegrand (Set.Ioi 0) :=
  fun r hr => (exactIntegrand_contAt r hr).continuousWithinAt

lemma integral_deriv (g : ℝ → ℝ) (hgc : ContinuousOn g (Set.Ioi 0)) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => ∫ t in (1 : ℝ)..x, g t) (g r) r := by
  have hsub : Set.uIcc 1 r ⊆ Set.Ioi 0 := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · exact lt_of_lt_of_le one_pos h.1
    · exact lt_of_lt_of_le hr h.1
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hgc.mono hsub).intervalIntegrable
  · exact hgc.stronglyMeasurableAtFilter isOpen_Ioi r hr
  · exact hgc.continuousAt (isOpen_Ioi.mem_nhds hr)

lemma traj_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt trajR
      ((activeMass (trajR r) * ((r + 2) / (r * gamma r))) • limDrift true (trajR r)) r := by
  rw [hasDerivAt_pi]
  intro i
  rw [trajR_eq r, alg r _ _ _ hr (hub_pos r hr) (wf_pos r hr).le i]
  have hq := q_deriv r hr
  have hh := hub_deriv r hr
  have hw := wf_deriv r hr
  have hm := integral_deriv exactIntegrand exactIntegrand_contOn r hr
  fin_cases i <;> simp only [trajR_eq] <;> simp [Dvec]
  · exact hh.congr_deriv (by ring)
  · exact hh.congr_deriv (by ring)
  · exact hw.congr_deriv (by ring)
  · exact hw.congr_deriv (by ring)
  · exact (hq.pow 2).congr_deriv (by push_cast; ring)
  · exact (hq.sub (hq.pow 2)).congr_deriv (by push_cast; ring)
  · exact (hq.sub (hq.pow 2)).congr_deriv (by push_cast; ring)
  · exact hm


lemma anti_of_deriv (f f' : ℝ → ℝ) (hd : ∀ x, 1 ≤ x → HasDerivAt f (f' x) x)
    (hn : ∀ x, 1 < x → f' x ≤ 0) : AntitoneOn f (Set.Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Ici] at hx
    exact (hd x (le_of_lt hx)).hasDerivWithinAt
  · rw [interior_Ici] at hx
    exact hn x hx

lemma hub_anti : AntitoneOn hubAsRatio (Set.Ici 1) := by
  refine anti_of_deriv _ _ (fun x hx => hub_deriv x (by linarith)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have := hub_pos x hx0
  have := gamma_pos x hx0
  have : 0 < (x ^ 2 + 4 * x + 6) / (x * gamma x) := by positivity
  nlinarith

lemma q_anti : AntitoneOn (fun x => x * hubAsRatio x) (Set.Ici 1) := by
  refine anti_of_deriv _ _ (fun x hx => q_deriv x (by linarith)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have := hub_pos x hx0
  have := gamma_pos x hx0
  apply div_nonpos_of_nonpos_of_nonneg _ this.le
  nlinarith

lemma hub_one : hubAsRatio 1 = 1 := by
  simp [hubAsRatio, gamma]; norm_num

lemma wf_one : wf 1 = 1 := by
  simp [wf, gamma]; norm_num

lemma phi_anti : AntitoneOn (fun x => (∫ t in (1 : ℝ)..x, exactIntegrand t) + 2 * hubAsRatio x)
    (Set.Ici 1) := by
  refine anti_of_deriv _ (fun x => exactIntegrand x + 2 * (-hubAsRatio x * ((x ^ 2 + 4 * x + 6) / (x * gamma x))))
    (fun x hx => (integral_deriv exactIntegrand exactIntegrand_contOn x (by linarith)).add
      ((hub_deriv x (by linarith)).const_mul 2)) (fun x hx => ?_)
  have hx0 : (0:ℝ) < x := by linarith
  have h1 := hub_pos x hx0
  have h2 := gamma_pos x hx0
  have : exactIntegrand x + 2 * (-hubAsRatio x * ((x ^ 2 + 4 * x + 6) / (x * gamma x))) =
      -(4 * hubAsRatio x) / (x * gamma x) := by
    unfold exactIntegrand gamma at *
    field_simp
    ring
  rw [this]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith

lemma wf_le_one (r : ℝ) (hr : 1 ≤ r) : wf r ≤ 1 := by
  have hr0 : (0:ℝ) < r := by linarith
  have hg := gamma_pos r hr0
  unfold wf
  apply Real.rpow_le_one (by positivity) _ (by norm_num)
  rw [div_le_one (by positivity)]
  unfold gamma; nlinarith

lemma bounds (r : ℝ) (hr : 1 ≤ r) (i : Fin 8) : 0 ≤ trajR r i ∧ trajR r i ≤ 2 := by
  have hr0 : (0:ℝ) < r := by linarith
  have hh := hub_pos r hr0
  have hh1 : hubAsRatio r ≤ 1 := by
    have := hub_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    rwa [hub_one] at this
  have hq0 : 0 < r * hubAsRatio r := mul_pos hr0 hh
  have hq1 : r * hubAsRatio r ≤ 1 := by
    have := q_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    simp only [hub_one] at this; linarith
  have hw0 := wf_pos r hr0
  have hw1 := wf_le_one r hr
  have hμ0 : 0 ≤ ∫ t in (1 : ℝ)..r, exactIntegrand t := by
    apply intervalIntegral.integral_nonneg hr
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have := hub_pos u hu0
    have := gamma_pos u hu0
    unfold exactIntegrand; positivity
  have hμ2 : (∫ t in (1 : ℝ)..r, exactIntegrand t) + 2 * hubAsRatio r ≤ 2 := by
    have := phi_anti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
    simp only [intervalIntegral.integral_same, hub_one] at this; linarith
  rw [trajR_eq]
  fin_cases i <;> simp <;> constructor <;> nlinarith

lemma am_eq (x : ℝ) : activeMass (trajR x) = 2 * hubAsRatio x + 2 * wf x + 2 * (x * hubAsRatio x) := by
  rw [trajR_eq]; simp [activeMass]; ring

lemma ms_contOn : ContinuousOn (fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x))) (Set.Ioi 0) := by
  intro x hx
  have hx0 : (0:ℝ) < x := hx
  have hg := gamma_pos x hx0
  apply ContinuousAt.continuousWithinAt
  simp only [am_eq]
  have c1 := (hub_deriv x hx0).continuousAt
  have c2 := (wf_deriv x hx0).continuousAt
  have c3 := (q_deriv x hx0).continuousAt
  refine ((c1.const_mul 2).add (c2.const_mul 2) |>.add (c3.const_mul 2)).mul
    (ContinuousAt.div (by fun_prop) ?_ (mul_pos hx0 hg).ne')
  unfold gamma; fun_prop

lemma integral_le_six (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in (1 : ℝ)..R, activeMass (trajR x) * ((x + 2) / (x * gamma x)) ≤ 6 := by
  set g := fun x => activeMass (trajR x) * ((x + 2) / (x * gamma x)) with hgdef
  have hanti : AntitoneOn (fun y => (∫ x in (1 : ℝ)..y, g x) + activeMass (trajR y)) (Set.Ici 1) := by
    refine anti_of_deriv _ (fun y => g y + (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
        + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)))
      (fun y hy => ?_) (fun y hy => ?_)
    · have hy0 : (0:ℝ) < y := by linarith
      have hm : HasDerivAt (fun y => activeMass (trajR y))
          (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
          + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)) y := by
        simp only [am_eq]
        exact (((hub_deriv y hy0).const_mul 2).add ((wf_deriv y hy0).const_mul 2)).add
          ((q_deriv y hy0).const_mul 2)
      exact (integral_deriv g ms_contOn y hy0).add hm
    · have hy0 : (0:ℝ) < y := by linarith
      have h1 := hub_pos y hy0
      have h2 := gamma_pos y hy0
      have h3 := wf_pos y hy0
      have : g y + (2 * (-hubAsRatio y * ((y ^ 2 + 4 * y + 6) / (y * gamma y)))
        + 2 * (-wf y * ((y + 2) / (y * gamma y))) + 2 * (-hubAsRatio y * (y + 3) / gamma y)) =
          -(2 * hubAsRatio y * (y + 2) ^ 2) / (y * gamma y) := by
        simp only [hgdef, am_eq]
        unfold gamma at *
        field_simp
        ring
      rw [this]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ 2 * hubAsRatio y * (y + 2) ^ 2 := by positivity
      linarith
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hR) hR
  simp only [intervalIntegral.integral_same, zero_add, am_eq, hub_one, wf_one] at this
  have hR0 : (0:ℝ) < R := by linarith
  have := hub_pos R hR0
  have := wf_pos R hR0
  have : 0 < R * hubAsRatio R := by positivity
  linarith

end FLHelp_trajprops

open FluidGreedyMatching.CliqueBomb FLHelp_trajprops in
theorem solution :
    (∀ r : ℝ, 1 ≤ r → HasDerivAt trajR
      ((activeMass (trajR r) * ((r + 2) / (r * gamma r))) • limDrift true (trajR r)) r) ∧
    trajR 1 = ![1, 1, 1, 1, 1, 0, 0, 0] ∧
    (∀ r : ℝ, 1 ≤ r → ∀ i, 0 ≤ trajR r i ∧ trajR r i ≤ 2) ∧
    AntitoneOn hubAsRatio (Set.Ici 1) ∧ (∀ r : ℝ, 1 ≤ r → 0 < hubAsRatio r) ∧
    (∀ R : ℝ, 1 ≤ R →
      ∫ x in (1 : ℝ)..R, activeMass (trajR x) * ((x + 2) / (x * gamma x)) ≤ 6) := by
  refine ⟨fun r hr => traj_deriv r (by linarith), ?_, bounds, hub_anti,
    fun r hr => hub_pos r (by linarith), integral_le_six⟩
  rw [trajR_eq, hub_one, wf_one, intervalIntegral.integral_same]
  norm_num
