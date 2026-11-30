-- Prove2me | solution 1 for FreedmanTail.Laplace.theorem_1_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-10-07T12:55:56.663121+00:00
-- url     : https://prove2.me/submissions/c044ecd4-aed6-47d3-97c3-a565b43a3c03

import Mathlib
import Definitions.hex_a8.hex_ac.Def_FreedmanTail_Laplace_Exponents
import Definitions.hex_c1.hex_54.Def_FreedmanTail_Bernstein_PartialSums
import Definitions.hex_e6.hex_7b.Def_FreedmanTail_Laplace_CrossingTime

open MeasureTheory ProbabilityTheory


namespace FreedmanTail.Laplace

/-! ### Real-analysis lemmas -/

/-- `∫_0^1 (1 - t) e^{t y} dt = (e^y - 1 - y) / y²` for `y ≠ 0`. -/
lemma G_integral (y : ℝ) (hy : y ≠ 0) :
    ∫ t in (0:ℝ)..1, (1 - t) * Real.exp (t * y) = (Real.exp y - 1 - y) / y ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 - t) * Real.exp (t * y) / y + Real.exp (t * y) / y ^ 2)
        ((1 - t) * Real.exp (t * y)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t * y) y t := by
      simpa using (hasDerivAt_id t).mul_const y
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * y)) (Real.exp (t * y) * y) t := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h4 := ((h3.mul h2).div_const y).add (h2.div_const (y ^ 2))
    refine h4.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t) * Real.exp (t * y)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [zero_mul, Real.exp_zero, one_mul, sub_self, mul_one, zero_div, zero_add, sub_zero]
  field_simp
  ring

lemma G_mono (y₁ y₂ : ℝ) (h : y₁ ≤ y₂) :
    ∫ t in (0:ℝ)..1, (1 - t) * Real.exp (t * y₁) ≤ ∫ t in (0:ℝ)..1, (1 - t) * Real.exp (t * y₂) := by
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (by linarith [ht.2])
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left h ht.1

/-- Key two-variable inequality: for `s > 0` and `y ≥ -s`,
`s² (e^y - 1 - y) ≥ y² (e^{-s} - 1 + s)`. -/
lemma key_ineq (s y : ℝ) (hs : 0 < s) (hy : -s ≤ y) :
    y ^ 2 * (Real.exp (-s) - 1 + s) ≤ s ^ 2 * (Real.exp y - 1 - y) := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hs0 : s ≠ 0 := hs.ne'
  have hG := G_mono (-s) y hy
  rw [G_integral (-s) (by intro h; apply hs0; linarith), G_integral y hy0] at hG
  have hns : -s ≠ 0 := by intro h; apply hs0; linarith
  have hy2 : 0 < y ^ 2 := by positivity
  have hs2 : 0 < (-s) ^ 2 := by positivity
  rw [div_le_div_iff₀ hs2 hy2] at hG
  have e1 : Real.exp (-s) - 1 - -s = Real.exp (-s) - 1 + s := by ring
  rw [e1] at hG
  linarith

/-- Pointwise inequality: for `λ ≥ 0`, `s > 0`, `t ≥ -s`,
`1 + λ t + t² f(λ s)/s² ≤ e^{λ t}`. -/
lemma pointwise_lower (lam s t : ℝ) (hlam : 0 ≤ lam) (hs : 0 < s) (ht : -s ≤ t) :
    1 + lam * t + t ^ 2 * (f (lam * s) / s ^ 2) ≤ Real.exp (lam * t) := by
  rcases hlam.eq_or_lt with h0 | hpos
  · subst h0; simp [f]
  have hk := key_ineq (lam * s) (lam * t) (by positivity)
    (by have := mul_le_mul_of_nonneg_left ht hpos.le; linarith)
  have hf : f (lam * s) = Real.exp (-(lam * s)) - 1 + lam * s := rfl
  rw [hf]
  have hs2 : 0 < s ^ 2 := by positivity
  rw [← sub_nonneg]
  have : Real.exp (lam * t) - (1 + lam * t + t ^ 2 * ((Real.exp (-(lam * s)) - 1 + lam * s) / s ^ 2))
      = (lam ^ 2 * s ^ 2 * (Real.exp (lam * t) - 1 - lam * t)
          - (lam * t) ^ 2 * (Real.exp (-(lam * s)) - 1 + lam * s)) / (lam ^ 2 * s ^ 2) := by
    field_simp
    ring
  rw [this]
  apply div_nonneg _ (by positivity)
  have : (lam * s) ^ 2 * (Real.exp (lam * t) - 1 - lam * t)
      = lam ^ 2 * s ^ 2 * (Real.exp (lam * t) - 1 - lam * t) := by ring
  linarith

/-- The Case-1 real inequality: for `a ≥ 0`, `λ ≥ 0`,
`(1 + a) exp(a (e^{-λ} - 1)) ≤ 1 + a e^{-λ (1 + a)}`. -/
lemma case1_real (a : ℝ) (ha : 0 ≤ a) (lam : ℝ) (hlam : 0 ≤ lam) :
    (1 + a) * Real.exp (a * (Real.exp (-lam) - 1)) ≤ 1 + a * Real.exp (-(lam * (1 + a))) := by
  let φ : ℝ → ℝ := fun x => 1 + a * Real.exp (-(x * (1 + a))) - (1 + a) * Real.exp (a * (Real.exp (-x) - 1))
  have hd : ∀ x, HasDerivAt φ
      (a * (Real.exp (-(x * (1 + a))) * (-(1 + a)))
        - (1 + a) * (Real.exp (a * (Real.exp (-x) - 1)) * (a * (Real.exp (-x) * (-1))))) x := by
    intro x
    have hA : HasDerivAt (fun x : ℝ => -(x * (1 + a))) (-(1 + a)) x := by
      exact (((hasDerivAt_id' (x := x)).mul_const (1 + a)).neg).congr_deriv (by ring)
    have hB : HasDerivAt (fun x : ℝ => Real.exp (-(x * (1 + a))))
        (Real.exp (-(x * (1 + a))) * (-(1 + a))) x := hA.exp
    have hC : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have hD : HasDerivAt (fun x : ℝ => a * (Real.exp (-x) - 1)) (a * (Real.exp (-x) * (-1))) x :=
      (hC.sub_const 1).const_mul a
    have hE : HasDerivAt (fun x : ℝ => Real.exp (a * (Real.exp (-x) - 1)))
        (Real.exp (a * (Real.exp (-x) - 1)) * (a * (Real.exp (-x) * (-1)))) x := hD.exp
    exact ((hB.const_mul a).const_add 1).sub (hE.const_mul (1 + a))
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hx
      rw [(hd x).deriv]
      have key : Real.exp (-(x * (1 + a))) ≤ Real.exp (a * (Real.exp (-x) - 1)) * Real.exp (-x) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.add_one_le_exp (-x)]
      have : a * (Real.exp (-(x * (1 + a))) * (-(1 + a)))
          - (1 + a) * (Real.exp (a * (Real.exp (-x) - 1)) * (a * (Real.exp (-x) * (-1))))
          = a * (1 + a) * (Real.exp (a * (Real.exp (-x) - 1)) * Real.exp (-x)
              - Real.exp (-(x * (1 + a)))) := by ring
      rw [this]
      apply mul_nonneg (by positivity)
      linarith
  have h0 : φ 0 = 0 := by simp [φ]
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hlam) hlam
  rw [h0] at this
  simp only [φ] at this
  linarith

/-- Combining: for `m ≥ 0`, `λ ≥ 0`,
`exp(f(λ) m) ≤ exp(λ m) (1 - λ m + κ (m + m²))`, `κ = f(λ(1+m))/(1+m)²`. -/
lemma final_real (m lam : ℝ) (hm : 0 ≤ m) (hlam : 0 ≤ lam) :
    Real.exp (f lam * m) ≤
      Real.exp (lam * m) * (1 - lam * m + (f (lam * (1 + m)) / (1 + m) ^ 2) * (m + m ^ 2)) := by
  have hR := case1_real m hm lam hlam
  have hf1 : f lam = Real.exp (-lam) - 1 + lam := rfl
  have hf2 : f (lam * (1 + m)) = Real.exp (-(lam * (1 + m))) - 1 + lam * (1 + m) := rfl
  have h1m : 0 < 1 + m := by linarith
  have e1 : Real.exp (f lam * m) = Real.exp (lam * m) * Real.exp (m * (Real.exp (-lam) - 1)) := by
    rw [← Real.exp_add, hf1]; congr 1; ring
  have e2 : 1 - lam * m + (f (lam * (1 + m)) / (1 + m) ^ 2) * (m + m ^ 2)
      = (1 + m * Real.exp (-(lam * (1 + m)))) / (1 + m) := by
    rw [hf2]
    field_simp
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [le_div_iff₀ h1m]
  linarith


/-! ### Conditional version of (3.7) -/

section Conditional

noncomputable def kap (lam v : ℝ) : ℝ := f (lam * (1 + v)) / (1 + v) ^ 2
noncomputable def coefA (lam v : ℝ) : ℝ := Real.exp (lam * v) * (1 - lam * v + kap lam v * v ^ 2)
noncomputable def coefB (lam v : ℝ) : ℝ := Real.exp (lam * v) * (lam - 2 * kap lam v * v)
noncomputable def coefC (lam v : ℝ) : ℝ := Real.exp (lam * v) * kap lam v

lemma measurable_kap (lam : ℝ) : Measurable (kap lam) := by
  unfold kap f; fun_prop

lemma measurable_coefA (lam : ℝ) : Measurable (coefA lam) := by
  unfold coefA; have := measurable_kap lam; fun_prop

lemma measurable_coefB (lam : ℝ) : Measurable (coefB lam) := by
  unfold coefB; have := measurable_kap lam; fun_prop

lemma measurable_coefC (lam : ℝ) : Measurable (coefC lam) := by
  unfold coefC; have := measurable_kap lam; fun_prop

lemma continuousOn_kap (lam : ℝ) : ContinuousOn (kap lam) (Set.Icc 0 1) := by
  unfold kap f
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro v hv
  have := hv.1
  positivity

lemma continuousOn_coefA (lam : ℝ) : ContinuousOn (coefA lam) (Set.Icc 0 1) := by
  unfold coefA
  have := continuousOn_kap lam
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.add (by fun_prop)
  exact this.mul (by fun_prop)

lemma continuousOn_coefB (lam : ℝ) : ContinuousOn (coefB lam) (Set.Icc 0 1) := by
  unfold coefB
  have := continuousOn_kap lam
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.sub (by fun_prop)
  exact (continuousOn_const.mul this).mul continuousOn_id

lemma continuousOn_coefC (lam : ℝ) : ContinuousOn (coefC lam) (Set.Icc 0 1) := by
  unfold coefC
  exact ContinuousOn.mul (by fun_prop) (continuousOn_kap lam)

lemma bound_of_continuousOn {φ : ℝ → ℝ} (h : ContinuousOn φ (Set.Icc 0 1)) :
    ∃ C, ∀ v ∈ Set.Icc (0:ℝ) 1, |φ v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨C, fun v hv => by simpa [Real.norm_eq_abs] using hC v hv⟩

/-- Conditional form of (3.7) for a bounded increment: if `|Y| ≤ 1` a.s. and `E[Y | G] = 0`,
then `exp(f(λ) Var[Y | G]) ≤ E[exp(λ Y) | G]` a.s. -/
theorem cond_ineq_3_7 {Ω : Type*} (G : MeasurableSpace Ω) {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ m0) (Y : Ω → ℝ)
    (hY_meas : AEStronglyMeasurable Y P)
    (hY_bdd : ∀ᵐ ω ∂P, |Y ω| ≤ 1)
    (hY_mart : P[Y | G] =ᵐ[P] 0)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    (fun ω => Real.exp (f lam * condVar G Y P ω)) ≤ᵐ[P] P[fun ω => Real.exp (lam * Y ω) | G] := by
  have hVmeas : StronglyMeasurable[G] (condVar G Y P) := stronglyMeasurable_condVar
  have hVmeas' : Measurable (condVar G Y P) := (hVmeas.mono hG).measurable
  have hY_L2 : MemLp Y 2 P := by
    apply MemLp.of_bound hY_meas 1
    filter_upwards [hY_bdd] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have hY_int : Integrable Y P := hY_L2.integrable one_le_two
  have hY2_int : Integrable (Y ^ 2) P := hY_L2.integrable_sq
  have hY2_bdd : ∀ᵐ ω ∂P, (Y ^ 2) ω ≤ 1 := by
    filter_upwards [hY_bdd] with ω hω
    simp only [Pi.pow_apply]
    nlinarith [abs_le.mp hω]
  have hV_eq : condVar G Y P =ᵐ[P] P[Y ^ 2 | G] := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hG hY_L2, hY_mart] with ω h1 h2
    rw [h1]
    simp only [Pi.sub_apply, Pi.pow_apply, h2, Pi.zero_apply]
    ring
  have hV_nonneg : ∀ᵐ ω ∂P, 0 ≤ condVar G Y P ω := by
    filter_upwards [hV_eq, condExp_nonneg (m := G) (μ := P) (f := Y ^ 2)
      (Filter.Eventually.of_forall fun ω => by simp only [Pi.pow_apply]; positivity)] with ω h1 h2
    rw [h1]; exact h2
  have hV_le : ∀ᵐ ω ∂P, condVar G Y P ω ≤ 1 := by
    have h := condExp_mono (m := G) hY2_int (integrable_const (1:ℝ)) hY2_bdd
    rw [condExp_const hG] at h
    filter_upwards [hV_eq, h] with ω h1 h2
    rw [h1]; exact h2
  set V := condVar G Y P with hVdef
  -- bounds for the coefficient functions
  obtain ⟨CA, hCA⟩ := bound_of_continuousOn (continuousOn_coefA lam)
  obtain ⟨CB, hCB⟩ := bound_of_continuousOn (continuousOn_coefB lam)
  obtain ⟨CC, hCC⟩ := bound_of_continuousOn (continuousOn_coefC lam)
  have hVIcc : ∀ᵐ ω ∂P, V ω ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hV_nonneg, hV_le] with ω h1 h2
    exact ⟨h1, h2⟩
  -- the three pieces
  let gA : Ω → ℝ := fun ω => coefA lam (V ω)
  let gB : Ω → ℝ := fun ω => coefB lam (V ω)
  let gC : Ω → ℝ := fun ω => coefC lam (V ω)
  have hgA_meas : StronglyMeasurable[G] gA :=
    ((measurable_coefA lam).comp hVmeas.measurable).stronglyMeasurable
  have hgB_meas : StronglyMeasurable[G] gB :=
    ((measurable_coefB lam).comp hVmeas.measurable).stronglyMeasurable
  have hgC_meas : StronglyMeasurable[G] gC :=
    ((measurable_coefC lam).comp hVmeas.measurable).stronglyMeasurable
  have hgA_int : Integrable gA P := by
    apply Integrable.of_bound (C := CA) (hgA_meas.mono hG).aestronglyMeasurable
    filter_upwards [hVIcc] with ω hω
    simpa [Real.norm_eq_abs] using hCA _ hω
  have hgBY_int : Integrable (gB * Y) P := by
    apply Integrable.of_bound (C := |CB|) ((hgB_meas.mono hG).aestronglyMeasurable.mul hY_meas)
    filter_upwards [hVIcc, hY_bdd] with ω hω hY
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    calc |gB ω| * |Y ω| ≤ CB * 1 := by
          apply mul_le_mul (hCB _ hω) hY (abs_nonneg _) ((abs_nonneg _).trans (hCB _ hω))
      _ ≤ |CB| := by rw [mul_one]; exact le_abs_self _
  have hgCY_int : Integrable (gC * Y ^ 2) P := by
    apply Integrable.of_bound (C := |CC|)
      ((hgC_meas.mono hG).aestronglyMeasurable.mul (hY_meas.pow 2))
    filter_upwards [hVIcc, hY2_bdd] with ω hω hY
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ (Y ^ 2) ω := by simp only [Pi.pow_apply]; positivity
    calc |gC ω| * |(Y ^ 2) ω| ≤ CC * 1 := by
          rw [abs_of_nonneg h0]
          apply mul_le_mul (hCC _ hω) hY h0 ((abs_nonneg _).trans (hCC _ hω))
      _ ≤ |CC| := by rw [mul_one]; exact le_abs_self _
  let g : Ω → ℝ := gA + gB * Y + gC * Y ^ 2
  have hg_int : Integrable g P := (hgA_int.add hgBY_int).add hgCY_int
  have hexp_int : Integrable (fun ω => Real.exp (lam * Y ω)) P := by
    apply Integrable.of_bound (C := Real.exp lam)
    · exact (Real.continuous_exp.comp_aestronglyMeasurable (hY_meas.const_mul lam))
    · filter_upwards [hY_bdd] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc lam * Y ω ≤ lam * 1 := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hω) hlam
        _ = lam := mul_one lam
  -- pointwise minorant
  have hg_le : g ≤ᵐ[P] fun ω => Real.exp (lam * Y ω) := by
    filter_upwards [hV_nonneg, hY_bdd] with ω hV hY
    have hY1 : -1 ≤ Y ω := (abs_le.mp hY).1
    have hp := pointwise_lower lam (1 + V ω) (Y ω - V ω) hlam (by linarith) (by linarith)
    have e : Real.exp (lam * Y ω) = Real.exp (lam * V ω) * Real.exp (lam * (Y ω - V ω)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [g, gA, gB, gC, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, coefA, coefB, coefC, kap]
    rw [e]
    have : Real.exp (lam * V ω) * (1 - lam * V ω + f (lam * (1 + V ω)) / (1 + V ω) ^ 2 * V ω ^ 2)
        + Real.exp (lam * V ω) * (lam - 2 * (f (lam * (1 + V ω)) / (1 + V ω) ^ 2) * V ω) * Y ω
        + Real.exp (lam * V ω) * (f (lam * (1 + V ω)) / (1 + V ω) ^ 2) * Y ω ^ 2
        = Real.exp (lam * V ω) *
          (1 + lam * (Y ω - V ω) + (Y ω - V ω) ^ 2 * (f (lam * (1 + V ω)) / (1 + V ω) ^ 2)) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
  -- conditional expectation of the minorant
  have hcond_g : P[g | G] =ᵐ[P] gA + gC * V := by
    have h1 := condExp_add (m := G) (hgA_int.add hgBY_int) hgCY_int
    have h2 := condExp_add (m := G) hgA_int hgBY_int
    have h3 : P[gA | G] = gA := condExp_of_stronglyMeasurable hG hgA_meas hgA_int
    have h4 := condExp_mul_of_stronglyMeasurable_left (μ := P) hgB_meas hgBY_int hY_int
    have h5 := condExp_mul_of_stronglyMeasurable_left (μ := P) hgC_meas hgCY_int hY2_int
    filter_upwards [h1, h2, h4, h5, hY_mart, hV_eq] with ω e1 e2 e4 e5 e6 e7
    simp only [g] at e1 ⊢
    rw [e1, Pi.add_apply, e2, Pi.add_apply, h3, e4, e5]
    simp only [Pi.add_apply, Pi.mul_apply, e6, Pi.zero_apply, mul_zero, add_zero]
    rw [e7]
  have hfinal : ∀ᵐ ω ∂P, Real.exp (f lam * V ω) ≤ (gA + gC * V) ω := by
    filter_upwards [hV_nonneg] with ω hV
    have := final_real (V ω) lam hV hlam
    simp only [Pi.add_apply, Pi.mul_apply, gA, gC, coefA, coefC, kap]
    calc Real.exp (f lam * V ω)
        ≤ Real.exp (lam * V ω) * (1 - lam * V ω + f (lam * (1 + V ω)) / (1 + V ω) ^ 2 * (V ω + V ω ^ 2)) := this
      _ = _ := by ring
  have hmono := condExp_mono (m := G) hg_int hexp_int hg_le
  filter_upwards [hfinal, hcond_g, hmono] with ω h1 h2 h3
  rw [← h2] at h1
  exact h1.trans h3

end Conditional


/-! ### The exponential submartingale and Proposition (3.6) -/

section Submartingale

open FreedmanTail.Bernstein

lemma f_nonneg (lam : ℝ) (hlam : 0 ≤ lam) : 0 ≤ f lam := by
  unfold f; linarith [Real.add_one_le_exp (-lam)]

lemma S_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    S X (k + 1) ω = S X k ω + X (k + 1) ω := by
  unfold S; rw [Finset.sum_Icc_succ_top (by omega)]

lemma T_succ {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (k : ℕ) (ω : Ω) :
    T ℱ X P (k + 1) ω = T ℱ X P k ω + V ℱ X P (k + 1) ω := by
  unfold T; rw [Finset.sum_Icc_succ_top (by omega)]

/-- The exponential process `R_λ(T_n, S_n)` is a submartingale. -/
theorem R_submartingale {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Submartingale (fun n ω => R lam (T ℱ X P n ω) (S X n ω)) ℱ P := by
  set M : ℕ → Ω → ℝ := fun n ω => R lam (T ℱ X P n ω) (S X n ω) with hM
  have hf0 := f_nonneg lam hlam
  -- a.e. bounds on all increments and conditional variances
  have hV : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, 0 ≤ V ℱ X P n ω ∧ V ℱ X P n ω ≤ 1 := by
    intro n hn
    have hYm : AEStronglyMeasurable (X n) P := ((hX_meas n hn).mono (ℱ.le n)).aestronglyMeasurable
    have hL2 : MemLp (X n) 2 P := by
      apply MemLp.of_bound hYm 1
      filter_upwards [hX_bdd n hn] with ω hω
      simpa [Real.norm_eq_abs] using hω
    have h2int : Integrable (X n ^ 2) P := hL2.integrable_sq
    have h2bdd : ∀ᵐ ω ∂P, (X n ^ 2) ω ≤ 1 := by
      filter_upwards [hX_bdd n hn] with ω hω
      simp only [Pi.pow_apply]
      nlinarith [abs_le.mp hω]
    have hV_eq : V ℱ X P n =ᵐ[P] P[X n ^ 2 | ℱ (n - 1)] := by
      filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le (n - 1)) hL2, hX_mart n hn]
        with ω h1 h2
      unfold V
      rw [h1]
      simp only [Pi.sub_apply, Pi.pow_apply, h2, Pi.zero_apply]
      ring
    have hmono := condExp_mono (m := ℱ (n - 1)) h2int (integrable_const (1:ℝ)) h2bdd
    rw [condExp_const (ℱ.le (n - 1))] at hmono
    filter_upwards [hV_eq, hmono, condExp_nonneg (m := ℱ (n - 1)) (μ := P) (f := X n ^ 2)
      (Filter.Eventually.of_forall fun ω => by simp only [Pi.pow_apply]; positivity)]
      with ω h1 h2 h3
    rw [h1]
    exact ⟨h3, h2⟩
  have hall : ∀ᵐ ω ∂P, ∀ i, 1 ≤ i → (|X i ω| ≤ 1 ∧ 0 ≤ V ℱ X P i ω ∧ V ℱ X P i ω ≤ 1) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 1 ≤ i
    · filter_upwards [hX_bdd i hi, hV i hi] with ω h1 h2
      exact fun _ => ⟨h1, h2⟩
    · exact Filter.Eventually.of_forall fun ω h => absurd h hi
  -- adaptedness
  have hS : ∀ n, StronglyMeasurable[ℱ n] (S X n) := by
    intro n
    unfold S
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have := Finset.mem_Icc.mp hi
    exact (hX_meas i this.1).mono (ℱ.mono this.2)
  have hT : ∀ n, StronglyMeasurable[ℱ n] (T ℱ X P n) := by
    intro n
    unfold T
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    have := Finset.mem_Icc.mp hi
    exact (stronglyMeasurable_condVar).mono (ℱ.mono (by omega))
  have hadp : StronglyAdapted ℱ M := by
    intro n
    show StronglyMeasurable[ℱ n] (fun ω => Real.exp (lam * S X n ω - f lam * T ℱ X P n ω))
    exact Real.continuous_exp.comp_stronglyMeasurable (((hS n).const_mul lam).sub ((hT n).const_mul (f lam)))
  -- integrability
  have hint : ∀ n, Integrable (M n) P := by
    intro n
    apply Integrable.of_bound (C := Real.exp (lam * n)) ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
    filter_upwards [hall] with ω hω
    simp only [M, R]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hSle : S X n ω ≤ n := by
      unfold S
      calc ∑ i ∈ Finset.Icc 1 n, X i ω ≤ ∑ i ∈ Finset.Icc 1 n, (1:ℝ) := by
            apply Finset.sum_le_sum
            intro i hi
            exact (le_abs_self _).trans (hω i (Finset.mem_Icc.mp hi).1).1
        _ = n := by simp
    have hT0 : 0 ≤ T ℱ X P n ω := by
      unfold T
      apply Finset.sum_nonneg
      intro i hi
      exact (hω i (Finset.mem_Icc.mp hi).1).2.1
    nlinarith
  -- one-step inequality
  have hstep : ∀ n, M n ≤ᵐ[P] P[M (n + 1) | ℱ n] := by
    intro n
    have hn1 : 1 ≤ n + 1 := by omega
    have hVn : V ℱ X P (n + 1) = condVar (ℱ n) (X (n + 1)) P := by
      unfold V; simp
    set E1 : Ω → ℝ := fun ω => Real.exp (-(f lam * V ℱ X P (n + 1) ω)) with hE1
    set E2 : Ω → ℝ := fun ω => Real.exp (lam * X (n + 1) ω) with hE2
    have hsplit : M (n + 1) = (M n * E1) * E2 := by
      funext ω
      simp only [M, R, E1, E2, Pi.mul_apply, S_succ, T_succ]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hE1_meas : StronglyMeasurable[ℱ n] E1 := by
      rw [hE1, hVn]
      exact Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_condVar.const_mul (f lam)).neg)
    have hE2_int : Integrable E2 P := by
      apply Integrable.of_bound (C := Real.exp lam)
      · exact Real.continuous_exp.comp_aestronglyMeasurable
          (((hX_meas (n + 1) hn1).mono (ℱ.le _)).aestronglyMeasurable.const_mul lam)
      · filter_upwards [hX_bdd (n + 1) hn1] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        calc lam * X (n + 1) ω ≤ lam * 1 :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hlam
          _ = lam := mul_one lam
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) ((hadp n).mul hE1_meas)
      (hsplit ▸ hint (n + 1)) hE2_int
    have hmart' : P[X (n + 1) | ℱ n] =ᵐ[P] 0 := by
      have := hX_mart (n + 1) hn1
      simpa using this
    have hc37 := cond_ineq_3_7 (ℱ n) (ℱ.le n) (X (n + 1))
      ((hX_meas (n + 1) hn1).mono (ℱ.le _)).aestronglyMeasurable (hX_bdd (n + 1) hn1) hmart' lam hlam
    rw [hsplit]
    filter_upwards [hpull, hc37] with ω h1 h2
    rw [h1]
    simp only [Pi.mul_apply]
    have hpos : 0 ≤ M n ω * E1 ω := by
      simp only [M, R, E1]; positivity
    calc M n ω = M n ω * E1 ω * Real.exp (f lam * condVar (ℱ n) (X (n + 1)) P ω) := by
          simp only [E1, hVn]
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ ≤ M n ω * E1 ω * P[E2 | ℱ n] ω := mul_le_mul_of_nonneg_left h2 hpos
  exact submartingale_nat hadp hint hstep

theorem proposition_3_6_core {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (σ : Ω → WithTop ℕ) (hσ : IsStoppingTime ℱ σ) (hσ_bdd : ∃ N : ℕ, ∀ ω, σ ω ≤ N)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    1 ≤ ∫ ω, R lam (T ℱ X P ((σ ω).untopD 0) ω) (S X ((σ ω).untopD 0) ω) ∂P := by
  obtain ⟨N, hN⟩ := hσ_bdd
  have hsub := R_submartingale P ℱ X hX_meas hX_bdd hX_mart lam hlam
  set M : ℕ → Ω → ℝ := fun n ω => R lam (T ℱ X P n ω) (S X n ω) with hM
  have h0 : IsStoppingTime ℱ (fun _ => ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const ℱ 0
  have hle : (fun _ => ((0 : ℕ) : WithTop ℕ)) ≤ σ := fun ω => by simp
  have key := hsub.expected_stoppedValue_mono h0 hσ hle hN
  have hM0 : ∫ ω, stoppedValue M (fun _ => ((0 : ℕ) : WithTop ℕ)) ω ∂P = 1 := by
    change ∫ ω, M 0 ω ∂P = 1
    simp [M, R, S, T]
  have hEq : (fun ω => stoppedValue M σ ω) =
      fun ω => R lam (T ℱ X P ((σ ω).untopD 0) ω) (S X ((σ ω).untopD 0) ω) := by
    funext ω
    have hne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hN ω)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    simp only [stoppedValue, M, ← hk]
    rfl
  rw [hM0] at key
  rw [← hEq]
  exact key

end Submartingale


/-! ### The crossing time and the display in (4.2) -/

section Display

open FreedmanTail.Bernstein

lemma S_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n)) (n : ℕ) :
    StronglyMeasurable[ℱ n] (S X n) := by
  unfold S
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have := Finset.mem_Icc.mp hi
  exact (hX_meas i this.1).mono (ℱ.mono this.2)

lemma T_stronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    StronglyMeasurable[ℱ n] (T ℱ X P n) := by
  unfold T
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have := Finset.mem_Icc.mp hi
  exact (stronglyMeasurable_condVar).mono (ℱ.mono (by omega))

lemma S_lt_of_lt_tau {Ω : Type*} (a : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ)
    (hk : (k : WithTop ℕ) < tau a X ω) : S X k ω < a := by
  classical
  unfold tau at hk
  split_ifs at hk with h
  · have hk' : k < Nat.find h := by exact_mod_cast hk
    have := Nat.find_min h hk'
    push_neg at this
    exact this
  · by_contra hcon
    push_neg at hcon
    exact h ⟨k, hcon⟩

theorem S_le_add_one_of_le_tau_core {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, (n : WithTop ℕ) ≤ tau a X ω → S X n ω ≤ a + 1 := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, |X (n + 1) ω| ≤ 1 := by
    rw [ae_all_iff]
    intro n
    exact hX_bdd (n + 1) (by omega)
  filter_upwards [hall] with ω hω
  intro n hn
  cases n with
  | zero =>
    simp [S]
    linarith
  | succ k =>
    have hk : (k : WithTop ℕ) < tau a X ω := by
      calc (k : WithTop ℕ) < ((k + 1 : ℕ) : WithTop ℕ) := by exact_mod_cast Nat.lt_succ_self k
        _ ≤ tau a X ω := hn
    have h1 := S_lt_of_lt_tau a X ω k hk
    have h2 := hω k
    rw [S_succ]
    have := (abs_le.mp h2).2
    linarith

lemma tau_le_iff {Ω : Type*} (a : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    tau a X ω ≤ n ↔ ∃ k ≤ n, a ≤ S X k ω := by
  classical
  unfold tau
  split_ifs with hex
  · constructor
    · intro h
      exact (Nat.find_le_iff hex n).mp (by exact_mod_cast h)
    · intro h
      exact_mod_cast (Nat.find_le_iff hex n).mpr h
  · constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨k, _, hk⟩; exact absurd ⟨k, hk⟩ hex

lemma tau_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω} (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n)) (a : ℝ) :
    IsStoppingTime ℱ (tau a X) := by
  intro n
  show MeasurableSet[ℱ n] {ω | tau a X ω ≤ (n : WithTop ℕ)}
  have : {ω | tau a X ω ≤ (n : WithTop ℕ)} = ⋃ k ∈ Finset.range (n + 1), {ω | a ≤ S X k ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, tau_le_iff]
    constructor
    · rintro ⟨k, hk, hp⟩; exact ⟨k, by omega, hp⟩
    · rintro ⟨k, hk, hp⟩; exact ⟨k, by omega, hp⟩
  rw [this]
  apply Finset.measurableSet_biUnion
  intro k hk
  have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
  exact measurableSet_le measurable_const
    ((S_stronglyMeasurable ℱ X hX_meas k).mono (ℱ.mono hk')).measurable

lemma V_ae_bounds {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (n : ℕ) (hn : 1 ≤ n) : ∀ᵐ ω ∂P, 0 ≤ V ℱ X P n ω ∧ V ℱ X P n ω ≤ 1 := by
  have hYm : AEStronglyMeasurable (X n) P := ((hX_meas n hn).mono (ℱ.le n)).aestronglyMeasurable
  have hL2 : MemLp (X n) 2 P := by
    apply MemLp.of_bound hYm 1
    filter_upwards [hX_bdd n hn] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have h2int : Integrable (X n ^ 2) P := hL2.integrable_sq
  have h2bdd : ∀ᵐ ω ∂P, (X n ^ 2) ω ≤ 1 := by
    filter_upwards [hX_bdd n hn] with ω hω
    simp only [Pi.pow_apply]
    nlinarith [abs_le.mp hω]
  have hV_eq : V ℱ X P n =ᵐ[P] P[X n ^ 2 | ℱ (n - 1)] := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le (n - 1)) hL2, hX_mart n hn]
      with ω h1 h2
    unfold V
    rw [h1]
    simp only [Pi.sub_apply, Pi.pow_apply, h2, Pi.zero_apply]
    ring
  have hmono := condExp_mono (m := ℱ (n - 1)) h2int (integrable_const (1:ℝ)) h2bdd
  rw [condExp_const (ℱ.le (n - 1))] at hmono
  filter_upwards [hV_eq, hmono, condExp_nonneg (m := ℱ (n - 1)) (μ := P) (f := X n ^ 2)
    (Filter.Eventually.of_forall fun ω => by simp only [Pi.pow_apply]; positivity)]
    with ω h1 h2 h3
  rw [h1]
  exact ⟨h3, h2⟩

lemma T_ae_nonneg {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ T ℱ X P k ω := by
  have hall : ∀ᵐ ω ∂P, ∀ i, 1 ≤ i → 0 ≤ V ℱ X P i ω := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 1 ≤ i
    · filter_upwards [V_ae_bounds P ℱ X hX_meas hX_bdd hX_mart i hi] with ω h
      exact fun _ => h.1
    · exact Filter.Eventually.of_forall fun ω h => absurd h hi
  filter_upwards [hall] with ω hω
  intro k
  unfold T
  apply Finset.sum_nonneg
  intro i hi
  exact hω i (Finset.mem_Icc.mp hi).1

theorem proof_4_2_display_core {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    1 ≤ ∫ ω, R lam (T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)
        (S X ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω) ∂P ∧
    ∫ ω, R lam (T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)
        (S X ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω) ∂P ≤
      Real.exp (lam * (a + 1)) *
        ∫ ω, Real.exp (-(f lam * T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)) ∂P := by
  set σ : Ω → WithTop ℕ := fun ω => min (tau a X ω) (n : WithTop ℕ) with hσdef
  have hσ : IsStoppingTime ℱ σ := (tau_isStoppingTime ℱ X hX_meas a).min_const n
  have hσN : ∀ ω, σ ω ≤ n := fun ω => min_le_right _ _
  have hsub := R_submartingale P ℱ X hX_meas hX_bdd hX_mart lam hlam.le
  set M : ℕ → Ω → ℝ := fun n ω => R lam (T ℱ X P n ω) (S X n ω) with hM
  set U : ℕ → Ω → ℝ := fun n ω => Real.exp (-(f lam * T ℱ X P n ω)) with hU
  have hσk : ∀ ω, ∃ k : ℕ, σ ω = k ∧ k ≤ n := by
    intro ω
    have hne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    refine ⟨k, hk.symm, ?_⟩
    have := hσN ω
    rw [← hk] at this
    have h2 : ((k : ℕ) : WithTop ℕ) ≤ ((n : ℕ) : WithTop ℕ) := this
    exact_mod_cast h2
  have hEqM : (fun ω => R lam (T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)
      (S X ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)) = stoppedValue M σ := by
    funext ω
    obtain ⟨k, hk, _⟩ := hσk ω
    have hk' : min (tau a X ω) (n : WithTop ℕ) = k := hk
    simp only [stoppedValue, M, hk, hk']
    rfl
  have hEqM' : (fun ω => R lam (T ℱ X P ((σ ω).untopD 0) ω) (S X ((σ ω).untopD 0) ω))
      = stoppedValue M σ := by
    funext ω
    obtain ⟨k, hk, _⟩ := hσk ω
    simp only [stoppedValue, M, hk]
    rfl
  have hEqU : (fun ω => Real.exp (-(f lam * T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)))
      = stoppedValue U σ := by
    funext ω
    obtain ⟨k, hk, _⟩ := hσk ω
    have hk' : min (tau a X ω) (n : WithTop ℕ) = k := hk
    simp only [stoppedValue, U, hk, hk']
    rfl
  have hM_int : Integrable (stoppedValue M σ) P := hsub.integrable_stoppedValue hσ hσN
  have hf0 := f_nonneg lam hlam.le
  have hU_int : Integrable (stoppedValue U σ) P := by
    apply integrable_stoppedValue ℕ hσ _ hσN
    intro k
    apply Integrable.of_bound (C := 1)
    · exact ((Real.continuous_exp.comp_stronglyMeasurable
        (((T_stronglyMeasurable ℱ X P k).const_mul (f lam)).neg)).mono (ℱ.le k)).aestronglyMeasurable
    · filter_upwards [T_ae_nonneg P ℱ X hX_meas hX_bdd hX_mart] with ω hω
      simp only [U, Real.norm_eq_abs]
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      have := mul_nonneg hf0 (hω k)
      linarith
  have h1 : 1 ≤ ∫ ω, stoppedValue M σ ω ∂P := by
    have := proposition_3_6_core P ℱ X hX_meas hX_bdd hX_mart σ hσ ⟨n, hσN⟩ lam hlam.le
    rwa [hEqM'] at this
  have h2 : ∫ ω, stoppedValue M σ ω ∂P ≤ Real.exp (lam * (a + 1)) * ∫ ω, stoppedValue U σ ω ∂P := by
    rw [← integral_const_mul]
    apply integral_mono_ae hM_int (hU_int.const_mul _)
    filter_upwards [S_le_add_one_of_le_tau_core P X hX_bdd a ha] with ω hω
    obtain ⟨k, hk, _⟩ := hσk ω
    have hkτ : (k : WithTop ℕ) ≤ tau a X ω := by rw [← hk]; exact min_le_left _ _
    have hS := hω k hkτ
    simp only [stoppedValue, hk]
    change R lam (T ℱ X P k ω) (S X k ω) ≤ Real.exp (lam * (a + 1)) * Real.exp (-(f lam * T ℱ X P k ω))
    unfold R
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hS hlam.le
    linarith
  rw [hEqM, hEqU]
  exact ⟨h1, h2⟩

end Display


/-! ### Theorem (1.8) -/

section Goal

open FreedmanTail.Bernstein Filter Topology

lemma min_tau_eq_coe {Ω : Type*} (a : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    ∃ k : ℕ, min (tau a X ω) (n : WithTop ℕ) = k ∧ k ≤ n := by
  have hle : min (tau a X ω) (n : WithTop ℕ) ≤ (n : WithTop ℕ) := min_le_right _ _
  have hne : min (tau a X ω) (n : WithTop ℕ) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  refine ⟨k, hk.symm, ?_⟩
  rw [← hk] at hle
  have h2 : ((k : ℕ) : WithTop ℕ) ≤ ((n : ℕ) : WithTop ℕ) := hle
  exact_mod_cast h2

/-- The stopped intrinsic time, pushed to `ℝ≥0∞`, is the `(n+1)`-st partial sum of the series
defining `W_a`. -/
lemma ofReal_T_stopped {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hV : ∀ i, 1 ≤ i → 0 ≤ V ℱ X P i ω) (n : ℕ) :
    ENNReal.ofReal (T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω) =
      ∑ i ∈ Finset.range (n + 1),
        (if 1 ≤ i ∧ ((i : WithTop ℕ) ≤ tau a X ω) then ENNReal.ofReal (V ℱ X P i ω) else 0) := by
  classical
  obtain ⟨k, hk, hkn⟩ := min_tau_eq_coe a X ω n
  have hk' : (min (tau a X ω) (n : WithTop ℕ)).untopD 0 = k := by rw [hk]; rfl
  rw [hk']
  unfold T
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hV i (Finset.mem_Icc.mp hi).1)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  have key : i ≤ k ↔ ((i : WithTop ℕ) ≤ tau a X ω ∧ i ≤ n) := by
    constructor
    · intro h
      have h' : (i : WithTop ℕ) ≤ min (tau a X ω) (n : WithTop ℕ) := by
        rw [hk]; exact_mod_cast h
      rw [le_min_iff] at h'
      exact ⟨h'.1, by exact_mod_cast h'.2⟩
    · rintro ⟨h1, h2⟩
      have h' : (i : WithTop ℕ) ≤ min (tau a X ω) (n : WithTop ℕ) :=
        le_min h1 (by exact_mod_cast h2)
      rw [hk] at h'
      exact_mod_cast h'
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := key.mp h2
    exact ⟨by omega, h1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, key.mpr ⟨h3, by omega⟩⟩

lemma tendsto_ofReal_T_stopped {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω)
    (hV : ∀ i, 1 ≤ i → 0 ≤ V ℱ X P i ω) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω))
      atTop (𝓝 (W a ℱ X P ω)) := by
  have h := (ENNReal.tendsto_nat_tsum (fun i : ℕ =>
    if 1 ≤ i ∧ ((i : WithTop ℕ) ≤ tau a X ω) then ENNReal.ofReal (V ℱ X P i ω) else 0)).comp
    (tendsto_add_atTop_nat 1)
  unfold W
  refine h.congr ?_
  intro n
  simp only [Function.comp]
  rw [ofReal_T_stopped P ℱ X a ω hV n]

/-- Pointwise convergence of the integrands. -/
lemma tendsto_expNegMul_stopped {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (a : ℝ) (ω : Ω) (c : ℝ) (hc : 0 < c)
    (hV : ∀ i, 1 ≤ i → 0 ≤ V ℱ X P i ω) :
    Tendsto (fun n : ℕ => Real.exp (-(c * T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)))
      atTop (𝓝 (expNegMul c (W a ℱ X P ω))) := by
  set t : ℕ → ℝ := fun n => T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω with ht
  have ht0 : ∀ n, 0 ≤ t n := by
    intro n
    simp only [t]
    unfold T
    exact Finset.sum_nonneg fun i hi => hV i (Finset.mem_Icc.mp hi).1
  have hlim : Tendsto (fun n => ENNReal.ofReal (t n)) atTop (𝓝 (W a ℱ X P ω)) :=
    tendsto_ofReal_T_stopped P ℱ X a ω hV
  by_cases hW : W a ℱ X P ω = ⊤
  · -- the intrinsic time diverges: the integrand goes to `0`
    rw [hW]
    simp only [expNegMul, if_true]
    have h1 : Tendsto t atTop atTop := by
      rw [hW, ENNReal.tendsto_nhds_top_iff_nat] at hlim
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim ⌈b⌉₊)
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at this
      exact (Nat.le_ceil b).trans this.le
    have h2 : Tendsto (fun n => -(c * t n)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr h1)
    exact Real.tendsto_exp_atBot.comp h2
  · simp only [expNegMul, hW, if_false]
    have h1 : Tendsto (fun n => (ENNReal.ofReal (t n)).toReal) atTop (𝓝 (W a ℱ X P ω).toReal) :=
      (ENNReal.tendsto_toReal hW).comp hlim
    have h2 : Tendsto (fun n => t n) atTop (𝓝 (W a ℱ X P ω).toReal) := by
      refine h1.congr ?_
      intro n
      exact ENNReal.toReal_ofReal (ht0 n)
    exact (Real.continuous_exp.tendsto _).comp ((h2.const_mul c).neg)

theorem theorem_1_8_core {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (lam : ℝ) (hlam : 0 < lam) (a : ℝ) (ha : 0 < a) :
    Real.exp (-(lam * (a + 1))) ≤ ∫ ω, expNegMul (f lam) (W a ℱ X P ω) ∂P := by
  have hf0 : 0 < f lam := by
    unfold f
    have h1 := Real.add_one_lt_exp (show -lam ≠ 0 by linarith)
    linarith
  -- a.e. nonnegativity of all conditional variances
  have hall : ∀ᵐ ω ∂P, ∀ i, 1 ≤ i → 0 ≤ V ℱ X P i ω := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 1 ≤ i
    · filter_upwards [V_ae_bounds P ℱ X hX_meas hX_bdd hX_mart i hi] with ω h
      exact fun _ => h.1
    · exact Filter.Eventually.of_forall fun ω h => absurd h hi
  set F : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-(f lam * T ℱ X P ((min (tau a X ω) (n : WithTop ℕ)).untopD 0) ω)) with hF
  -- lower bound for every `n`
  have hlow : ∀ n, Real.exp (-(lam * (a + 1))) ≤ ∫ ω, F n ω ∂P := by
    intro n
    obtain ⟨h1, h2⟩ := proof_4_2_display_core P ℱ X hX_meas hX_bdd hX_mart a ha lam hlam n
    have h3 := h1.trans h2
    calc Real.exp (-(lam * (a + 1))) = Real.exp (-(lam * (a + 1))) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(lam * (a + 1))) * (Real.exp (lam * (a + 1)) * ∫ ω, F n ω ∂P) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = ∫ ω, F n ω ∂P := by rw [← mul_assoc, ← Real.exp_add]; simp
  -- measurability and bound of the `F n`
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    set σ : Ω → WithTop ℕ := fun ω => min (tau a X ω) (n : WithTop ℕ) with hσdef
    have hσ : IsStoppingTime ℱ σ := (tau_isStoppingTime ℱ X hX_meas a).min_const n
    have hσN : ∀ ω, σ ω ≤ n := fun ω => min_le_right _ _
    set U : ℕ → Ω → ℝ := fun n ω => Real.exp (-(f lam * T ℱ X P n ω)) with hU
    have hEqU : F n = stoppedValue U σ := by
      funext ω
      obtain ⟨k, hk, _⟩ := min_tau_eq_coe a X ω n
      have hk2 : σ ω = k := hk
      simp only [F, stoppedValue, U, hk, hk2]
      rfl
    rw [hEqU]
    have hU_int : Integrable (stoppedValue U σ) P := by
      apply integrable_stoppedValue ℕ hσ _ hσN
      intro k
      apply Integrable.of_bound (C := 1)
      · exact ((Real.continuous_exp.comp_stronglyMeasurable
          (((T_stronglyMeasurable ℱ X P k).const_mul (f lam)).neg)).mono (ℱ.le k)).aestronglyMeasurable
      · filter_upwards [T_ae_nonneg P ℱ X hX_meas hX_bdd hX_mart] with ω hω
        simp only [U, Real.norm_eq_abs]
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have := mul_nonneg hf0.le (hω k)
        linarith
    exact hU_int.aestronglyMeasurable
  have hFbound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (fun _ => (1:ℝ)) ω := by
    intro n
    filter_upwards [T_ae_nonneg P ℱ X hX_meas hX_bdd hX_mart] with ω hω
    simp only [F, Real.norm_eq_abs]
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have := mul_nonneg hf0.le (hω ((min (tau a X ω) (n : WithTop ℕ)).untopD 0))
    linarith
  have hFlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (expNegMul (f lam) (W a ℱ X P ω))) := by
    filter_upwards [hall] with ω hω
    exact tendsto_expNegMul_stopped P ℱ X a ω (f lam) hf0 hω
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hFmeas
    (integrable_const 1) hFbound hFlim
  exact ge_of_tendsto' hconv hlow

end Goal

end FreedmanTail.Laplace

open FreedmanTail.Laplace


theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, 1 ≤ n → StronglyMeasurable[ℱ n] (X n))
    (hX_bdd : ∀ n, 1 ≤ n → ∀ᵐ ω ∂P, |X n ω| ≤ 1)
    (hX_mart : ∀ n, 1 ≤ n → P[X n | ℱ (n - 1)] =ᵐ[P] 0)
    (lam : ℝ) (hlam : 0 < lam) (a : ℝ) (ha : 0 < a) :
    Real.exp (-(lam * (a + 1))) ≤ ∫ ω, expNegMul (f lam) (W a ℱ X P ω) ∂P := by
  exact theorem_1_8_core P ℱ X hX_meas hX_bdd hX_mart lam hlam a ha
