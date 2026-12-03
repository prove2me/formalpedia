-- Prove2me | solution 1 for OpenProblems.QEDE108.claim
-- status  : ACCEPTED   (disprove)
-- author  : @FormallyCorrect
-- created : 2026-12-03T06:49:09.121156+00:00
-- url     : https://prove2.me/submissions/90b1cfc5-73d5-4537-b71f-8a90d1f8978b

import Mathlib
import Definitions.hex_32.hex_b2.Def_QED_E108

namespace OpenProblems.QEDE108

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-- The length of the spatial period. -/
abbrev periodLength : ℝ := 2 * Real.pi

/-- The unnormalized Lebesgue integral over one spatial period. -/
def pInt (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..periodLength, f x

/-- The spatial period has positive length. -/
theorem periodLength_pos : 0 < periodLength :=
  mul_pos (by norm_num) Real.pi_pos

/-- Pointwise equal integrands have equal period integrals. -/
theorem pInt_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) :
    pInt f = pInt g :=
  congrArg pInt (funext h)

/-- Linearity of the period integral for continuous summands. -/
theorem pInt_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    pInt (fun x => f x + g x) = pInt f + pInt g := by
  exact intervalIntegral.integral_add
    (hf.intervalIntegrable 0 periodLength) (hg.intervalIntegrable 0 periodLength)

/-- Linearity of the period integral for continuous differences. -/
theorem pInt_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    pInt (fun x => f x - g x) = pInt f - pInt g := by
  exact intervalIntegral.integral_sub
    (hf.intervalIntegrable 0 periodLength) (hg.intervalIntegrable 0 periodLength)

/-- A constant factor can be taken outside the period integral. -/
theorem pInt_const_mul (a : ℝ) (f : ℝ → ℝ) :
    pInt (fun x => a * f x) = a * pInt f :=
  intervalIntegral.integral_const_mul a f

/-- Integrating a constant gives the constant times the period length. -/
theorem pInt_const (a : ℝ) :
    pInt (fun _ => a) = periodLength * a := by
  simp only [pInt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The period integral preserves pointwise order on continuous functions. -/
theorem pInt_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : pInt f ≤ pInt g := by
  exact intervalIntegral.integral_mono periodLength_pos.le
    (hf.intervalIntegrable 0 periodLength) (hg.intervalIntegrable 0 periodLength) h

/-- Derivatives of periodic functions have the same period. -/
theorem periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f periodLength) :
    Function.Periodic (deriv f) periodLength := by
  intro x
  have he : (fun y : ℝ => f (y + periodLength)) = f := funext hf
  rw [← deriv_comp_add_const, he]

/-- A continuous derivative of a periodic function has zero period integral. -/
theorem pInt_periodic_derivative_zero {f f' : ℝ → ℝ}
    (hp : Function.Periodic f periodLength)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    pInt f' = 0 := by
  have he : f periodLength = f 0 := by
    simpa only [zero_add] using hp 0
  unfold pInt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hc.intervalIntegrable 0 periodLength), he, sub_self]

/-- Integration by parts over a full period has no boundary term. -/
theorem pInt_ibp {f f' g g' : ℝ → ℝ}
    (hf : Function.Periodic f periodLength) (hg : Function.Periodic g periodLength)
    (hdf : ∀ x, HasDerivAt f (f' x) x)
    (hdg : ∀ x, HasDerivAt g (g' x) x)
    (hcf : Continuous f') (hcg : Continuous g') :
    pInt (fun x => f x * g' x) = -pInt (fun x => f' x * g x) := by
  have h0f : f periodLength = f 0 := by simpa only [zero_add] using hf 0
  have h0g : g periodLength = g 0 := by simpa only [zero_add] using hg 0
  unfold pInt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hdf x) (fun x _ => hdg x)
    (hcf.intervalIntegrable 0 periodLength) (hcg.intervalIntegrable 0 periodLength),
    h0f, h0g, sub_self, zero_sub]

/-- The Cauchy--Schwarz inequality against the constant function one. -/
theorem pInt_sq_le (f : ℝ → ℝ) (hf : Continuous f) :
    pInt f ^ 2 ≤ periodLength * pInt (fun x => f x ^ 2) := by
  let a : ℝ := pInt f / periodLength
  have ha : a * periodLength = pInt f := by
    dsimp [a]
    exact div_mul_cancel₀ _ (ne_of_gt periodLength_pos)
  have hnon : 0 ≤ pInt (fun x => (f x - a) ^ 2) := by
    have hm := pInt_mono (f := fun _ => (0 : ℝ))
      (g := fun x => (f x - a) ^ 2) continuous_const (by fun_prop)
      (fun x => sq_nonneg (f x - a))
    simpa only [pInt_const, mul_zero] using hm
  have he : pInt (fun x => (f x - a) ^ 2) =
      pInt (fun x => f x ^ 2) - (2 * a) * pInt f + periodLength * a ^ 2 := by
    calc
      pInt (fun x => (f x - a) ^ 2) =
          pInt (fun x => (f x ^ 2 - (2 * a) * f x) + a ^ 2) := by
            apply pInt_congr
            intro x
            ring
      _ = _ := by
        rw [pInt_add (f := fun x => f x ^ 2 - (2 * a) * f x)
          (g := fun _ => a ^ 2) (by fun_prop) continuous_const,
          pInt_sub (f := fun x => f x ^ 2) (g := fun x => (2 * a) * f x)
            (by fun_prop) (by fun_prop),
          pInt_const_mul (2 * a) f, pInt_const]
  rw [he, ← ha] at hnon
  rw [← ha]
  nlinarith only [mul_nonneg periodLength_pos.le hnon]

/-- The time section of a differentiable map has directional derivative along (1,0). -/
theorem time_section_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ × ℝ → E} (hv : Differentiable ℝ v) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => v (s, x)) (fderiv ℝ v (t, x) (1, 0)) t := by
  have hpair : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hv (t, x)).hasFDerivAt.comp_hasDerivAt t hpair

/-- The spatial section of a differentiable map has directional derivative along (0,1). -/
theorem space_section_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ × ℝ → E} (hv : Differentiable ℝ v) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => v (t, y)) (fderiv ℝ v (t, x) (0, 1)) x := by
  have hpair : HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  exact (hv (t, x)).hasFDerivAt.comp_hasDerivAt x hpair

/-- Partial differentiation in the first coordinate, time. -/
def partialTime (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => v (s, p.2)) p.1

/-- Partial differentiation in the second coordinate, space. -/
def partialSpace (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y : ℝ => v (p.1, y)) p.2

/-- The time derivative equals evaluation of the Fréchet derivative. -/
theorem partialTime_eq_fderiv {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) :
    partialTime v = fun p => fderiv ℝ v p (1, 0) := by
  funext p
  exact (time_section_fderiv hv p.1 p.2).deriv

/-- The spatial derivative equals evaluation of the Fréchet derivative. -/
theorem partialSpace_eq_fderiv {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v) :
    partialSpace v = fun p => fderiv ℝ v p (0, 1) := by
  funext p
  exact (space_section_fderiv hv p.1 p.2).deriv

/-- The Fréchet derivative of a map smooth at every finite order is again smooth. -/
theorem smooth_fderiv {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (n : ℕ) : ContDiff ℝ n (fderiv ℝ v) := by
  have hn : ContDiff ℝ ((n : ℕ∞ω) + 1) v := by
    exact hv (n + 1)
  exact (contDiff_succ_iff_fderiv.mp hn).2.2

/-- All finite-order smoothness is preserved by the time derivative. -/
theorem smooth_partialTime {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (n : ℕ) : ContDiff ℝ n (partialTime v) := by
  rw [partialTime_eq_fderiv (hv 1).differentiable_one]
  exact (smooth_fderiv hv n).clm_apply contDiff_const

/-- All finite-order smoothness is preserved by the spatial derivative. -/
theorem smooth_partialSpace {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (n : ℕ) : ContDiff ℝ n (partialSpace v) := by
  rw [partialSpace_eq_fderiv (hv 1).differentiable_one]
  exact (smooth_fderiv hv n).clm_apply contDiff_const

/-- Spatial slices of a smooth map are smooth. -/
theorem smooth_space_slice {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (t : ℝ) (n : ℕ) : ContDiff ℝ n (fun x : ℝ => v (t, x)) := by
  exact (hv n).comp (show ContDiff ℝ n (fun x : ℝ => (t, x)) by fun_prop)

/-- Time slices of a smooth map are smooth. -/
theorem smooth_time_slice {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (x : ℝ) (n : ℕ) : ContDiff ℝ n (fun t : ℝ => v (t, x)) := by
  exact (hv n).comp (show ContDiff ℝ n (fun t : ℝ => (t, x)) by fun_prop)

/-- A smooth map has the indicated time derivative on every section. -/
theorem time_hasDerivAt {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (t x : ℝ) : HasDerivAt (fun s : ℝ => v (s, x)) (partialTime v (t, x)) t :=
  ((smooth_time_slice hv x 1).differentiable_one t).hasDerivAt

/-- A smooth map has the indicated spatial derivative on every section. -/
theorem space_hasDerivAt {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (t x : ℝ) : HasDerivAt (fun y : ℝ => v (t, y)) (partialSpace v (t, x)) x :=
  ((smooth_space_slice hv t 1).differentiable_one x).hasDerivAt

/-- Spatial differentiation preserves periodicity in the spatial variable. -/
theorem partialSpace_periodic {v : ℝ × ℝ → ℝ}
    (hv : ∀ t, Function.Periodic (fun x : ℝ => v (t, x)) periodLength) :
    ∀ t, Function.Periodic (fun x : ℝ => partialSpace v (t, x)) periodLength :=
  fun t => periodic_deriv (hv t)

/-- Time differentiation preserves periodicity in the spatial variable. -/
theorem partialTime_periodic {v : ℝ × ℝ → ℝ}
    (hv : ∀ t, Function.Periodic (fun x : ℝ => v (t, x)) periodLength) :
    ∀ t, Function.Periodic (fun x : ℝ => partialTime v (t, x)) periodLength := by
  intro t x
  have he : (fun s : ℝ => v (s, x + periodLength)) = fun s => v (s, x) :=
    funext (fun s => hv s x)
  change deriv (fun s : ℝ => v (s, x + periodLength)) t =
    deriv (fun s : ℝ => v (s, x)) t
  rw [he]

/-- Three successive spatial partial derivatives equal the iterated derivative of a slice. -/
theorem iteratedDeriv_three_space (v : ℝ × ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 3 (fun x : ℝ => v (t, x)) =
      fun x => partialSpace (partialSpace (partialSpace v)) (t, x) := by
  rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rfl

/-- Mixed time and space partial derivatives of a smooth map commute. -/
theorem mixed_partials {v : ℝ × ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (t x : ℝ) :
    partialTime (partialSpace v) (t, x) = partialSpace (partialTime v) (t, x) := by
  let D := fderiv ℝ v
  have hD : Differentiable ℝ D := (smooth_fderiv hv 1).differentiable_one
  have hxs : (fun s : ℝ => partialSpace v (s, x)) =
      fun s => D (s, x) (0, 1) := by
    funext s
    exact (space_section_fderiv (hv 1).differentiable_one s x).deriv
  have hts : (fun y : ℝ => partialTime v (t, y)) =
      fun y => D (t, y) (1, 0) := by
    funext y
    exact (time_section_fderiv (hv 1).differentiable_one t y).deriv
  have ht : HasDerivAt (fun s : ℝ => D (s, x) (0, 1))
      (fderiv ℝ D (t, x) (1, 0) (0, 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (time_section_fderiv hD t x)
  have hx : HasDerivAt (fun y : ℝ => D (t, y) (1, 0))
      (fderiv ℝ D (t, x) (0, 1) (1, 0)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      (space_section_fderiv hD t x)
  have hs : IsSymmSndFDerivAt ℝ v (t, x) :=
    (hv 2).contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      norm_num)
  change deriv (fun s : ℝ => partialSpace v (s, x)) t =
    deriv (fun y : ℝ => partialTime v (t, y)) x
  rw [hxs, hts, ht.deriv, hx.deriv]
  exact hs.eq (1, 0) (0, 1)

/-- Differentiation under the period integral for jointly continuous integrands and time derivatives. -/
theorem hasDerivAt_pInt {g g' : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ t x, HasDerivAt (fun s : ℝ => g (s, x)) (g' (t, x)) t)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => pInt (fun x => g (s, x)))
      (pInt (fun x => g' (t, x))) t := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 periodLength)
  have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc 0 periodLength) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image hg'.norm.continuousOn
  have hmem : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hc (s : ℝ) : Continuous (fun x : ℝ => g (s, x)) := by fun_prop
  have hc' (s : ℝ) : Continuous (fun x : ℝ => g' (s, x)) := by fun_prop
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x : ℝ => g (s, x)) μ :=
    Filter.Eventually.of_forall (fun s => (hc s).aestronglyMeasurable)
  have hi : Integrable (fun x : ℝ => g (t, x)) μ :=
    ((hc t).intervalIntegrable 0 periodLength).1
  have hm' : AEStronglyMeasurable (fun x : ℝ => g' (t, x)) μ :=
    (hc' t).aestronglyMeasurable
  have hB : ∀ᵐ x ∂μ, ∀ s ∈ Icc (t - 1) (t + 1), ‖g' (s, x)‖ ≤ M := by
    have ha : ∀ᵐ x ∂μ, x ∈ Ioc 0 periodLength := by
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [ha] with x hx
    intro s hs
    exact hM ⟨(s, x), ⟨hs, ⟨hx.1.le, hx.2⟩⟩, rfl⟩
  have hMi : Integrable (fun _ : ℝ => M) μ :=
    ((continuous_const : Continuous (fun _ : ℝ => M)).intervalIntegrable
      0 periodLength).1
  have hD : ∀ᵐ x ∂μ, ∀ s ∈ Icc (t - 1) (t + 1),
      HasDerivAt (fun r : ℝ => g (r, x)) (g' (s, x)) s :=
    Filter.Eventually.of_forall (fun x s _ => hd s x)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s x => g (s, x)) (F' := fun s x => g' (s, x))
    (bound := fun _ => M) hmem hm hi hm' hB hMi hD).2
  simpa only [pInt, intervalIntegral.integral_of_le periodLength_pos.le, μ] using h

end

end OpenProblems.QEDE108

namespace OpenProblems.QEDE108

open Set

noncomputable section

/-- The constant positive drift forces the virial functional above its linear lower bound. -/
theorem scalar_linear_lower (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 2))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 2, DifferentiableAt ℝ f t)
    (hzero : f 0 = 0)
    (hineq : ∀ t ∈ Ioo (0 : ℝ) 2,
      124 * Real.pi + f t ^ 2 / (48 * Real.pi) ≤ deriv f t)
    (t : ℝ) (ht₀ : 0 < t) (ht₂ : t ≤ 2) :
    124 * Real.pi * t ≤ f t := by
  have hct : ContinuousOn f (Icc 0 t) :=
    hc.mono (fun _ hx => ⟨hx.1, hx.2.trans ht₂⟩)
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht₀ hct
    (fun r hr => (hd r ⟨hr.1, hr.2.trans_le ht₂⟩).hasDerivAt)
  have hpos : 0 ≤ f r ^ 2 / (48 * Real.pi) := by positivity
  have hder : 124 * Real.pi ≤ deriv f r :=
    le_trans (le_add_of_nonneg_right hpos) (hineq r ⟨hr.1, hr.2.trans_le ht₂⟩)
  simp only [hzero, sub_zero] at hslope
  rw [hslope] at hder
  exact (le_div_iff₀ ht₀).mp hder

/-- A function satisfying the virial Riccati inequality cannot exist up to time two. -/
theorem scalar_contradiction (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 2))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 2, DifferentiableAt ℝ f t)
    (hzero : f 0 = 0)
    (hineq : ∀ t ∈ Ioo (0 : ℝ) 2,
      124 * Real.pi + f t ^ 2 / (48 * Real.pi) ≤ deriv f t) :
    False := by
  have hlower (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      124 * Real.pi * t ≤ f t :=
    scalar_linear_lower f hc hd hzero hineq t (by linarith [ht.1]) ht.2
  have hpositive (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : 0 < f t := by
    have h₁ : 0 < t := by linarith [ht.1]
    exact lt_of_lt_of_le (by positivity : 0 < 124 * Real.pi * t) (hlower t ht)
  let G : ℝ → ℝ := fun t => (f t)⁻¹ + t / (48 * Real.pi)
  let G' : ℝ → ℝ := fun t => -deriv f t / (f t) ^ 2 + 1 / (48 * Real.pi)
  have hcf : ContinuousOn f (Icc (1 : ℝ) 2) :=
    hc.mono (fun _ ht => ⟨by linarith [ht.1], ht.2⟩)
  have hGcont : ContinuousOn G (Icc (1 : ℝ) 2) := by
    exact (hcf.inv₀ (fun t ht => ne_of_gt (hpositive t ht))).add
      (by fun_prop : ContinuousOn (fun t : ℝ => t / (48 * Real.pi)) (Icc 1 2))
  have hGder (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2) : HasDerivAt G (G' t) t := by
    have hdt := hd t ⟨by linarith [ht.1], ht.2⟩
    have hfpos := hpositive t ⟨ht.1.le, ht.2.le⟩
    exact (hdt.hasDerivAt.inv (ne_of_gt hfpos)).add
      ((hasDerivAt_id' t).div_const (48 * Real.pi))
  have hGnonpos (t : ℝ) (ht : t ∈ Ioo (1 : ℝ) 2) : G' t ≤ 0 := by
    have hfpos := hpositive t ⟨ht.1.le, ht.2.le⟩
    have hb := hineq t ⟨by linarith [ht.1], ht.2⟩
    have hbase : f t ^ 2 / (48 * Real.pi) ≤ deriv f t :=
      le_trans (le_add_of_nonneg_left (by positivity)) hb
    have hdiv : 1 / (48 * Real.pi) ≤ deriv f t / (f t) ^ 2 := by
      apply (le_div_iff₀ (show 0 < (f t) ^ 2 by positivity)).mpr
      calc
        1 / (48 * Real.pi) * (f t) ^ 2 =
            f t ^ 2 / (48 * Real.pi) := by ring
        _ ≤ deriv f t := hbase
    dsimp [G']
    rw [neg_div]
    linarith only [hdiv]
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope G G'
    (show (1 : ℝ) < 2 by norm_num) hGcont hGder
  have hn := hGnonpos r hr
  rw [hslope] at hn
  have hG : G 2 ≤ G 1 := by
    apply sub_nonpos.mp
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using hn
  have hf₁ : 124 * Real.pi ≤ f 1 := by
    simpa only [mul_one] using hlower 1 (show (1 : ℝ) ∈ Icc 1 2 from ⟨by norm_num, by norm_num⟩)
  have hinv₁ : (f 1)⁻¹ ≤ 1 / (124 * Real.pi) := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (show 0 < 124 * Real.pi by positivity) hf₁
  have hstrict : 1 / (124 * Real.pi) < 1 / (48 * Real.pi) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith [Real.pi_pos])
  have hf₂ := hpositive 2 (show (2 : ℝ) ∈ Icc 1 2 from ⟨by norm_num, by norm_num⟩)
  have hinv₂ : 0 < (f 2)⁻¹ := inv_pos.mpr hf₂
  dsimp [G] at hG
  rw [show (2 : ℝ) / (48 * Real.pi) = 2 * (1 / (48 * Real.pi)) by ring] at hG
  linarith only [hG, hinv₁, hstrict, hinv₂]

end

end OpenProblems.QEDE108

namespace OpenProblems.QEDE108

noncomputable section

/-- The virial weight. -/
def weight (x : ℝ) : ℝ :=
  Real.sin x * (4 - Real.cos x) / 3

/-- The first derivative of the virial weight, in a form exposing its maximum. -/
def weightPrime (x : ℝ) : ℝ :=
  1 - (2 / 3 : ℝ) * (1 - Real.cos x) ^ 2

/-- The second derivative of the virial weight. -/
def weightSecond (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.sin x * (Real.cos x - 1)

/-- The third derivative of the virial weight. -/
def weightThird (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * (Real.cos x - 1) * (2 * Real.cos x + 1)

/-- The quartic coefficient in the virial derivative. -/
def virialCoeff (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * weightPrime x * Real.cos x +
    (1 / 2 : ℝ) * weight x * Real.sin x

/-- The quartic coefficient after adding six times the Hamiltonian. -/
def correctedCoeff (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (weightPrime x - 1) * Real.cos x +
    (1 / 2 : ℝ) * weight x * Real.sin x

/-- The first derivative of the virial weight. -/
theorem weight_hasDerivAt (x : ℝ) : HasDerivAt weight (weightPrime x) x := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  unfold weight weightPrime
  have hd := ((Real.hasDerivAt_sin x).mul
    ((hasDerivAt_const x (4 : ℝ)).sub (Real.hasDerivAt_cos x))).div_const 3
  refine hd.congr_deriv ?_
  change (Real.cos x * (4 - Real.cos x) + Real.sin x * (0 - -Real.sin x)) / 3 =
    1 - (2 / 3 : ℝ) * (1 - Real.cos x) ^ 2
  linear_combination (1 / 3 : ℝ) * hs

/-- The second derivative of the virial weight. -/
theorem weightPrime_hasDerivAt (x : ℝ) :
    HasDerivAt weightPrime (weightSecond x) x := by
  unfold weightPrime weightSecond
  have hd := (hasDerivAt_const x (1 : ℝ)).sub
    ((((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).fun_pow 2).const_mul
      (2 / 3 : ℝ))
  refine hd.congr_deriv ?_
  change 0 - (2 / 3 : ℝ) * (2 * (1 - Real.cos x) ^ 1 * (0 - -Real.sin x)) =
    (4 / 3 : ℝ) * Real.sin x * (Real.cos x - 1)
  ring

/-- The third derivative of the virial weight. -/
theorem weightSecond_hasDerivAt (x : ℝ) :
    HasDerivAt weightSecond (weightThird x) x := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  unfold weightSecond weightThird
  have hd := ((Real.hasDerivAt_sin x).const_mul (4 / 3 : ℝ)).mul
    ((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ)))
  refine hd.congr_deriv ?_
  change (4 / 3 : ℝ) * Real.cos x * (Real.cos x - 1) +
      (4 / 3 : ℝ) * Real.sin x * (-Real.sin x - 0) =
    (4 / 3 : ℝ) * (Real.cos x - 1) * (2 * Real.cos x + 1)
  linear_combination (-(4 / 3 : ℝ)) * hs

/-- The virial weight is continuous. -/
theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

/-- The first weight derivative is continuous. -/
theorem continuous_weightPrime : Continuous weightPrime := by
  unfold weightPrime
  fun_prop

/-- The second weight derivative is continuous. -/
theorem continuous_weightSecond : Continuous weightSecond := by
  unfold weightSecond
  fun_prop

/-- The third weight derivative is continuous. -/
theorem continuous_weightThird : Continuous weightThird := by
  unfold weightThird
  fun_prop

/-- The quartic virial coefficient is continuous. -/
theorem continuous_virialCoeff : Continuous virialCoeff := by
  unfold virialCoeff
  have h₁ := continuous_weight
  have h₂ := continuous_weightPrime
  fun_prop

/-- The corrected quartic coefficient is continuous. -/
theorem continuous_correctedCoeff : Continuous correctedCoeff := by
  unfold correctedCoeff
  have h₁ := continuous_weight
  have h₂ := continuous_weightPrime
  fun_prop

/-- The weight has spatial period 2π. -/
theorem weight_periodic : Function.Periodic weight periodLength := by
  intro x
  simp only [weight, periodLength, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The first weight derivative has spatial period 2π. -/
theorem weightPrime_periodic : Function.Periodic weightPrime periodLength := by
  intro x
  simp only [weightPrime, periodLength, Real.cos_add_two_pi]

/-- The second weight derivative has spatial period 2π. -/
theorem weightSecond_periodic : Function.Periodic weightSecond periodLength := by
  intro x
  simp only [weightSecond, periodLength, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The coefficient of the squared spatial derivative in the corrected identity. -/
theorem gradient_coeff_identity (x : ℝ) :
    3 * (1 - weightPrime x) = 2 * (1 - Real.cos x) ^ 2 := by
  unfold weightPrime
  ring

/-- The corrected gradient coefficient is nonnegative. -/
theorem gradient_coeff_nonneg (x : ℝ) :
    0 ≤ 3 * (1 - weightPrime x) := by
  rw [gradient_coeff_identity]
  positivity

/-- The third weight derivative vanishes to at least second order at the cosine maximum. -/
theorem weightThird_abs_bound (x : ℝ) :
    |weightThird x| ≤ 4 * (1 - Real.cos x) := by
  have hc₁ := Real.cos_le_one x
  have hc₂ := Real.neg_one_le_cos x
  have h₁ := sq_nonneg (1 - Real.cos x)
  have h₂ := mul_nonneg (sub_nonneg.mpr hc₁)
    (show 0 ≤ Real.cos x + 2 by linarith)
  unfold weightThird
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The factorization of the corrected quartic coefficient. -/
theorem correctedCoeff_factor (x : ℝ) :
    correctedCoeff x =
      (1 - Real.cos x) * (5 * Real.cos x ^ 2 - 3 * Real.cos x + 4) / 6 := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  unfold correctedCoeff weightPrime weight
  ring_nf
  rw [hs]
  ring

/-- The corrected quartic coefficient controls one half of the vanishing weight. -/
theorem correctedCoeff_lower (x : ℝ) :
    (1 - Real.cos x) / 2 ≤ correctedCoeff x := by
  have hc := Real.cos_le_one x
  have hpoly : 0 ≤ 5 * Real.cos x ^ 2 - 3 * Real.cos x + 1 := by
    nlinarith [sq_nonneg (Real.cos x - (3 / 10 : ℝ))]
  have hm := mul_nonneg (sub_nonneg.mpr hc) hpoly
  rw [correctedCoeff_factor]
  nlinarith

/-- The square of the weight has a factor 1 - cos x. -/
theorem weight_sq_factor (x : ℝ) :
    weight x ^ 2 =
      (1 - Real.cos x) * ((1 + Real.cos x) * (4 - Real.cos x) ^ 2 / 9) := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  unfold weight
  ring_nf
  rw [hs]
  ring

/-- The square of the weight is controlled by six times 1 - cos x. -/
theorem weight_sq_bound (x : ℝ) :
    weight x ^ 2 ≤ 6 * (1 - Real.cos x) := by
  have hc₁ := Real.cos_le_one x
  have hc₂ := Real.neg_one_le_cos x
  have hs : (4 - Real.cos x) ^ 2 ≤ 25 := by
    have h₁ : 0 ≤ 5 - (4 - Real.cos x) := by linarith
    have h₂ : 0 ≤ 5 + (4 - Real.cos x) := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  have hm := mul_le_mul_of_nonneg_right
    (show 1 + Real.cos x ≤ 2 by linarith) (sq_nonneg (4 - Real.cos x))
  have h₆ : (1 + Real.cos x) * (4 - Real.cos x) ^ 2 / 9 ≤ 6 := by
    linarith
  calc
    weight x ^ 2 =
        (1 - Real.cos x) * ((1 + Real.cos x) * (4 - Real.cos x) ^ 2 / 9) :=
      weight_sq_factor x
    _ ≤ (1 - Real.cos x) * 6 := mul_le_mul_of_nonneg_left h₆ (sub_nonneg.mpr hc₁)
    _ = 6 * (1 - Real.cos x) := by ring

/-- Completing the square gives the scalar quartic lower bound. -/
theorem quartic_lower (a : ℝ) :
    (1 / 4 : ℝ) * a ^ 4 - 16 ≤ (1 / 2 : ℝ) * a ^ 4 - 4 * a ^ 2 := by
  nlinarith [sq_nonneg (a ^ 2 - 8)]

/-- Pointwise lower bound for the corrected virial density, retaining the vanishing weight. -/
theorem corrected_density_lower (x a b : ℝ) :
    (1 / 4 : ℝ) * ((1 - Real.cos x) * a ^ 4) - 16 * (1 - Real.cos x) ≤
      3 * (1 - weightPrime x) * b ^ 2 +
        weightThird x * a ^ 2 + correctedCoeff x * a ^ 4 := by
  have hc := sub_nonneg.mpr (Real.cos_le_one x)
  have h₁ := mul_nonneg (gradient_coeff_nonneg x) (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (weightThird_abs_bound x)).1
    (sq_nonneg a)
  have h₃ := mul_le_mul_of_nonneg_right (correctedCoeff_lower x)
    (show 0 ≤ a ^ 4 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (quartic_lower a) hc
  nlinarith only [h₁, h₂, h₃, h₄]

/-- The cosine integrates to zero over its period. -/
theorem pInt_cos : pInt Real.cos = 0 :=
  pInt_periodic_derivative_zero Real.sin_periodic Real.hasDerivAt_sin Real.continuous_cos

/-- The vanishing weight has integral 2π. -/
theorem pInt_one_sub_cos : pInt (fun x => 1 - Real.cos x) = periodLength := by
  rw [pInt_sub (f := fun _ => (1 : ℝ)) (g := Real.cos) continuous_const
    Real.continuous_cos, pInt_const, pInt_cos, mul_one, sub_zero]

/-- Initial profile with negative energy. -/
def initialProfile (x : ℝ) : ℝ := 2 * (1 + Real.cos x)

/-- The initial profile is smooth at all finite orders. -/
theorem initialProfile_smooth (n : ℕ) : ContDiff ℝ n initialProfile := by
  unfold initialProfile
  fun_prop

/-- The initial profile is spatially periodic. -/
theorem initialProfile_periodic : Function.Periodic initialProfile periodLength := by
  intro x
  simp only [initialProfile, periodLength, Real.cos_add_two_pi]

/-- Spatial derivative of the initial profile. -/
theorem initialProfile_hasDerivAt (x : ℝ) :
    HasDerivAt initialProfile (-2 * Real.sin x) x := by
  unfold initialProfile
  have hd := ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_cos x)).const_mul (2 : ℝ)
  refine hd.congr_deriv ?_
  change 2 * (0 + -Real.sin x) = -2 * Real.sin x
  ring

/-- Hamiltonian density evaluated on the initial profile. -/
def initialEnergyDensity (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-2 * Real.sin x) ^ 2 -
    (1 / 4 : ℝ) * Real.cos x * initialProfile x ^ 4

/-- A periodic primitive of the initial energy density plus thirteen. -/
def initialEnergyPrimitive (x : ℝ) : ℝ :=
  Real.sin x * (-(332 / 15 : ℝ) - 15 * Real.cos x -
    (136 / 15 : ℝ) * Real.cos x ^ 2 - 4 * Real.cos x ^ 3 -
    (4 / 5 : ℝ) * Real.cos x ^ 4)

/-- Derivative of the periodic primitive of the mean-zero part of the energy density. -/
theorem initialEnergyPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt initialEnergyPrimitive (initialEnergyDensity x + 13) x := by
  have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hc := Real.hasDerivAt_cos x
  have hpoly := ((((hasDerivAt_const x (-(332 / 15 : ℝ))).sub
    (hc.const_mul (15 : ℝ))).sub ((hc.fun_pow 2).const_mul (136 / 15 : ℝ))).sub
    ((hc.fun_pow 3).const_mul (4 : ℝ))).sub ((hc.fun_pow 4).const_mul (4 / 5 : ℝ))
  have hd := (Real.hasDerivAt_sin x).mul hpoly
  unfold initialEnergyPrimitive initialEnergyDensity initialProfile
  refine hd.congr_deriv ?_
  change Real.cos x * (-(332 / 15 : ℝ) - 15 * Real.cos x -
      (136 / 15 : ℝ) * Real.cos x ^ 2 - 4 * Real.cos x ^ 3 -
      (4 / 5 : ℝ) * Real.cos x ^ 4) +
    Real.sin x * (0 - 15 * (-Real.sin x) -
      (136 / 15 : ℝ) * (2 * Real.cos x ^ 1 * (-Real.sin x)) -
      4 * (3 * Real.cos x ^ 2 * (-Real.sin x)) -
      (4 / 5 : ℝ) * (4 * Real.cos x ^ 3 * (-Real.sin x))) =
    (1 / 2 : ℝ) * (-2 * Real.sin x) ^ 2 -
      (1 / 4 : ℝ) * Real.cos x * (2 * (1 + Real.cos x)) ^ 4 + 13
  linear_combination
    (13 + (272 / 15 : ℝ) * Real.cos x + 12 * Real.cos x ^ 2 +
      (16 / 5 : ℝ) * Real.cos x ^ 3) * hs

/-- The primitive of the mean-zero part of the initial energy density is periodic. -/
theorem initialEnergyPrimitive_periodic :
    Function.Periodic initialEnergyPrimitive periodLength := by
  intro x
  simp only [initialEnergyPrimitive, periodLength, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The initial energy density is continuous. -/
theorem continuous_initialEnergyDensity : Continuous initialEnergyDensity := by
  unfold initialEnergyDensity initialProfile
  fun_prop

/-- The unnormalized Hamiltonian integral of the chosen initial data is -26π. -/
theorem initial_energy_integral :
    pInt (fun x => (1 / 2 : ℝ) * (deriv initialProfile x) ^ 2 -
      (1 / 4 : ℝ) * Real.cos x * initialProfile x ^ 4) = -26 * Real.pi := by
  have hz := pInt_periodic_derivative_zero initialEnergyPrimitive_periodic
    initialEnergyPrimitive_hasDerivAt
    (continuous_initialEnergyDensity.add continuous_const)
  rw [pInt_add (f := initialEnergyDensity) (g := fun _ => (13 : ℝ))
    continuous_initialEnergyDensity continuous_const, pInt_const] at hz
  calc
    pInt (fun x => (1 / 2 : ℝ) * (deriv initialProfile x) ^ 2 -
        (1 / 4 : ℝ) * Real.cos x * initialProfile x ^ 4) =
        pInt initialEnergyDensity := by
      apply pInt_congr
      intro x
      simp only [(initialProfile_hasDerivAt x).deriv, initialEnergyDensity]
    _ = -26 * Real.pi := by
      change pInt initialEnergyDensity + (2 * Real.pi) * 13 = 0 at hz
      linarith

/-- A periodic primitive of the initial virial density. -/
def initialVirialPrimitive (x : ℝ) : ℝ :=
  -(16 / 3 : ℝ) * Real.cos x - (14 / 3 : ℝ) * Real.cos x ^ 2 -
    (8 / 9 : ℝ) * Real.cos x ^ 3 + (1 / 3 : ℝ) * Real.cos x ^ 4

/-- The primitive differentiates to the initial virial density. -/
theorem initialVirialPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt initialVirialPrimitive (weight x * initialProfile x ^ 2) x := by
  have hc := Real.hasDerivAt_cos x
  have hd := (((hc.const_mul (-(16 / 3 : ℝ))).sub
    ((hc.fun_pow 2).const_mul (14 / 3 : ℝ))).sub
    ((hc.fun_pow 3).const_mul (8 / 9 : ℝ))).add ((hc.fun_pow 4).const_mul (1 / 3 : ℝ))
  unfold initialVirialPrimitive weight initialProfile
  refine hd.congr_deriv ?_
  change (-(16 / 3 : ℝ)) * (-Real.sin x) -
      (14 / 3 : ℝ) * (2 * Real.cos x ^ 1 * (-Real.sin x)) -
      (8 / 9 : ℝ) * (3 * Real.cos x ^ 2 * (-Real.sin x)) +
      (1 / 3 : ℝ) * (4 * Real.cos x ^ 3 * (-Real.sin x)) =
    (Real.sin x * (4 - Real.cos x) / 3) * (2 * (1 + Real.cos x)) ^ 2
  ring

/-- The initial virial primitive is periodic. -/
theorem initialVirialPrimitive_periodic :
    Function.Periodic initialVirialPrimitive periodLength := by
  intro x
  simp only [initialVirialPrimitive, periodLength, Real.cos_add_two_pi]

/-- The initial virial integral vanishes. -/
theorem initial_virial_integral : pInt (fun x => weight x * initialProfile x ^ 2) = 0 := by
  apply pInt_periodic_derivative_zero initialVirialPrimitive_periodic
    initialVirialPrimitive_hasDerivAt
  have hw := continuous_weight
  have hi := (initialProfile_smooth 0).continuous
  fun_prop

end

end OpenProblems.QEDE108

namespace OpenProblems.QEDE108

open Set

noncomputable section

/-- The Hamiltonian density of a space-time function. -/
def energyDensity (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * partialSpace u p ^ 2 -
    (1 / 4 : ℝ) * Real.cos p.2 * u p ^ 4

/-- The Hamiltonian of a spatial slice. -/
def H (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  pInt (fun x => energyDensity u (t, x))

/-- The weighted quadratic virial functional. -/
def F (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  pInt (fun x => weight x * u (t, x) ^ 2)

/-- The weighted quartic integral controlled by the virial identity. -/
def Q (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  pInt (fun x => (1 - Real.cos x) * u (t, x) ^ 4)

/-- The Hamiltonian flux, whose spatial derivative is minus the time derivative. -/
def hamiltonianFlux (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialSpace (partialSpace u) p + Real.cos p.2 * u p ^ 3

/-- Time derivative of the Hamiltonian density before integration by parts. -/
def energyRate (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialSpace u p * partialTime (partialSpace u) p -
    Real.cos p.2 * u p ^ 3 * partialTime u p

/-- Time derivative of the virial density before using the equation. -/
def virialRate (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * weight p.2 * u p * partialTime u p

/-- The spatial density of the virial derivative after integration by parts. -/
def virialDensity (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-3) * weightPrime p.2 * partialSpace u p ^ 2 +
    weightThird p.2 * u p ^ 2 + virialCoeff p.2 * u p ^ 4

/-- The spatial density of the virial derivative plus six times the energy. -/
def correctedDensity (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  3 * (1 - weightPrime p.2) * partialSpace u p ^ 2 +
    weightThird p.2 * u p ^ 2 + correctedCoeff p.2 * u p ^ 4

/-- A spatial flux encoding all dispersive and nonlinear virial integrations by parts. -/
def virialFlux (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-2) * (weight p.2 * u p * partialSpace (partialSpace u) p) +
    weight p.2 * partialSpace u p ^ 2 +
    2 * (weightPrime p.2 * u p * partialSpace u p) -
    weightSecond p.2 * u p ^ 2 -
    (3 / 2 : ℝ) * (weight p.2 * Real.cos p.2 * u p ^ 4)

/-- The restriction of a continuous space-time function to a spatial slice is continuous. -/
theorem continuous_space_slice {v : ℝ × ℝ → ℝ} (hv : Continuous v) (t : ℝ) :
    Continuous (fun x : ℝ => v (t, x)) :=
  hv.comp (show Continuous (fun x : ℝ => (t, x)) by fun_prop)

/-- The Hamiltonian density of a smooth function is jointly continuous. -/
theorem continuous_energyDensity {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (energyDensity u) := by
  unfold energyDensity
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialSpace hu 0).continuous
  fun_prop

/-- The raw Hamiltonian rate of a smooth function is jointly continuous. -/
theorem continuous_energyRate {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (energyRate u) := by
  unfold energyRate
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialSpace hu 0).continuous
  have h₂ := (smooth_partialTime hu 0).continuous
  have h₃ := (smooth_partialTime (smooth_partialSpace hu) 0).continuous
  fun_prop

/-- The Hamiltonian flux of a smooth function is jointly continuous. -/
theorem continuous_hamiltonianFlux {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (hamiltonianFlux u) := by
  unfold hamiltonianFlux
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialSpace (smooth_partialSpace hu) 0).continuous
  fun_prop

/-- The raw virial rate of a smooth function is jointly continuous. -/
theorem continuous_virialRate {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (virialRate u) := by
  unfold virialRate
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialTime hu 0).continuous
  have hw := continuous_weight
  fun_prop

/-- The spatial virial derivative density of a smooth function is jointly continuous. -/
theorem continuous_virialDensity {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (virialDensity u) := by
  unfold virialDensity
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialSpace hu 0).continuous
  have hw₁ := continuous_weightPrime
  have hw₃ := continuous_weightThird
  have hA := continuous_virialCoeff
  fun_prop

/-- The corrected virial density of a smooth function is jointly continuous. -/
theorem continuous_correctedDensity {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) : Continuous (correctedDensity u) := by
  unfold correctedDensity
  have h₀ := (hu 0).continuous
  have h₁ := (smooth_partialSpace hu 0).continuous
  have hw₁ := continuous_weightPrime
  have hw₃ := continuous_weightThird
  have hB := continuous_correctedCoeff
  fun_prop

/-- The time derivative of the Hamiltonian before using the equation. -/
theorem energy_hasDerivAt_raw {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) (t : ℝ) :
    HasDerivAt (H u) (pInt (fun x => energyRate u (t, x))) t := by
  unfold H
  refine hasDerivAt_pInt (continuous_energyDensity hu) (continuous_energyRate hu) ?_ t
  intro s x
  have h₀ := time_hasDerivAt hu s x
  have h₁ := time_hasDerivAt (smooth_partialSpace hu) s x
  have hd := ((h₁.fun_pow 2).const_mul (1 / 2 : ℝ)).sub
    ((h₀.fun_pow 4).const_mul ((1 / 4 : ℝ) * Real.cos x))
  unfold energyDensity energyRate
  refine hd.congr_deriv ?_
  ring

/-- The Hamiltonian flux inherits the spatial periodicity of the solution. -/
theorem hamiltonianFlux_periodic {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) :
    Function.Periodic (fun x => hamiltonianFlux u (t, x)) periodLength := by
  have hp : ∀ t, Function.Periodic (fun x : ℝ => u (t, x)) periodLength := hu.2.1
  have hp₂ := partialSpace_periodic (partialSpace_periodic hp)
  intro x
  simp only [hamiltonianFlux, hp₂ t x, hp t x, periodLength, Real.cos_add_two_pi]

/-- The equation says the spatial derivative of the Hamiltonian flux equals minus u_t. -/
theorem hamiltonianFlux_hasDerivAt {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => hamiltonianFlux u (t, y))
      (-partialTime u (t, x)) x := by
  have h₂ := space_hasDerivAt (smooth_partialSpace (smooth_partialSpace hu.1)) t x
  have hnon : Differentiable ℝ (fun y : ℝ => Real.cos y * u (t, y) ^ 3) := by
    have hs : Differentiable ℝ (fun y : ℝ => u (t, y)) :=
      (smooth_space_slice hu.1 t 1).differentiable_one
    exact Real.differentiable_cos.mul (hs.pow 3)
  have hd := h₂.add (hnon x).hasDerivAt
  have he := hu.2.2.2 t ht x
  rw [iteratedDeriv_three_space] at he
  change partialTime u (t, x) + partialSpace (partialSpace (partialSpace u)) (t, x) +
    deriv (fun y : ℝ => Real.cos y * u (t, y) ^ 3) x = 0 at he
  unfold hamiltonianFlux
  refine hd.congr_deriv ?_
  linarith only [he]

/-- The first energy integration by parts is the derivative of u_x u_t. -/
theorem energy_product_hasDerivAt {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => partialSpace u (t, y) * partialTime u (t, y))
      (energyRate u (t, x) + hamiltonianFlux u (t, x) * partialTime u (t, x)) x := by
  have h₁ := space_hasDerivAt (smooth_partialSpace hu) t x
  have h₂ := space_hasDerivAt (smooth_partialTime hu) t x
  have hm := mixed_partials hu t x
  unfold energyRate hamiltonianFlux
  refine (h₁.mul h₂).congr_deriv ?_
  rw [hm]
  ring

/-- The integral of the product of the Hamiltonian flux and the time derivative vanishes. -/
theorem pInt_hamiltonianFlux_mul_time_zero {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    pInt (fun x => hamiltonianFlux u (t, x) * partialTime u (t, x)) = 0 := by
  have hq := continuous_space_slice (continuous_hamiltonianFlux hu.1) t
  have ht' := continuous_space_slice (smooth_partialTime hu.1 0).continuous t
  apply pInt_periodic_derivative_zero
    (f := fun x => (-(1 / 2 : ℝ)) * hamiltonianFlux u (t, x) ^ 2)
  · intro x
    change (-(1 / 2 : ℝ)) * hamiltonianFlux u (t, x + periodLength) ^ 2 =
      (-(1 / 2 : ℝ)) * hamiltonianFlux u (t, x) ^ 2
    have he : hamiltonianFlux u (t, x + periodLength) =
        hamiltonianFlux u (t, x) :=
      hamiltonianFlux_periodic hu t x
    rw [he]
  · intro x
    have hd := ((hamiltonianFlux_hasDerivAt hu t ht x).fun_pow 2).const_mul
      (-(1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    ring
  · fun_prop

/-- The Hamiltonian has zero time derivative at every nonnegative time. -/
theorem energy_hasDerivAt_zero {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (H u) 0 t := by
  have hp : ∀ t, Function.Periodic (fun x : ℝ => u (t, x)) periodLength := hu.2.1
  have hx := partialSpace_periodic hp
  have ht' := partialTime_periodic hp
  have hper : Function.Periodic
      (fun x => partialSpace u (t, x) * partialTime u (t, x)) periodLength := by
    intro x
    change partialSpace u (t, x + periodLength) * partialTime u (t, x + periodLength) =
      partialSpace u (t, x) * partialTime u (t, x)
    have hxs : partialSpace u (t, x + periodLength) = partialSpace u (t, x) :=
      hx t x
    have hts : partialTime u (t, x + periodLength) = partialTime u (t, x) :=
      ht' t x
    rw [hxs, hts]
  have hc₁ := continuous_space_slice (continuous_energyRate hu.1) t
  have hc₂ := continuous_space_slice (continuous_hamiltonianFlux hu.1) t
  have hc₃ := continuous_space_slice (smooth_partialTime hu.1 0).continuous t
  have hz := pInt_periodic_derivative_zero hper (energy_product_hasDerivAt hu.1 t)
    (hc₁.add (hc₂.mul hc₃))
  rw [pInt_add (f := fun x => energyRate u (t, x))
    (g := fun x => hamiltonianFlux u (t, x) * partialTime u (t, x)) hc₁ (hc₂.mul hc₃),
    pInt_hamiltonianFlux_mul_time_zero hu t ht, add_zero] at hz
  simpa only [hz] using energy_hasDerivAt_raw hu.1 t

/-- The Hamiltonian is constant on the whole forward time axis. -/
theorem energy_conserved {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) : H u t = H u 0 := by
  by_cases hz : t = 0
  · rw [hz]
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
  have hc : Continuous (H u) :=
    continuous_iff_continuousAt.mpr (fun s => (energy_hasDerivAt_raw hu.1 s).continuousAt)
  obtain ⟨r, hr, hs⟩ := exists_hasDerivAt_eq_slope (H u) (fun _ => (0 : ℝ))
    ht' hc.continuousOn (fun s hs => energy_hasDerivAt_zero hu s hs.1.le)
  simp only [sub_zero] at hs
  have he := (eq_div_iff (ne_of_gt ht')).mp hs
  linarith

/-- The virial functional has a time derivative before using the equation. -/
theorem virial_hasDerivAt_raw {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) (t : ℝ) :
    HasDerivAt (F u) (pInt (fun x => virialRate u (t, x))) t := by
  unfold F
  refine hasDerivAt_pInt (g := fun p => weight p.2 * u p ^ 2)
    (g' := virialRate u) ?_ (continuous_virialRate hu) ?_ t
  · have h₀ := (hu 0).continuous
    have hw := continuous_weight
    fun_prop
  · intro s x
    have hd := ((time_hasDerivAt hu s x).fun_pow 2).const_mul (weight x)
    unfold virialRate
    refine hd.congr_deriv ?_
    ring

/-- The spatial virial flux is periodic. -/
theorem virialFlux_periodic {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) :
    Function.Periodic (fun x => virialFlux u (t, x)) periodLength := by
  have hp : ∀ t, Function.Periodic (fun x : ℝ => u (t, x)) periodLength := hu.2.1
  have hx := partialSpace_periodic hp
  have hxx := partialSpace_periodic hx
  intro x
  simp only [virialFlux, weight_periodic x, weightPrime_periodic x,
    weightSecond_periodic x, hp t x, hx t x, hxx t x,
    periodLength, Real.cos_add_two_pi]

/-- The spatial derivative of the virial flux is the raw rate minus the integrated virial density. -/
theorem virialFlux_hasDerivAt {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y : ℝ => virialFlux u (t, y))
      (virialRate u (t, x) - virialDensity u (t, x)) x := by
  have h₀ := space_hasDerivAt hu.1 t x
  have h₁ := space_hasDerivAt (smooth_partialSpace hu.1) t x
  have h₂ := space_hasDerivAt (smooth_partialSpace (smooth_partialSpace hu.1)) t x
  have hw₀ := weight_hasDerivAt x
  have hw₁ := weightPrime_hasDerivAt x
  have hw₂ := weightSecond_hasDerivAt x
  have hq := (hamiltonianFlux_hasDerivAt hu t ht x).deriv
  have hq' := (h₂.add ((Real.hasDerivAt_cos x).mul (h₀.fun_pow 3))).deriv
  have he : -partialTime u (t, x) =
      partialSpace (partialSpace (partialSpace u)) (t, x) +
        (-Real.sin x * u (t, x) ^ 3 +
          Real.cos x * (3 * u (t, x) ^ 2 * partialSpace u (t, x))) :=
    hq.symm.trans hq'
  have hd₁ := ((hw₀.mul h₀).mul h₂).const_mul (-2 : ℝ)
  have hd₂ := hw₀.mul (h₁.fun_pow 2)
  have hd₃ := ((hw₁.mul h₀).mul h₁).const_mul (2 : ℝ)
  have hd₄ := hw₂.mul (h₀.fun_pow 2)
  have hd₅ := ((hw₀.mul (Real.hasDerivAt_cos x)).mul (h₀.fun_pow 4)).const_mul (3 / 2 : ℝ)
  unfold virialFlux virialRate virialDensity virialCoeff
  refine ((((hd₁.add hd₂).add hd₃).sub hd₄).sub hd₅).congr_deriv ?_
  change
    -2 * ((weightPrime x * u (t, x) + weight x * partialSpace u (t, x)) *
        partialSpace (partialSpace u) (t, x) +
        (weight x * u (t, x)) * partialSpace (partialSpace (partialSpace u)) (t, x)) +
      (weightPrime x * partialSpace u (t, x) ^ 2 +
        weight x * (2 * partialSpace u (t, x) ^ 1 * partialSpace (partialSpace u) (t, x))) +
      2 * ((weightSecond x * u (t, x) + weightPrime x * partialSpace u (t, x)) *
        partialSpace u (t, x) +
        (weightPrime x * u (t, x)) * partialSpace (partialSpace u) (t, x)) -
      (weightThird x * u (t, x) ^ 2 + weightSecond x * (2 * u (t, x) ^ 1 * partialSpace u (t, x))) -
      (3 / 2 : ℝ) * ((weightPrime x * Real.cos x + weight x * (-Real.sin x)) * u (t, x) ^ 4 +
        (weight x * Real.cos x) * (4 * u (t, x) ^ 3 * partialSpace u (t, x))) =
      2 * weight x * u (t, x) * partialTime u (t, x) -
        ((-3) * weightPrime x * partialSpace u (t, x) ^ 2 +
          weightThird x * u (t, x) ^ 2 +
          ((3 / 2 : ℝ) * weightPrime x * Real.cos x +
            (1 / 2 : ℝ) * weight x * Real.sin x) * u (t, x) ^ 4)
  linear_combination (2 * weight x * u (t, x)) * he

/-- The full virial identity, expressed as a time derivative of F. -/
theorem virial_hasDerivAt {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (F u) (pInt (fun x => virialDensity u (t, x))) t := by
  have hc₁ := continuous_space_slice (continuous_virialRate hu.1) t
  have hc₂ := continuous_space_slice (continuous_virialDensity hu.1) t
  have hz := pInt_periodic_derivative_zero (virialFlux_periodic hu t)
    (virialFlux_hasDerivAt hu t ht) (hc₁.sub hc₂)
  rw [pInt_sub (f := fun x => virialRate u (t, x))
    (g := fun x => virialDensity u (t, x)) hc₁ hc₂] at hz
  have he := sub_eq_zero.mp hz
  simpa only [he] using virial_hasDerivAt_raw hu.1 t

/-- The virial density plus six times the Hamiltonian density equals the corrected density. -/
theorem correctedDensity_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    virialDensity u p + 6 * energyDensity u p = correctedDensity u p := by
  unfold virialDensity energyDensity correctedDensity virialCoeff correctedCoeff
  ring

/-- The corrected virial identity after adding six times the Hamiltonian. -/
theorem virial_balance {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    deriv (F u) t + 6 * H u t = pInt (fun x => correctedDensity u (t, x)) := by
  have hc₁ := continuous_space_slice (continuous_virialDensity hu.1) t
  have hc₂ := continuous_space_slice (continuous_energyDensity hu.1) t
  calc
    deriv (F u) t + 6 * H u t =
        pInt (fun x => virialDensity u (t, x)) +
          6 * pInt (fun x => energyDensity u (t, x)) := by
      rw [(virial_hasDerivAt hu t ht).deriv, H]
    _ = pInt (fun x => virialDensity u (t, x) + 6 * energyDensity u (t, x)) := by
      rw [pInt_add (f := fun x => virialDensity u (t, x))
        (g := fun x => 6 * energyDensity u (t, x)) hc₁ (by fun_prop),
        pInt_const_mul 6 (fun x => energyDensity u (t, x))]
    _ = pInt (fun x => correctedDensity u (t, x)) :=
      pInt_congr (fun x => correctedDensity_eq u (t, x))

/-- The corrected virial derivative controls one quarter of Q, with error 32π. -/
theorem virial_coercive {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    (1 / 4 : ℝ) * Q u t - 32 * Real.pi ≤ deriv (F u) t + 6 * H u t := by
  have hc₀ : Continuous (fun x : ℝ => u (t, x)) :=
    (smooth_space_slice hu.1 t 0).continuous
  have hc₂ : Continuous (fun x : ℝ => 1 - Real.cos x) :=
    continuous_const.sub Real.continuous_cos
  have hc₁ : Continuous (fun x : ℝ => (1 - Real.cos x) * u (t, x) ^ 4) :=
    hc₂.mul (hc₀.pow 4)
  have hc₃ := continuous_space_slice (continuous_correctedDensity hu.1) t
  have hleft : Continuous (fun x : ℝ =>
      (1 / 4 : ℝ) * ((1 - Real.cos x) * u (t, x) ^ 4)) :=
    continuous_const.mul hc₁
  have hright : Continuous (fun x : ℝ => 16 * (1 - Real.cos x)) :=
    continuous_const.mul hc₂
  have hm : pInt (fun x => (1 / 4 : ℝ) * ((1 - Real.cos x) * u (t, x) ^ 4) -
        16 * (1 - Real.cos x)) ≤ pInt (fun x => correctedDensity u (t, x)) := by
    apply pInt_mono (hleft.sub hright) hc₃
    intro x
    exact corrected_density_lower x (u (t, x)) (partialSpace u (t, x))
  rw [pInt_sub
    (f := fun x => (1 / 4 : ℝ) * ((1 - Real.cos x) * u (t, x) ^ 4))
    (g := fun x => 16 * (1 - Real.cos x)) hleft hright,
    pInt_const_mul (1 / 4 : ℝ) (fun x => (1 - Real.cos x) * u (t, x) ^ 4),
    pInt_const_mul 16 (fun x => 1 - Real.cos x), pInt_one_sub_cos,
    ← virial_balance hu t ht] at hm
  change (1 / 4 : ℝ) * Q u t - 16 * (2 * Real.pi) ≤
    deriv (F u) t + 6 * H u t at hm
  linarith only [hm]

/-- Cauchy--Schwarz and the pointwise bound on the weight control F squared by 12π Q. -/
theorem virial_sq_le {u : ℝ × ℝ → ℝ}
    (hu : ∀ n : ℕ, ContDiff ℝ n u) (t : ℝ) :
    F u t ^ 2 ≤ 12 * Real.pi * Q u t := by
  have hc : Continuous (fun x : ℝ => u (t, x)) :=
    (smooth_space_slice hu t 0).continuous
  have hw : Continuous (fun x : ℝ => weight x * u (t, x) ^ 2) :=
    continuous_weight.mul (hc.pow 2)
  have hcos : Continuous (fun x : ℝ => 1 - Real.cos x) :=
    continuous_const.sub Real.continuous_cos
  have hq : Continuous (fun x : ℝ => (1 - Real.cos x) * u (t, x) ^ 4) :=
    hcos.mul (hc.pow 4)
  have hq₆ : Continuous (fun x : ℝ => 6 * ((1 - Real.cos x) * u (t, x) ^ 4)) :=
    continuous_const.mul hq
  have hcs := pInt_sq_le (fun x => weight x * u (t, x) ^ 2) hw
  have hm : pInt (fun x => (weight x * u (t, x) ^ 2) ^ 2) ≤
      pInt (fun x => 6 * ((1 - Real.cos x) * u (t, x) ^ 4)) := by
    apply pInt_mono (hw.pow 2) hq₆
    intro x
    have hb := mul_le_mul_of_nonneg_right (weight_sq_bound x)
      (show 0 ≤ u (t, x) ^ 4 by positivity)
    show (weight x * u (t, x) ^ 2) ^ 2 ≤ 6 * ((1 - Real.cos x) * u (t, x) ^ 4)
    have he : (weight x * u (t, x) ^ 2) ^ 2 = weight x ^ 2 * u (t, x) ^ 4 := by ring
    rw [he]
    linarith only [hb]
  rw [pInt_const_mul 6 (fun x => (1 - Real.cos x) * u (t, x) ^ 4)] at hm
  calc
    F u t ^ 2 ≤ periodLength * pInt (fun x => (weight x * u (t, x) ^ 2) ^ 2) := hcs
    _ ≤ periodLength * (6 * Q u t) := mul_le_mul_of_nonneg_left hm periodLength_pos.le
    _ = 12 * Real.pi * Q u t := by
      change (2 * Real.pi) * (6 * Q u t) = _
      ring

/-- The virial functional obeys a Riccati lower bound with the Hamiltonian as parameter. -/
theorem virial_riccati {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution u₀ u) (t : ℝ) (ht : 0 ≤ t) :
    F u t ^ 2 / (48 * Real.pi) - 6 * H u t - 32 * Real.pi ≤ deriv (F u) t := by
  have hb := virial_coercive hu t ht
  have hc := virial_sq_le hu.1 t
  have hd : F u t ^ 2 / (48 * Real.pi) ≤ (1 / 4 : ℝ) * Q u t := by
    apply (div_le_iff₀ (show 0 < 48 * Real.pi by positivity)).mpr
    nlinarith only [hc]
  linarith only [hb, hd]

end

end OpenProblems.QEDE108

namespace OpenProblems.QEDE108

open Set

noncomputable section

/-- The Hamiltonian of a solution from the chosen initial data is initially -26π. -/
theorem energy_initial {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution initialProfile u) : H u 0 = -26 * Real.pi := by
  have hinit : (fun x : ℝ => u (0, x)) = initialProfile :=
    funext hu.2.2.1
  calc
    H u 0 = pInt (fun x => (1 / 2 : ℝ) * (deriv initialProfile x) ^ 2 -
        (1 / 4 : ℝ) * Real.cos x * initialProfile x ^ 4) := by
      apply pInt_congr
      intro x
      change (1 / 2 : ℝ) * (deriv (fun y : ℝ => u (0, y)) x) ^ 2 -
        (1 / 4 : ℝ) * Real.cos x * u (0, x) ^ 4 =
        (1 / 2 : ℝ) * (deriv initialProfile x) ^ 2 -
          (1 / 4 : ℝ) * Real.cos x * initialProfile x ^ 4
      have hder : deriv (fun y : ℝ => u (0, y)) x = deriv initialProfile x :=
        congrArg (fun g : ℝ → ℝ => deriv g x) hinit
      rw [hder, hu.2.2.1 x]
    _ = -26 * Real.pi := initial_energy_integral

/-- The virial functional of a solution from the chosen initial data vanishes initially. -/
theorem virial_initial {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution initialProfile u) : F u 0 = 0 := by
  calc
    F u 0 = pInt (fun x => weight x * initialProfile x ^ 2) := by
      unfold F
      apply pInt_congr
      intro x
      rw [hu.2.2.1 x]
    _ = 0 := initial_virial_integral

/-- Conservation of the negative initial energy yields the Riccati inequality with positive drift. -/
theorem initialProfile_riccati {u : ℝ × ℝ → ℝ}
    (hu : IsGlobalSmoothSolution initialProfile u) (t : ℝ) (ht : 0 ≤ t) :
    124 * Real.pi + F u t ^ 2 / (48 * Real.pi) ≤ deriv (F u) t := by
  have h := virial_riccati hu t ht
  rw [energy_conserved hu t ht, energy_initial hu] at h
  linarith only [h]

/-- The cosine-coefficient modified KdV equation does not admit global smooth solutions
for every smooth spatially periodic initial profile. -/
theorem not_claim : ¬ OpenProblems.QEDE108.Claim := by
  intro h
  obtain ⟨u, hu⟩ := h initialProfile initialProfile_smooth initialProfile_periodic
  have hcont : Continuous (F u) :=
    continuous_iff_continuousAt.mpr
      (fun t => (virial_hasDerivAt_raw hu.1 t).continuousAt)
  refine scalar_contradiction (F u) hcont.continuousOn ?_ (virial_initial hu) ?_
  · intro t _
    exact (virial_hasDerivAt_raw hu.1 t).differentiableAt
  · intro t ht
    exact initialProfile_riccati hu t ht.1.le

end

end OpenProblems.QEDE108

/-- QED-E108 is false: some smooth periodic datum has no global smooth solution. -/
theorem solution : ¬ OpenProblems.QEDE108.Claim := OpenProblems.QEDE108.not_claim
