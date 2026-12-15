-- Prove2me | solution 1 for Arxiv1503_02159.one_point_derivative_phase_recovery
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:19:08.210408+00:00
-- url     : https://prove2.me/submissions/84fff0c8-51b6-4419-b113-0812f9967ca1

import Mathlib
import Definitions.hex_8d.hex_46.Def_Arxiv1503_02159_Basic

open MeasureTheory Filter Topology intervalIntegral

theorem prodR {A B α β : ℝ → ℝ} (hα : ∀ a b, IntervalIntegrable α volume a b)
    (hβ : ∀ a b, IntervalIntegrable β volume a b)
    (hA : ∀ a b, A b - A a = ∫ t in a..b, α t) (hB : ∀ a b, B b - B a = ∫ t in a..b, β t)
    (a b : ℝ) : A b * B b - A a * B a = ∫ t in a..b, (α t * B t + A t * β t) := by
  have eA : A = fun x => A a + ∫ t in a..x, α t := by
    funext x; have := hA a x; linarith
  have eB : B = fun x => B a + ∫ t in a..x, β t := by
    funext x; have := hB a x; linarith
  have acA : AbsolutelyContinuousOnInterval A a b := by
    rw [eA]
    exact (LipschitzWith.const (A a) |>.lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hα a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  have acB : AbsolutelyContinuousOnInterval B a b := by
    rw [eB]
    exact (LipschitzWith.const (B a) |>.lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hβ a b).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp))
  rw [← acA.integral_deriv_mul_eq_sub acB]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(hα a b).ae_hasDerivAt_integral, (hβ a b).ae_hasDerivAt_integral] with x h1 h2 hx
  have hx' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
  have d1 : deriv A x = α x := by
    rw [eA]; exact ((h1 hx' a (by simp)).const_add (A a)).deriv
  have d2 : deriv B x = β x := by
    rw [eB]; exact ((h2 hx' a (by simp)).const_add (B a)).deriv
  rw [d1, d2]

theorem int_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t).re = (∫ t in a..b, f t).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf)
theorem int_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ t in a..b, (f t).im = (∫ t in a..b, f t).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hf)

theorem ii_re {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t).re) volume a b :=
  intervalIntegrable_iff.mpr (Complex.reCLM.integrable_comp (intervalIntegrable_iff.mp h))
theorem ii_im {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => (f t).im) volume a b :=
  intervalIntegrable_iff.mpr (Complex.imCLM.integrable_comp (intervalIntegrable_iff.mp h))

theorem cont_of_int {A α : ℝ → ℂ} (hα : ∀ a b, IntervalIntegrable α volume a b)
    (hA : ∀ a b, A b - A a = ∫ t in a..b, α t) : Continuous A := by
  have : A = fun x => A 0 + ∫ t in (0:ℝ)..x, α t := by
    funext x; have := hA 0 x; rw [← this]; ring
  rw [this]
  exact continuous_const.add (intervalIntegral.continuous_primitive hα 0)

theorem prodC {A B α β : ℝ → ℂ} (hα : ∀ a b, IntervalIntegrable α volume a b)
    (hβ : ∀ a b, IntervalIntegrable β volume a b)
    (hA : ∀ a b, A b - A a = ∫ t in a..b, α t) (hB : ∀ a b, B b - B a = ∫ t in a..b, β t)
    (a b : ℝ) : A b * B b - A a * B a = ∫ t in a..b, (α t * B t + A t * β t) := by
  have cA := cont_of_int hα hA
  have cB := cont_of_int hβ hB
  have i1 : IntervalIntegrable (fun t => α t * B t) volume a b := (hα a b).mul_continuousOn cB.continuousOn
  have i2 : IntervalIntegrable (fun t => A t * β t) volume a b := (hβ a b).continuousOn_mul cA.continuousOn
  have hre : ∀ {f : ℝ → ℂ}, (∀ a b, IntervalIntegrable f volume a b) → ∀ a b, IntervalIntegrable (fun t => (f t).re) volume a b :=
    fun h a b => (ii_re (h a b))
  have him : ∀ {f : ℝ → ℂ}, (∀ a b, IntervalIntegrable f volume a b) → ∀ a b, IntervalIntegrable (fun t => (f t).im) volume a b :=
    fun h a b => (ii_im (h a b))
  have Are : ∀ a b, (A b).re - (A a).re = ∫ t in a..b, (α t).re := by
    intro a b; rw [int_re (hα a b), ← hA a b]; simp
  have Aim : ∀ a b, (A b).im - (A a).im = ∫ t in a..b, (α t).im := by
    intro a b; rw [int_im (hα a b), ← hA a b]; simp
  have Bre : ∀ a b, (B b).re - (B a).re = ∫ t in a..b, (β t).re := by
    intro a b; rw [int_re (hβ a b), ← hB a b]; simp
  have Bim : ∀ a b, (B b).im - (B a).im = ∫ t in a..b, (β t).im := by
    intro a b; rw [int_im (hβ a b), ← hB a b]; simp
  have p1 := prodR (hre hα) (hre hβ) Are Bre a b
  have p2 := prodR (him hα) (him hβ) Aim Bim a b
  have p3 := prodR (hre hα) (him hβ) Are Bim a b
  have p4 := prodR (him hα) (hre hβ) Aim Bre a b
  have r1 : IntervalIntegrable (fun t => (α t).re * (B t).re) volume a b := (ii_re (hα a b)).mul_continuousOn (Complex.continuous_re.comp cB).continuousOn
  have r2 : IntervalIntegrable (fun t => (A t).re * (β t).re) volume a b := (ii_re (hβ a b)).continuousOn_mul (Complex.continuous_re.comp cA).continuousOn
  have r3 : IntervalIntegrable (fun t => (α t).im * (B t).im) volume a b := (ii_im (hα a b)).mul_continuousOn (Complex.continuous_im.comp cB).continuousOn
  have r4 : IntervalIntegrable (fun t => (A t).im * (β t).im) volume a b := (ii_im (hβ a b)).continuousOn_mul (Complex.continuous_im.comp cA).continuousOn
  have r5 : IntervalIntegrable (fun t => (α t).re * (B t).im) volume a b := (ii_re (hα a b)).mul_continuousOn (Complex.continuous_im.comp cB).continuousOn
  have r6 : IntervalIntegrable (fun t => (A t).re * (β t).im) volume a b := (ii_im (hβ a b)).continuousOn_mul (Complex.continuous_re.comp cA).continuousOn
  have r7 : IntervalIntegrable (fun t => (α t).im * (B t).re) volume a b := (ii_im (hα a b)).mul_continuousOn (Complex.continuous_re.comp cB).continuousOn
  have r8 : IntervalIntegrable (fun t => (A t).im * (β t).re) volume a b := (ii_re (hβ a b)).continuousOn_mul (Complex.continuous_im.comp cA).continuousOn
  apply Complex.ext
  · rw [← int_re (i1.add i2)]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re]
    have : ∫ t in a..b, ((α t).re * (B t).re - (α t).im * (B t).im + ((A t).re * (β t).re - (A t).im * (β t).im)) = (∫ t in a..b, ((α t).re * (B t).re + (A t).re * (β t).re)) - ∫ t in a..b, ((α t).im * (B t).im + (A t).im * (β t).im) := by
      rw [← intervalIntegral.integral_sub]
      · congr 1; funext t; ring
      · exact r1.add r2
      · exact r3.add r4
    rw [this, ← p1, ← p2]; ring
  · rw [← int_im (i1.add i2)]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im]
    have : ∫ t in a..b, ((α t).re * (B t).im + (α t).im * (B t).re + ((A t).re * (β t).im + (A t).im * (β t).re)) = (∫ t in a..b, ((α t).re * (B t).im + (A t).re * (β t).im)) + ∫ t in a..b, ((α t).im * (B t).re + (A t).im * (β t).re) := by
      rw [← intervalIntegral.integral_add]
      · congr 1; funext t; ring
      · exact r5.add r6
      · exact r7.add r8
    rw [this, ← p3, ← p4]; ring

noncomputable section
open Complex in
theorem locInt {v : ℝ → ℝ} (hv : Integrable v) {ψ : ℝ → ℂ} (hc : Continuous ψ) (w : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun t => ((v t : ℂ) - w) * ψ t) volume a b := by
  have h1 : IntervalIntegrable (fun t => ((v t : ℂ) - w)) volume a b := by
    have : IntervalIntegrable (fun t => (v t : ℂ)) volume a b := hv.ofReal.intervalIntegrable
    exact this.sub intervalIntegrable_const
  exact h1.mul_continuousOn hc.continuousOn

theorem locInt2 {v : ℝ → ℝ} (hv : Integrable v) {ψ : ℝ → ℂ} (hc : Continuous ψ) (a b : ℝ) :
    IntervalIntegrable (fun t => (v t : ℂ) * ψ t) volume a b := by
  have : IntervalIntegrable (fun t => (v t : ℂ)) volume a b := hv.ofReal.intervalIntegrable
  exact this.mul_continuousOn hc.continuousOn

theorem Gform {v : ℝ → ℝ} (hv : Integrable v) (k c : ℝ) (hc : c ^ 2 = k ^ 2) {ψ : ℝ → ℂ}
    (hd : Differentiable ℝ ψ)
    (hD : ∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t) (a b : ℝ) :
    (Complex.exp (c * b * Complex.I) * (deriv ψ b - c * Complex.I * ψ b)) -
      (Complex.exp (c * a * Complex.I) * (deriv ψ a - c * Complex.I * ψ a)) =
      ∫ t in a..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) := by
  have cD : Continuous (deriv ψ) := cont_of_int (fun a b => locInt hv hd.continuous _ a b) hD
  have cψ := hd.continuous
  have F2 : ∀ a b, ψ b - ψ a = ∫ t in a..b, deriv ψ t := by
    intro a b
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (cD.intervalIntegrable _ _)]
  have hg : ∀ a b, (deriv ψ b - c * Complex.I * ψ b) - (deriv ψ a - c * Complex.I * ψ a) =
      ∫ t in a..b, (((v t : ℂ) - (k : ℂ) ^ 2) * ψ t - c * Complex.I * deriv ψ t) := by
    intro a b
    rw [intervalIntegral.integral_sub (locInt hv cψ _ a b) ((cD.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, ← hD, ← F2]
    ring
  have cE : Continuous (fun t : ℝ => (c : ℂ) * Complex.I * Complex.exp (c * t * Complex.I)) := by fun_prop
  have hE : ∀ a b : ℝ, Complex.exp (c * (b : ℝ) * Complex.I) - Complex.exp (c * (a : ℝ) * Complex.I) =
      ∫ t in a..b, (c * Complex.I * Complex.exp (c * t * Complex.I)) := by
    intro a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Complex.exp (c * t * Complex.I))]
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => (c : ℂ) * t * Complex.I) ((c : ℂ) * Complex.I) x := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (c : ℂ)).mul_const Complex.I
        simpa using this
      have := h1.cexp
      simpa [mul_comm] using this
    · exact cE.intervalIntegrable _ _
  have := prodC (A := fun t : ℝ => Complex.exp (c * t * Complex.I))
    (B := fun t => deriv ψ t - c * Complex.I * ψ t)
    (α := fun t => c * Complex.I * Complex.exp (c * t * Complex.I))
    (β := fun t => ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t - c * Complex.I * deriv ψ t)
    (fun a b => cE.intervalIntegrable _ _)
    (fun a b => (locInt hv cψ _ a b).sub ((cD.intervalIntegrable _ _).const_mul _))
    hE hg a b
  rw [this]
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  have hc' : (c : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast hc
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (Complex.exp (c * t * Complex.I) * ψ t) * hc' + (-(c:ℂ)^2 * Complex.exp (c * t * Complex.I) * ψ t) * hI

theorem uniq2 {l : Filter ℝ} [l.NeBot] (hl : ∀ d : ℝ, Tendsto (fun x : ℝ => x + d) l l) (k : ℝ)
    (hk : 0 < k) (α β : ℂ)
    (h : Tendsto (fun x : ℝ => α * Complex.exp (k * x * Complex.I) +
      β * Complex.exp (-(k * x * Complex.I))) l (𝓝 0)) : α = 0 ∧ β = 0 := by
  set d : ℝ := Real.pi / (2 * k) with hd
  have h2 := h.comp (hl d)
  have ed : Complex.exp (k * d * Complex.I) = Complex.I := by
    have : (k : ℂ) * d * Complex.I = (Real.pi / 2 : ℝ) * Complex.I := by
      have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [hd]; push_cast; field_simp
    rw [this, Complex.exp_mul_I]
    simp
  have ed' : Complex.exp (-(k * d * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, ed, Complex.inv_I]
  have e1 : ∀ x : ℝ, Complex.exp (k * ((x + d : ℝ) : ℂ) * Complex.I) = Complex.exp (k * x * Complex.I) * Complex.I := by
    intro x
    rw [show (k:ℂ) * ((x + d : ℝ) : ℂ) * Complex.I = k * x * Complex.I + k * d * Complex.I by push_cast; ring,
      Complex.exp_add, ed]
  have e2 : ∀ x : ℝ, Complex.exp (-(k * ((x + d : ℝ) : ℂ) * Complex.I)) = Complex.exp (-(k * x * Complex.I)) * (-Complex.I) := by
    intro x
    rw [show -((k:ℂ) * ((x + d : ℝ) : ℂ) * Complex.I) = -(k * x * Complex.I) + -(k * d * Complex.I) by push_cast; ring,
      Complex.exp_add, ed']
  have t1 := h.sub (h2.const_mul Complex.I)
  have t2 := h.add (h2.const_mul Complex.I)
  simp only [Function.comp, mul_zero, sub_zero, add_zero] at t1 t2
  have f1 : (fun x : ℝ => (α * Complex.exp (k * x * Complex.I) + β * Complex.exp (-(k * x * Complex.I))) -
      Complex.I * (α * Complex.exp (k * ((x + d : ℝ) : ℂ) * Complex.I) + β * Complex.exp (-(k * ((x + d : ℝ) : ℂ) * Complex.I)))) =
      fun x : ℝ => (2 * α) * Complex.exp (k * x * Complex.I) := by
    funext x; rw [e1, e2]; ring_nf; rw [Complex.I_sq]; ring
  have f2 : (fun x : ℝ => (α * Complex.exp (k * x * Complex.I) + β * Complex.exp (-(k * x * Complex.I))) +
      Complex.I * (α * Complex.exp (k * ((x + d : ℝ) : ℂ) * Complex.I) + β * Complex.exp (-(k * ((x + d : ℝ) : ℂ) * Complex.I)))) =
      fun x : ℝ => (2 * β) * Complex.exp (-(k * x * Complex.I)) := by
    funext x; rw [e1, e2]; ring_nf; rw [Complex.I_sq]; ring
  rw [f1] at t1; rw [f2] at t2
  have hn : ∀ x : ℝ, ‖Complex.exp (k * x * Complex.I)‖ = 1 := by
    intro x; rw [show (k:ℂ) * x * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hn' : ∀ x : ℝ, ‖Complex.exp (-(k * x * Complex.I))‖ = 1 := by
    intro x
    rw [show -((k:ℂ) * x * Complex.I) = ((-(k * x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have a1 := t1.norm
  have a2 := t2.norm
  simp only [norm_mul, hn, hn', norm_zero, mul_one] at a1 a2
  have b1 := tendsto_nhds_unique a1 tendsto_const_nhds
  have b2 := tendsto_nhds_unique a2 tendsto_const_nhds
  constructor
  · have : ‖(2:ℂ)‖ * ‖α‖ = 0 := b1.symm
    simpa using this
  · have : ‖(2:ℂ)‖ * ‖β‖ = 0 := b2.symm
    simpa using this
theorem sup_step {φ : ℝ → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (C : ℝ) (hC : ∀ x, φ x ≤ C) (a : ℝ) (θ : ℝ)
    (hθ : θ ≤ 1 / 2)
    (h : ∀ m : ℝ, 0 ≤ m → (∀ y, a < y → φ y ≤ m) → ∀ x, a < x → φ x ≤ θ * m) :
    ∀ y, a < y → φ y = 0 := by
  set S : Set ℝ := φ '' Set.Ioi a with hS
  have hne : S.Nonempty := ⟨φ (a + 1), a + 1, by simp, rfl⟩
  have hbdd : BddAbove S := ⟨C, by rintro _ ⟨y, _, rfl⟩; exact hC y⟩
  set m := sSup S with hm
  have hle : ∀ y, a < y → φ y ≤ m := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hm0 : 0 ≤ m := le_trans (hφ0 (a + 1)) (hle _ (by linarith))
  have h2 : m ≤ θ * m := csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact h m hm0 hle y hy)
  have h3 : m ≤ 0 := by nlinarith
  intro y hy
  exact le_antisymm (le_trans (hle y hy) h3) (hφ0 y)

theorem gron {w φ : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφc : Continuous φ) (C : ℝ) (hC : ∀ x, φ x ≤ C) (k : ℝ) (hk : 0 < k)
    (h : ∀ x, φ x ≤ (1 / k) * ∫ t in Set.Ioi x, w t * φ t) : ∀ x, φ x = 0 := by
  have hint : ∀ s : Set ℝ, IntegrableOn (fun t => w t * φ t) s := by
    intro s
    refine Integrable.integrableOn ?_
    refine Integrable.mono' (hw.norm.mul_const C) ?_ ?_
    · exact (hw.1.mul hφc.aestronglyMeasurable)
    · filter_upwards with t
      rw [norm_mul, Real.norm_of_nonneg (hw0 t), Real.norm_of_nonneg (hφ0 t)]
      exact mul_le_mul_of_nonneg_left (hC t) (hw0 t)
  have unif : ∀ (a : ℝ) (B : Set ℝ), MeasurableSet B → (∫ t in B, w t) ≤ k / 2 →
      (∀ t, a < t → t ∉ B → φ t = 0) → ∀ y, a < y → φ y = 0 := by
    intro a B hB hBw hz
    refine sup_step hφ0 C hC a (1 / 2) le_rfl ?_
    intro m hm0 hle x hx
    have h1 : ∫ t in Set.Ioi x, w t * φ t ≤ ∫ t in Set.Ioi x, B.indicator (fun t => m * w t) t := by
      refine setIntegral_mono_on (hint _) ?_ measurableSet_Ioi ?_
      · exact ((hw.const_mul m).indicator hB).integrableOn
      · intro t ht
        by_cases htB : t ∈ B
        · rw [Set.indicator_of_mem htB]
          calc w t * φ t ≤ w t * m := mul_le_mul_of_nonneg_left (hle t (lt_trans hx ht)) (hw0 t)
            _ = m * w t := mul_comm _ _
        · rw [Set.indicator_of_notMem htB, hz t (lt_trans hx ht) htB]; simp
    have h2 : ∫ t in Set.Ioi x, B.indicator (fun t => m * w t) t ≤ ∫ t, B.indicator (fun t => m * w t) t := by
      refine setIntegral_le_integral ((hw.const_mul m).indicator hB) ?_
      filter_upwards with t
      exact Set.indicator_nonneg (fun s _ => mul_nonneg hm0 (hw0 s)) t
    have h2' : ∫ t, B.indicator (fun t => m * w t) t = m * ∫ t in B, w t := by
      rw [MeasureTheory.integral_indicator hB, MeasureTheory.integral_const_mul]
    have h3 : m * ∫ t in B, w t ≤ m * (k / 2) := mul_le_mul_of_nonneg_left hBw hm0
    calc φ x ≤ (1 / k) * ∫ t in Set.Ioi x, w t * φ t := h x
      _ ≤ (1 / k) * (m * (k / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [h1, h2, h2', h3]
      _ = 1 / 2 * m := by field_simp
  have base : ∃ X0 : ℝ, ∀ y, X0 < y → φ y = 0 := by
    have hT := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hw.integrableOn tendsto_id
    have hev : ∀ᶠ b : ℝ in atTop, (∫ t in Set.Ioi (0:ℝ), w t) - k / 2 < ∫ t in (0:ℝ)..b, w t :=
      hT.eventually (lt_mem_nhds (by linarith))
    obtain ⟨X0, hX0⟩ := (hev.and (eventually_ge_atTop 0)).exists
    refine ⟨X0, ?_⟩
    have htail : ∫ t in Set.Ioi X0, w t ≤ k / 2 := by
      have := setIntegral_union (μ := volume) (f := w) (Set.Ioc_disjoint_Ioi (a := (0:ℝ)) (le_refl X0))
        measurableSet_Ioi hw.integrableOn hw.integrableOn
      rw [Set.Ioc_union_Ioi_eq_Ioi hX0.2] at this
      rw [intervalIntegral.integral_of_le hX0.2] at hX0
      linarith [hX0.1]
    exact unif X0 (Set.Ioi X0) measurableSet_Ioi htail (fun t ht htn => absurd ht htn)
  have step : ∀ c : ℝ, (∀ y, c < y → φ y = 0) → ∃ δ > 0, ∀ y, c - δ < y → φ y = 0 := by
    intro c hc
    have hcont : Continuous (fun x : ℝ => ∫ t in c..x, w t) :=
      intervalIntegral.continuous_primitive (fun a b => hw.intervalIntegrable) c
    have hev : ∀ᶠ x in 𝓝 c, (∫ t in c..x, w t) ∈ Set.Ioo (-(k / 2)) (k / 2) := by
      have := hcont.tendsto c
      simp only [intervalIntegral.integral_same] at this
      exact this.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, by positivity, ?_⟩
    have hlt : ∫ t in Set.Ioc (c - ε / 2) c, w t ≤ k / 2 := by
      have := hεs (y := c - ε / 2) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by linarith)] at this
      linarith [this.1]
    exact unif (c - ε / 2) (Set.Ioc (c - ε / 2) c) measurableSet_Ioc hlt (by
      intro t ht htn
      apply hc
      by_contra hcon
      exact htn ⟨ht, not_lt.mp hcon⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0⟩ := hcon
  set S : Set ℝ := {c | ∀ y, c < y → φ y = 0} with hS
  obtain ⟨X0, hX0⟩ := base
  have hne : S.Nonempty := ⟨X0, hX0⟩
  have hlb : ∀ c ∈ S, x0 ≤ c := by
    intro c hc
    by_contra hlt
    push Not at hlt
    have := hc x0 hlt
    exact hx0 this
  have hbdd : BddBelow S := ⟨x0, hlb⟩
  set c := sInf S with hc
  have hcS : c ∈ S := by
    intro y hy
    obtain ⟨c', hc'S, hc'y⟩ := exists_lt_of_csInf_lt hne hy
    exact hc'S y hc'y
  obtain ⟨δ, hδ, hz⟩ := step c hcS
  have : c - δ ∈ S := hz
  have := csInf_le hbdd this
  linarith

def GG (ψ : ℝ → ℂ) (c x : ℝ) : ℂ :=
  Complex.exp (c * x * Complex.I) * (deriv ψ x - c * Complex.I * ψ x)

theorem GG_form {v : ℝ → ℝ} (hv : Integrable v) (k c : ℝ) (hc : c ^ 2 = k ^ 2) {ψ : ℝ → ℂ}
    (hd : Differentiable ℝ ψ)
    (hD : ∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t) (a b : ℝ) :
    GG ψ c b - GG ψ c a = ∫ t in a..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) :=
  Gform hv k c hc hd hD a b

theorem GG_N {v : ℝ → ℝ} (hv : Integrable v) (k c : ℝ) (hc : c ^ 2 = k ^ 2) {ψ : ℝ → ℂ}
    (hd : Differentiable ℝ ψ)
    (hD : ∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t) (a b : ℝ) :
    (starRingEnd ℂ (GG ψ c b) * GG ψ c b - starRingEnd ℂ (GG ψ c a) * GG ψ c a) =
      ∫ t in a..b, (v t : ℂ) * (starRingEnd ℂ (ψ t) * deriv ψ t + ψ t * starRingEnd ℂ (deriv ψ t)) := by
  have cψ := hd.continuous
  have cD : Continuous (deriv ψ) := cont_of_int (fun a b => locInt hv hd.continuous _ a b) hD
  have cG : Continuous (GG ψ c) := by
    have : GG ψ c = fun x : ℝ => Complex.exp (c * x * Complex.I) * (deriv ψ x - c * Complex.I * ψ x) := rfl
    rw [this]; fun_prop
  have hF : ∀ a b, IntervalIntegrable (fun t => (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) volume a b := by
    intro a b
    exact (locInt2 hv cψ a b).mul_continuousOn (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * t * Complex.I)).continuousOn
  have hF' : ∀ a b, IntervalIntegrable (fun t => (v t : ℂ) * starRingEnd ℂ (ψ t) * Complex.exp (-(c * t * Complex.I))) volume a b := by
    intro a b
    exact (locInt2 hv (Complex.continuous_conj.comp cψ) a b).mul_continuousOn (by fun_prop : Continuous fun t : ℝ => Complex.exp (-(c * t * Complex.I))).continuousOn
  have hconj : ∀ a b, starRingEnd ℂ (GG ψ c b) - starRingEnd ℂ (GG ψ c a) =
      ∫ t in a..b, (v t : ℂ) * starRingEnd ℂ (ψ t) * Complex.exp (-(c * t * Complex.I)) := by
    intro a b
    rw [← map_sub, GG_form hv k c hc hd hD]
    have := (Complex.conjCLE.toContinuousLinearMap).intervalIntegral_comp_comm (hF a b)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, map_neg]
    ring_nf
  have := prodC (A := fun x => starRingEnd ℂ (GG ψ c x)) (B := GG ψ c)
    (α := fun t => (v t : ℂ) * starRingEnd ℂ (ψ t) * Complex.exp (-(c * t * Complex.I)))
    (β := fun t => (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) hF' hF hconj
    (fun a b => GG_form hv k c hc hd hD a b) a b
  rw [this]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [GG]
  have h1 : Complex.exp (-(c * t * Complex.I)) * Complex.exp (c * t * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  simp only [map_mul, map_sub, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg]
  rw [mul_neg]
  linear_combination ((v t : ℂ) * (starRingEnd ℂ (ψ t) * deriv ψ t + ψ t * starRingEnd ℂ (deriv ψ t))) * h1

theorem GG_rel (k : ℝ) (hk : 0 < k) (ψ : ℝ → ℂ) (x : ℝ) :
    2 * Complex.I * k * ψ x = Complex.exp (k * x * Complex.I) * GG ψ (-k) x -
      Complex.exp (-(k * x * Complex.I)) * GG ψ k x := by
  unfold GG
  have h1 : Complex.exp (((-k : ℝ) : ℂ) * x * Complex.I) = Complex.exp (-(k * x * Complex.I)) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (k * x * Complex.I) * Complex.exp (-(k * x * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  push_cast
  linear_combination (-(deriv ψ x) - (k:ℂ) * Complex.I * ψ x + (deriv ψ x) - k * Complex.I * ψ x) * h2 + 0

theorem GG_left {v : ℝ → ℝ} (hv : Integrable v) (k : ℝ) (hk : 0 < k) {ψ : ℝ → ℂ} (s21 : ℂ)
    (hd : Differentiable ℝ ψ)
    (hD : ∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t)
    (hv0 : ∀ x : ℝ, x < 0 → v x = 0)
    (hL : Tendsto (fun x : ℝ => ψ x - (Complex.exp (k * x * Complex.I) +
      s21 * Complex.exp (-(k * x * Complex.I)))) atBot (𝓝 0)) :
    ∀ x : ℝ, x < 0 → GG ψ k x = -(2 * k * Complex.I * s21) ∧ GG ψ (-k) x = 2 * k * Complex.I := by
  have const : ∀ c : ℝ, c ^ 2 = k ^ 2 → ∀ x : ℝ, x < 0 → GG ψ c x = GG ψ c (-1) := by
    intro c hc x hx
    have := GG_form hv k c hc hd hD (-1) x
    have h0 : ∫ t in (-1:ℝ)..x, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) = 0 := by
      have : ∫ t in (-1:ℝ)..x, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) = ∫ t in (-1:ℝ)..x, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t < 0 := by
          rcases Set.mem_uIcc.mp ht with h | h <;> linarith [h.2]
        simp [hv0 t ht']
      simpa using this
    rw [h0] at this
    exact sub_eq_zero.mp this
  set g1 := GG ψ k (-1)
  set g2 := GG ψ (-k) (-1)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h2k : (2 * Complex.I * k : ℂ) ≠ 0 := by simp [hk']
  have key : Tendsto (fun x : ℝ => (g2 / (2 * Complex.I * k) - 1) * Complex.exp (k * x * Complex.I) +
      (-g1 / (2 * Complex.I * k) - s21) * Complex.exp (-(k * x * Complex.I))) atBot (𝓝 0) := by
    refine hL.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    have hr := GG_rel k hk ψ x
    rw [const k rfl x hx, const (-k) (by ring) x hx] at hr
    have hψ : ψ x = (Complex.exp (k * x * Complex.I) * g2 - Complex.exp (-(k * x * Complex.I)) * g1) / (2 * Complex.I * k) := by
      rw [eq_div_iff h2k]; linear_combination hr
    rw [hψ]
    field_simp
    ring
  obtain ⟨a1, a2⟩ := uniq2 (l := atBot) (fun d => tendsto_atBot_add_const_right _ d tendsto_id) k hk _ _ key
  have e2 : g2 = 2 * k * Complex.I := by
    have := sub_eq_zero.mp (by simpa using a1 : g2 / (2 * Complex.I * k) - 1 = 0)
    rw [div_eq_iff h2k] at this; rw [this]; ring
  have e1 : g1 = -(2 * k * Complex.I * s21) := by
    have : -g1 / (2 * Complex.I * k) = s21 := sub_eq_zero.mp a2
    rw [div_eq_iff h2k] at this
    linear_combination -this
  intro x hx
  exact ⟨by rw [const k rfl x hx]; exact e1, by rw [const (-k) (by ring) x hx]; exact e2⟩

theorem F_int {v : ℝ → ℝ} (hv : Integrable v) (c : ℝ) {ψ : ℝ → ℂ} (cψ : Continuous ψ) (C : ℝ)
    (hbd : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun t : ℝ => (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) := by
  have cE : Continuous fun t : ℝ => Complex.exp (c * t * Complex.I) := by fun_prop
  refine Integrable.mono' (hv.norm.mul_const C) ?_ ?_
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hv.1).mul cψ.aestronglyMeasurable).mul cE.aestronglyMeasurable
  · filter_upwards with t
    have hn : ‖Complex.exp (c * t * Complex.I)‖ = 1 := by
      rw [show (c:ℂ) * t * Complex.I = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hn, mul_one, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hbd t) (norm_nonneg _)

theorem GG_right {v : ℝ → ℝ} (hv : Integrable v) (k c : ℝ) (hc : c ^ 2 = k ^ 2) {ψ : ℝ → ℂ}
    (hd : Differentiable ℝ ψ)
    (hD : ∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t)
    (C : ℝ) (hbd : ∀ x, ‖ψ x‖ ≤ C) :
    ∃ L : ℂ, Tendsto (GG ψ c) atTop (𝓝 L) ∧
      ∀ x : ℝ, GG ψ c x = L - ∫ t in Set.Ioi x, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) := by
  have hFi := F_int hv c hd.continuous C hbd
  have hT : ∀ x : ℝ, Tendsto (fun b : ℝ => ∫ t in x..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) atTop
      (𝓝 (∫ t in Set.Ioi x, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I))) :=
    fun x => intervalIntegral_tendsto_integral_Ioi x hFi.integrableOn tendsto_id
  refine ⟨GG ψ c 0 + ∫ t in Set.Ioi 0, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I), ?_, ?_⟩
  · have : (fun b => GG ψ c b) = fun b => GG ψ c 0 + ∫ t in (0:ℝ)..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) := by
      funext b; rw [← GG_form hv k c hc hd hD 0 b]; ring
    exact ((hT 0).const_add _).congr (fun b => (congrFun this b).symm)
  · intro x
    have h1 : Tendsto (fun b => GG ψ c b) atTop (𝓝 (GG ψ c 0 + ∫ t in Set.Ioi 0, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I))) := by
      have : (fun b => GG ψ c b) = fun b => GG ψ c 0 + ∫ t in (0:ℝ)..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I) := by
        funext b; rw [← GG_form hv k c hc hd hD 0 b]; ring
      exact ((hT 0).const_add _).congr (fun b => (congrFun this b).symm)
    have h2 : Tendsto (fun b => GG ψ c x + ∫ t in x..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) atTop
        (𝓝 (GG ψ c x + ∫ t in Set.Ioi x, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I))) :=
      (hT x).const_add _
    have h3 : (fun b => GG ψ c x + ∫ t in x..b, (v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)) = fun b => GG ψ c b := by
      funext b; rw [← GG_form hv k c hc hd hD x b]; ring
    rw [h3] at h2
    have := tendsto_nhds_unique h1 h2
    linear_combination -this

theorem normE (c t : ℝ) : ‖Complex.exp (c * t * Complex.I)‖ = 1 := by
  rw [show (c:ℂ) * t * Complex.I = ((c * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem normF (v : ℝ → ℝ) (ψ : ℝ → ℂ) (c t : ℝ) :
    ‖(v t : ℂ) * ψ t * Complex.exp (c * t * Complex.I)‖ = |v t| * ‖ψ t‖ := by
  rw [norm_mul, norm_mul, normE, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem tendsto_mulE {l : Filter ℝ} {f : ℝ → ℂ} (c : ℝ) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x : ℝ => Complex.exp (c * x * Complex.I) * f x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  simpa [norm_mul, normE] using hf

theorem key_s22 {v : ℝ → ℝ} (hvA : Arxiv1503_02159.IsAdmissiblePotential v) (k : ℝ) (hk : 0 < k)
    (ψ : ℝ → ℂ) (s21 s22 : ℂ) (hψ : Arxiv1503_02159.IsScatteringSolution v k ψ s21 s22) :
    ‖s21‖ < 1 ∧ ∀ x : ℝ, x < 0 → ψ x = Complex.exp (k * x * Complex.I) +
      s21 * Complex.exp (-(k * x * Complex.I)) := by
  obtain ⟨hd, hD, ⟨C, hC⟩, hL, hR⟩ := hψ
  have hv := hvA.1
  have hv0 := hvA.2.2
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h2k : (2 * Complex.I * k : ℂ) ≠ 0 := by simp [hk']
  have hleft := GG_left hv k hk s21 hd hD hv0 hL
  have hpsi : ∀ x : ℝ, x < 0 → ψ x = Complex.exp (k * x * Complex.I) +
      s21 * Complex.exp (-(k * x * Complex.I)) := by
    intro x hx
    have hr := GG_rel k hk ψ x
    rw [(hleft x hx).1, (hleft x hx).2] at hr
    have : (2 * Complex.I * k : ℂ) * ψ x = (2 * Complex.I * k) * (Complex.exp (k * x * Complex.I) +
      s21 * Complex.exp (-(k * x * Complex.I))) := by
      linear_combination hr
    exact mul_left_cancel₀ h2k this
  -- right limits
  obtain ⟨L, hLt, hLr⟩ := GG_right hv k k rfl hd hD C hC
  obtain ⟨M, hMt, hMr⟩ := GG_right hv k (-k) (by ring) hd hD C hC
  have hLM : L = 0 ∧ M = 2 * Complex.I * k * s22 := by
    have key : Tendsto (fun x : ℝ => (M / (2 * Complex.I * k) - s22) * Complex.exp (k * x * Complex.I) +
        (-L / (2 * Complex.I * k)) * Complex.exp (-(k * x * Complex.I))) atTop (𝓝 0) := by
      have z1 : Tendsto (fun x : ℝ => (GG ψ (-k) x - M) / (2 * Complex.I * k)) atTop (𝓝 0) := by
        simpa using (hMt.sub_const M).div_const (2 * Complex.I * k)
      have z2 : Tendsto (fun x : ℝ => (GG ψ k x - L) / (2 * Complex.I * k)) atTop (𝓝 0) := by
        simpa using (hLt.sub_const L).div_const (2 * Complex.I * k)
      have t1 := tendsto_mulE (l := atTop) k z1
      have t2 := tendsto_mulE (l := atTop) (-k) z2
      have t4 := (hR.sub t1).add t2
      simp only [sub_zero, add_zero] at t4
      refine t4.congr (fun x => ?_)
      have hr := GG_rel k hk ψ x
      have h1 : Complex.exp (((-k : ℝ) : ℂ) * x * Complex.I) = Complex.exp (-(k * x * Complex.I)) := by
        congr 1; push_cast; ring
      have hψx : ψ x = (Complex.exp (k * x * Complex.I) * GG ψ (-k) x - Complex.exp (-(k * x * Complex.I)) * GG ψ k x) / (2 * Complex.I * k) := by
        rw [eq_div_iff h2k]; linear_combination hr
      rw [h1, hψx]
      have e2 : Complex.exp (k * x * Complex.I) * Complex.exp (-(k * x * Complex.I)) = 1 := by
        rw [← Complex.exp_add]; simp
      field_simp
      ring
    obtain ⟨a1, a2⟩ := uniq2 (l := atTop) (fun d => tendsto_atTop_add_const_right _ d tendsto_id) k hk _ _ key
    refine ⟨?_, ?_⟩
    · have : -L / (2 * Complex.I * k) = 0 := a2
      rcases div_eq_zero_iff.mp this with h | h
      · simpa using h
      · exact absurd h h2k
    · have : M / (2 * Complex.I * k) = s22 := sub_eq_zero.mp a1
      rw [div_eq_iff h2k] at this; rw [this]; ring
  obtain ⟨hL0, hM0⟩ := hLM
  have hN : ∀ b : ℝ, ‖GG ψ (-k) b‖ ^ 2 - ‖GG ψ k b‖ ^ 2 = 4 * k ^ 2 - 4 * k ^ 2 * ‖s21‖ ^ 2 := by
    intro b
    have e1 := GG_N hv k (-k) (by ring) hd hD (-1) b
    have e2 := GG_N hv k k rfl hd hD (-1) b
    have e := e1.trans e2.symm
    have hl1 := (hleft (-1) (by norm_num)).1
    have hl2 := (hleft (-1) (by norm_num)).2
    rw [hl1, hl2] at e
    simp only [Complex.conj_mul'] at e
    have n1 : ‖(2 * k * Complex.I : ℂ)‖ = 2 * k := by
      simp [abs_of_pos hk]
    have n2 : ‖-(2 * k * Complex.I * s21)‖ = 2 * k * ‖s21‖ := by
      rw [norm_neg, norm_mul, n1]
    rw [n1, n2] at e
    have e' : ‖GG ψ (-k) b‖ ^ 2 - (2 * k) ^ 2 = ‖GG ψ k b‖ ^ 2 - (2 * k * ‖s21‖) ^ 2 := by
      exact_mod_cast e
    nlinarith [e']
  have hbal : ‖s22‖ ^ 2 = 1 - ‖s21‖ ^ 2 := by
    have hlim : Tendsto (fun x : ℝ => ‖GG ψ (-k) x‖ ^ 2 - ‖GG ψ k x‖ ^ 2) atTop
        (𝓝 (‖M‖ ^ 2 - ‖L‖ ^ 2)) := ((hMt.norm).pow 2).sub ((hLt.norm).pow 2)
    have hconst : Tendsto (fun x : ℝ => ‖GG ψ (-k) x‖ ^ 2 - ‖GG ψ k x‖ ^ 2) atTop
        (𝓝 (4 * k ^ 2 - 4 * k ^ 2 * ‖s21‖ ^ 2)) := by
      simp only [hN]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hlim hconst
    rw [hL0, hM0] at this
    have n1 : ‖(2 * Complex.I * k * s22 : ℂ)‖ = 2 * k * ‖s22‖ := by
      rw [norm_mul, norm_mul, norm_mul]; simp [abs_of_pos hk]
    rw [n1] at this
    have hk2 : 0 < k ^ 2 := by positivity
    simp only [norm_zero] at this
    nlinarith [this, hk2]
  have hs22 : s22 ≠ 0 := by
    intro h0
    rw [h0] at hM0
    simp at hM0
    have key : ∀ x : ℝ, ‖ψ x‖ ≤ (1 / k) * ∫ t in Set.Ioi x, |v t| * ‖ψ t‖ := by
      intro x
      have hr := GG_rel k hk ψ x
      have b1 : ‖GG ψ k x‖ ≤ ∫ t in Set.Ioi x, |v t| * ‖ψ t‖ := by
        rw [hLr x, hL0, zero_sub, norm_neg]
        calc ‖∫ t in Set.Ioi x, (v t : ℂ) * ψ t * Complex.exp (k * t * Complex.I)‖
            ≤ ∫ t in Set.Ioi x, ‖(v t : ℂ) * ψ t * Complex.exp (k * t * Complex.I)‖ := norm_integral_le_integral_norm _
          _ = _ := by simp only [normF]
      have b2 : ‖GG ψ (-k) x‖ ≤ ∫ t in Set.Ioi x, |v t| * ‖ψ t‖ := by
        rw [hMr x, hM0, zero_sub, norm_neg]
        calc ‖∫ t in Set.Ioi x, (v t : ℂ) * ψ t * Complex.exp (((-k : ℝ) : ℂ) * t * Complex.I)‖
            ≤ ∫ t in Set.Ioi x, ‖(v t : ℂ) * ψ t * Complex.exp (((-k : ℝ) : ℂ) * t * Complex.I)‖ := norm_integral_le_integral_norm _
          _ = _ := by simp only [normF]
      have b3 : ‖(2 * Complex.I * k : ℂ) * ψ x‖ ≤ ‖GG ψ (-k) x‖ + ‖GG ψ k x‖ := by
        rw [hr]
        calc _ ≤ ‖Complex.exp (k * x * Complex.I) * GG ψ (-k) x‖ + ‖Complex.exp (-(k * x * Complex.I)) * GG ψ k x‖ := norm_sub_le _ _
          _ = _ := by
            rw [norm_mul, norm_mul, normE]
            have : ‖Complex.exp (-(k * x * Complex.I))‖ = 1 := by
              have := normE (-k) x
              rw [show (((-k : ℝ)) : ℂ) * x * Complex.I = -(k * x * Complex.I) by push_cast; ring] at this
              exact this
            rw [this]; ring
      have n1 : ‖(2 * Complex.I * k : ℂ)‖ = 2 * k := by simp [abs_of_pos hk]
      rw [norm_mul, n1] at b3
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk]
      nlinarith
    have hzero := gron (w := fun t => |v t|) (φ := fun x => ‖ψ x‖) hv.abs (fun x => abs_nonneg _)
      (fun x => norm_nonneg _) hd.continuous.norm C hC k hk key
    have hψ0 : ∀ x, ψ x = 0 := fun x => norm_eq_zero.mp (hzero x)
    have t := hL.neg
    have : (fun x : ℝ => -(ψ x - (Complex.exp (k * x * Complex.I) + s21 * Complex.exp (-(k * x * Complex.I))))) =
        fun x : ℝ => (1 : ℂ) * Complex.exp (k * x * Complex.I) + s21 * Complex.exp (-(k * x * Complex.I)) := by
      funext x; rw [hψ0 x]; ring
    rw [this, neg_zero] at t
    have := (uniq2 (l := atBot) (fun d => tendsto_atBot_add_const_right _ d tendsto_id) k hk _ _ t).1
    exact one_ne_zero this
  refine ⟨?_, hpsi⟩
  have hpos : 0 < ‖s22‖ := norm_pos_iff.mpr hs22
  nlinarith [norm_nonneg s21]

theorem expI_re (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
theorem expI_im (θ : ℝ) : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem sqnorm (s : ℂ) (k y : ℝ) :
    ‖Complex.exp (k * y * Complex.I) + s * Complex.exp (-(k * y * Complex.I))‖ ^ 2 =
      1 + (s.re ^ 2 + s.im ^ 2) + 2 * s.re * Real.cos (2 * k * y) + 2 * s.im * Real.sin (2 * k * y) := by
  have h1 : Complex.exp (k * y * Complex.I) = ⟨Real.cos (k * y), Real.sin (k * y)⟩ := by
    apply Complex.ext
    · have := expI_re (k * y); push_cast at this; simpa using this
    · have := expI_im (k * y); push_cast at this; simpa using this
  have h2 : Complex.exp (-(k * y * Complex.I)) = ⟨Real.cos (k * y), -Real.sin (k * y)⟩ := by
    apply Complex.ext
    · have := expI_re (-(k * y)); push_cast at this; simpa using this
    · have := expI_im (-(k * y)); push_cast at this; simpa using this
  rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have c2 : Real.cos (2 * k * y) = Real.cos (k * y) ^ 2 - Real.sin (k * y) ^ 2 := by
    rw [show 2 * k * y = 2 * (k * y) by ring, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (k * y)]
  have s2 : Real.sin (2 * k * y) = 2 * Real.sin (k * y) * Real.cos (k * y) := by
    rw [show 2 * k * y = 2 * (k * y) by ring, Real.sin_two_mul]
  rw [c2, s2]
  nlinarith [Real.sin_sq_add_cos_sq (k * y)]

theorem wparts (s : ℂ) (k x : ℝ) :
    (s * Complex.exp (-(2 * k * x * Complex.I))).re = s.re * Real.cos (2 * k * x) + s.im * Real.sin (2 * k * x) ∧
    (s * Complex.exp (-(2 * k * x * Complex.I))).im = s.im * Real.cos (2 * k * x) - s.re * Real.sin (2 * k * x) := by
  have h2 : Complex.exp (-(2 * k * x * Complex.I)) = ⟨Real.cos (2 * k * x), -Real.sin (2 * k * x)⟩ := by
    apply Complex.ext
    · have := expI_re (-(2 * k * x)); push_cast at this; simpa using this
    · have := expI_im (-(2 * k * x)); push_cast at this; simpa using this
  rw [h2]
  simp only [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

open Arxiv1503_02159 in
theorem solution (v : ℝ → ℝ) (hv : IsAdmissiblePotential v)
    (k : ℝ) (hk : 0 < k) (ψ : ℝ → ℂ) (s21 s22 : ℂ) (hψ : IsScatteringSolution v k ψ s21 s22)
    (x : ℝ) (hx : x < 0) :
    0 < ‖ψ x‖ ^ 2 - (s21 * Complex.exp (-(2 * k * x * Complex.I))).im ^ 2 ∧
    (s21 * Complex.exp (-(2 * k * x * Complex.I))).re =
      -1 + Real.sqrt (‖ψ x‖ ^ 2 - (s21 * Complex.exp (-(2 * k * x * Complex.I))).im ^ 2) ∧
    (s21 * Complex.exp (-(2 * k * x * Complex.I))).im =
      1 / (4 * k) * deriv (fun y => ‖ψ y‖ ^ 2) x := by
  obtain ⟨hs, hpsi⟩ := key_s22 hv k hk ψ s21 s22 hψ
  obtain ⟨hr, hi⟩ := wparts s21 k x
  set a := s21.re with ha
  set b := s21.im with hb
  have hn : ‖s21‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : a ^ 2 + b ^ 2 < 1 := by
    rw [← hn]; have := norm_nonneg s21; nlinarith
  have hsc := Real.sin_sq_add_cos_sq (2 * k * x)
  have hpsix : ‖ψ x‖ ^ 2 = 1 + (a ^ 2 + b ^ 2) + 2 * a * Real.cos (2 * k * x) + 2 * b * Real.sin (2 * k * x) := by
    rw [hpsi x hx]; exact sqnorm s21 k x
  set r := a * Real.cos (2 * k * x) + b * Real.sin (2 * k * x) with hrr
  set m := b * Real.cos (2 * k * x) - a * Real.sin (2 * k * x) with hmm
  have hrm : r ^ 2 + m ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [hrr, hmm]; nlinarith [hsc]
  have hdiff : ‖ψ x‖ ^ 2 - m ^ 2 = (1 + r) ^ 2 := by
    rw [hpsix]; nlinarith [hrm]
  have hr1 : 0 < 1 + r := by nlinarith [sq_nonneg m, sq_nonneg (r + 1)]
  rw [hr, hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff]; positivity
  · rw [hdiff, Real.sqrt_sq hr1.le]; ring
  · have hev : (fun y : ℝ => ‖ψ y‖ ^ 2) =ᶠ[𝓝 x] fun y => (1 + (a ^ 2 + b ^ 2)) + 2 * a * Real.cos (2 * k * y) + 2 * b * Real.sin (2 * k * y) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [hpsi y hy, sqnorm]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => (1 + (a ^ 2 + b ^ 2)) + 2 * a * Real.cos (2 * k * y) + 2 * b * Real.sin (2 * k * y))
        (2 * a * (-Real.sin (2 * k * x) * (2 * k)) + 2 * b * (Real.cos (2 * k * x) * (2 * k))) x := by
      have h0 : HasDerivAt (fun y : ℝ => 2 * k * y) (2 * k) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * k)
      exact ((h0.cos.const_mul (2 * a)).const_add (1 + (a ^ 2 + b ^ 2))).add (h0.sin.const_mul (2 * b))
    rw [hd.deriv, hmm]
    field_simp
    ring
