-- Prove2me | solution 1 for UnknownLoads.Refined.fluidU_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:41:18.962156+00:00
-- url     : https://prove2.me/submissions/66b47cc8-9ebf-4012-bcca-8f35778c67d0

import Mathlib
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load

open MeasureTheory Set Filter Topology

namespace UnknownLoads.Refined.FluidAux

open UnknownLoads.Refined

variable (D : LoadData)

/-- `λ` cut off outside `[0, T]`: measurable and bounded by `C` everywhere. -/
noncomputable def lc (s : ℝ) : ℝ := if s ∈ Icc 0 D.T then D.lam s else 0

lemma C_nonneg : 0 ≤ D.C :=
  (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)

lemma lc_measurable : Measurable (lc D) :=
  Measurable.ite measurableSet_Icc D.lam_measurable measurable_const

lemma lc_abs (s : ℝ) : |lc D s| ≤ D.C := by
  unfold lc
  split_ifs with h
  · rw [abs_of_nonneg (D.lam_nonneg s h)]; exact D.lam_le s h
  · simpa using C_nonneg D

lemma lc_eq {s : ℝ} (h : s ∈ Icc 0 D.T) : lc D s = D.lam s := by simp [lc, h]

lemma lc_integrable {a b : ℝ} : IntervalIntegrable (lc D) volume a b := by
  refine (intervalIntegrable_iff).2 ?_
  refine Measure.integrableOn_of_bounded (M := D.C) (by simp)
    (lc_measurable D).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact lc_abs D s)

lemma lc_exp_integrable (c : ℝ) {a b : ℝ} :
    IntervalIntegrable (fun s => lc D s * Real.exp (c * s)) volume a b :=
  (lc_integrable D).mul_continuousOn (by fun_prop)

/-- `Φ(t) = ∫₀ᵗ λ(s) e^{µs} ds`, using the cut-off rate. -/
noncomputable def Phi (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, lc D s * Real.exp (D.mu * s)

lemma Phi_continuous : Continuous (Phi D) := by
  unfold Phi
  exact intervalIntegral.continuous_primitive (fun a b => lc_exp_integrable D D.mu) 0

lemma cum_eq {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    D.cumRate t = ∫ s in (0 : ℝ)..t, lc D s := by
  unfold LoadData.cumRate
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact (lc_eq D ⟨hs.1, hs.2.trans ht.2⟩).symm

lemma fluid_eq (q0 : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    D.fluidU q0 t = Real.exp (-D.mu * t) * ((∑' i, q0 (i + 1)) + Phi D t) := by
  unfold LoadData.fluidU Phi
  have hμ := D.mu_pos
  have : (∫ s in (0 : ℝ)..t, D.rho s * D.mu * Real.exp (-D.mu * (t - s))) =
      Real.exp (-D.mu * t) * ∫ s in (0 : ℝ)..t, lc D s * Real.exp (D.mu * s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only
    rw [lc_eq D ⟨hs.1, hs.2.trans ht.2⟩, LoadData.rho,
      show -D.mu * (t - s) = -D.mu * t + D.mu * s by ring, Real.exp_add]
    field_simp
  rw [this]; ring

lemma kernel_int (s t : ℝ) :
    ∫ r in s..t, Real.exp (-D.mu * (r - s)) = (1 - Real.exp (-D.mu * (t - s))) / D.mu := by
  have hμ := D.mu_pos
  have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun r => -1 / D.mu * Real.exp (-D.mu * (r - s)))
      (Real.exp (-D.mu * (r - s))) r := by
    intro r _
    have h := ((((hasDerivAt_id' r).sub_const s).const_mul (-D.mu)).exp).const_mul (-1 / D.mu)
    refine h.congr_deriv ?_
    have hμ' := hμ.ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have hμ' := hμ.ne'
  field_simp
  ring

/-- Fubini: `µ ∫₀ᵗ e^{-µr} Φ(r) dr = ∫₀ᵗ λ − e^{-µt} Φ(t)`. -/
lemma fubini_step {t : ℝ} (ht : 0 ≤ t) :
    D.mu * ∫ r in (0 : ℝ)..t, Real.exp (-D.mu * r) * Phi D r =
      (∫ s in (0 : ℝ)..t, lc D s) - Real.exp (-D.mu * t) * Phi D t := by
  have hμ := D.mu_pos
  set S := Ioc (0 : ℝ) t with hS
  set F : ℝ → ℝ → ℝ := fun r s =>
    (Iic r).indicator (fun s => lc D s * Real.exp (-D.mu * (r - s))) s with hF
  have hint : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict S)) := by
    have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS]⟩
    refine Integrable.of_bound ?_ D.C ?_
    · apply Measurable.aestronglyMeasurable
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
      have : Function.uncurry F = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun p => lc D p.2 * Real.exp (-D.mu * (p.1 - p.2))) := by
        ext ⟨r, s⟩
        simp [hF, Set.indicator]
      rw [this]
      refine Measurable.indicator ?_ hset
      exact ((lc_measurable D).comp measurable_snd).mul (by fun_prop)
    · refine Eventually.of_forall (fun ⟨r, s⟩ => ?_)
      simp only [Function.uncurry_apply_pair, hF, Set.indicator, mem_Iic, Real.norm_eq_abs]
      split_ifs with hsr
      · rw [abs_mul, Real.abs_exp]
        have h1 : Real.exp (-D.mu * (r - s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith
        calc |lc D s| * Real.exp (-D.mu * (r - s)) ≤ D.C * 1 :=
              mul_le_mul (lc_abs D s) h1 (Real.exp_pos _).le (C_nonneg D)
          _ = D.C := mul_one _
      · simpa using C_nonneg D
  have hswap := integral_integral_swap hint
  -- left side
  have hL : (∫ r in S, ∫ s in S, F r s) = ∫ r in (0 : ℝ)..t, Real.exp (-D.mu * r) * Phi D r := by
    rw [intervalIntegral.integral_of_le ht]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [hF]
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : S ∩ Iic r = Ioc 0 r := by
      ext x; simp only [hS, mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hr.2⟩, h3⟩
    rw [hset, ← intervalIntegral.integral_of_le hr.1.le, Phi,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only
    rw [show -D.mu * (r - s) = -D.mu * r + D.mu * s by ring, Real.exp_add]; ring
  -- right side
  have hR : (∫ s in S, ∫ r in S, F r s) =
      ∫ s in (0 : ℝ)..t, lc D s * ((1 - Real.exp (-D.mu * (t - s))) / D.mu) := by
    rw [intervalIntegral.integral_of_le ht]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have : ∀ r, F r s = (Ici s).indicator (fun r => lc D s * Real.exp (-D.mu * (r - s))) r := by
      intro r
      simp only [hF, Set.indicator, mem_Iic, mem_Ici]
    simp only [this]
    rw [setIntegral_indicator measurableSet_Ici]
    have hset : S ∩ Ici s = Icc s t := by
      ext x; simp only [hS, mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_const_mul, kernel_int]
  have hfin : (∫ s in (0 : ℝ)..t, lc D s * ((1 - Real.exp (-D.mu * (t - s))) / D.mu)) =
      ((∫ s in (0 : ℝ)..t, lc D s) - Real.exp (-D.mu * t) * Phi D t) / D.mu := by
    have e : ∀ s, lc D s * ((1 - Real.exp (-D.mu * (t - s))) / D.mu) =
        (lc D s - Real.exp (-D.mu * t) * (lc D s * Real.exp (D.mu * s))) / D.mu := by
      intro s
      rw [show -D.mu * (t - s) = -D.mu * t + D.mu * s by ring, Real.exp_add]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (lc_integrable D)
      ((lc_exp_integrable D D.mu).const_mul _), intervalIntegral.integral_const_mul, Phi]
  rw [← hL, hswap, hR, hfin]
  field_simp

end UnknownLoads.Refined.FluidAux

open UnknownLoads.Refined UnknownLoads.Refined.FluidAux

theorem solution (D : LoadData) (q0 : ℕ → ℝ) :
    ContinuousOn (D.fluidU q0) (Icc 0 D.T) ∧
      ∀ t ∈ Icc 0 D.T, D.fluidU q0 t =
        D.fluidU q0 0 + D.cumRate t - D.mu * ∫ s in (0 : ℝ)..t, D.fluidU q0 s := by
  have hμ := D.mu_pos
  set A := ∑' i, q0 (i + 1) with hA
  have hcont : Continuous (fun t => Real.exp (-D.mu * t) * (A + Phi D t)) := by
    have := Phi_continuous D
    fun_prop
  refine ⟨?_, ?_⟩
  · exact hcont.continuousOn.congr (fun t ht => fluid_eq D q0 ht)
  · intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.T_pos.le⟩
    rw [fluid_eq D q0 ht, fluid_eq D q0 h0, cum_eq D ht]
    have hcongr : (∫ s in (0 : ℝ)..t, D.fluidU q0 s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-D.mu * s) * (A + Phi D s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact fluid_eq D q0 ⟨hs.1, hs.2.trans ht.2⟩
    rw [hcongr]
    have hsplit : (∫ s in (0 : ℝ)..t, Real.exp (-D.mu * s) * (A + Phi D s)) =
        A * (∫ s in (0 : ℝ)..t, Real.exp (-D.mu * s)) +
          ∫ s in (0 : ℝ)..t, Real.exp (-D.mu * s) * Phi D s := by
      have e : ∀ s, Real.exp (-D.mu * s) * (A + Phi D s) =
          A * Real.exp (-D.mu * s) + Real.exp (-D.mu * s) * Phi D s := fun s => by ring
      simp_rw [e]
      have := Phi_continuous D
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul]
    have hexp : (∫ s in (0 : ℝ)..t, Real.exp (-D.mu * s)) = (1 - Real.exp (-D.mu * t)) / D.mu := by
      have := kernel_int D 0 t
      simpa using this
    rw [hsplit, hexp, mul_add D.mu, fubini_step D ht.1]
    simp only [mul_zero, Real.exp_zero, Phi, intervalIntegral.integral_same]
    field_simp
    ring
