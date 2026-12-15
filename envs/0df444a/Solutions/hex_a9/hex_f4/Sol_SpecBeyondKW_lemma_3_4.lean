-- Prove2me | solution 1 for SpecBeyondKW.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:17:33.714351+00:00
-- url     : https://prove2.me/submissions/30e8d463-f8ac-4fa9-80dc-399f0abf5a52

import Mathlib
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW_L34

open SpecBeyondKW

lemma v_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v c : ℝ}
    (h : IsSubGamma P X v c) : 0 ≤ v := by
  obtain ⟨hP, hX, hb⟩ := h
  set μ := ∫ x, X x ∂P
  -- pick t ≠ 0 with c * |t| < 1
  set t : ℝ := 1 / (|c| + 1) with ht
  have htpos : 0 < t := by positivity
  have hct : c * |t| < 1 := by
    rw [abs_of_pos htpos, ht]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [le_abs_self c]
  obtain ⟨hint, hle⟩ := hb t hct
  have hge : 1 ≤ ∫ ω, Real.exp (t * (X ω - μ)) ∂P := by
    have h1 : ∫ ω, (1 + t * (X ω - μ)) ∂P = 1 := by
      have hI : Integrable (fun ω => t * (X ω - μ)) P := (hX.sub (integrable_const μ)).const_mul t
      rw [integral_add (integrable_const _) hI, integral_const_mul,
        integral_sub hX (integrable_const μ)]
      simp [μ]
    rw [← h1]
    exact integral_mono ((integrable_const _).add ((hX.sub (integrable_const μ)).const_mul t))
      hint (fun ω => by
        have := Real.add_one_le_exp (t * (X ω - μ))
        simp only; linarith)
  have hden : 0 < 2 * (1 - c * |t|) := by linarith
  have : 0 ≤ v * t ^ 2 / (2 * (1 - c * |t|)) := by
    have := le_trans hge hle
    have := Real.one_le_exp_iff.mp this
    exact this
  have h2 : 0 ≤ v * t ^ 2 := by
    have := mul_nonneg this hden.le
    rwa [div_mul_cancel₀ _ hden.ne'] at this
  have ht2 : 0 < t ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_left h2 ht2

lemma mul_le_half (x y s : ℝ) (hs : 0 < s) : x * y ≤ (s * x ^ 2 + y ^ 2 / s) / 2 := by
  have : 0 ≤ (s * x - y) ^ 2 / s := by positivity
  have e : (s * x - y) ^ 2 / s = s * x ^ 2 - 2 * (x * y) + y ^ 2 / s := by
    field_simp; ring
  linarith

end SpecBeyondKW_L34

open SpecBeyondKW SpecBeyondKW_L34 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : Ω → ℝ)
    (v₁ c₁ v₂ c₂ : ℝ) (h₁ : IsSubGamma P X₁ v₁ c₁) (h₂ : IsSubGamma P X₂ v₂ c₂) :
    (∀ Δ : ℝ, IsSubGamma P (fun ω => X₁ ω + Δ) v₁ c₁) ∧
      (∀ lam : ℝ, IsSubGamma P (fun ω => lam * X₁ ω) (lam ^ 2 * v₁) (|lam| * c₁)) ∧
      IsSubGamma P (fun ω => X₁ ω + X₂ ω) (2 * (v₁ + v₂)) (2 * max c₁ c₂) := by
  have hv₁ := v_nonneg h₁
  have hv₂ := v_nonneg h₂
  obtain ⟨hP, hX₁, hb₁⟩ := h₁
  obtain ⟨-, hX₂, hb₂⟩ := h₂
  refine ⟨fun Δ => ?_, fun lam => ?_, ?_⟩
  · refine ⟨hP, hX₁.add (integrable_const Δ), fun t ht => ?_⟩
    have hm : ∫ x, (X₁ x + Δ) ∂P = (∫ x, X₁ x ∂P) + Δ := by
      rw [integral_add hX₁ (integrable_const Δ)]; simp
    have e : (fun ω => Real.exp (t * (X₁ ω + Δ - ∫ x, (X₁ x + Δ) ∂P)))
        = fun ω => Real.exp (t * (X₁ ω - ∫ x, X₁ x ∂P)) := by
      funext ω; rw [hm]; ring_nf
    rw [e]; exact hb₁ t ht
  · refine ⟨hP, hX₁.const_mul lam, fun t ht => ?_⟩
    have hm : ∫ x, lam * X₁ x ∂P = lam * ∫ x, X₁ x ∂P := integral_const_mul _ _
    have e : (fun ω => Real.exp (t * (lam * X₁ ω - ∫ x, lam * X₁ x ∂P)))
        = fun ω => Real.exp ((t * lam) * (X₁ ω - ∫ x, X₁ x ∂P)) := by
      funext ω; rw [hm]; ring_nf
    have ht' : c₁ * |t * lam| < 1 := by rw [abs_mul]; linarith [show c₁ * (|t| * |lam|) = |lam| * c₁ * |t| by ring]
    obtain ⟨hi, hle⟩ := hb₁ (t * lam) ht'
    rw [e]
    refine ⟨hi, hle.trans (le_of_eq ?_)⟩
    congr 1
    rw [abs_mul]; ring
  · refine ⟨hP, hX₁.add hX₂, fun t ht => ?_⟩
    set μ₁ := ∫ x, X₁ x ∂P
    set μ₂ := ∫ x, X₂ x ∂P
    have hm : ∫ x, (X₁ x + X₂ x) ∂P = μ₁ + μ₂ := integral_add hX₁ hX₂
    have e : (fun ω => Real.exp (t * (X₁ ω + X₂ ω - ∫ x, (X₁ x + X₂ x) ∂P)))
        = fun ω => Real.exp (t * (X₁ ω - μ₁)) * Real.exp (t * (X₂ ω - μ₂)) := by
      funext ω; rw [hm, ← Real.exp_add]; ring_nf
    rw [e]
    have hc₁ : c₁ * |2 * t| < 1 := by
      rw [abs_mul, abs_two]
      have := le_max_left c₁ c₂
      nlinarith [abs_nonneg t]
    have hc₂ : c₂ * |2 * t| < 1 := by
      rw [abs_mul, abs_two]
      have := le_max_right c₁ c₂
      nlinarith [abs_nonneg t]
    obtain ⟨hi₁, hle₁⟩ := hb₁ (2 * t) hc₁
    obtain ⟨hi₂, hle₂⟩ := hb₂ (2 * t) hc₂
    have sq₁ : ∀ ω, Real.exp ((2 * t) * (X₁ ω - μ₁)) = Real.exp (t * (X₁ ω - μ₁)) ^ 2 := by
      intro ω; rw [sq, ← Real.exp_add]; ring_nf
    have sq₂ : ∀ ω, Real.exp ((2 * t) * (X₂ ω - μ₂)) = Real.exp (t * (X₂ ω - μ₂)) ^ 2 := by
      intro ω; rw [sq, ← Real.exp_add]; ring_nf
    set α₁ := v₁ * t ^ 2 / (1 - 2 * c₁ * |t|)
    set α₂ := v₂ * t ^ 2 / (1 - 2 * c₂ * |t|)
    have hA : ∫ ω, Real.exp ((2 * t) * (X₁ ω - μ₁)) ∂P ≤ Real.exp (2 * α₁) := by
      refine hle₁.trans (le_of_eq ?_); congr 1
      rw [abs_mul, abs_two]; simp only [α₁]; field_simp
    have hB : ∫ ω, Real.exp ((2 * t) * (X₂ ω - μ₂)) ∂P ≤ Real.exp (2 * α₂) := by
      refine hle₂.trans (le_of_eq ?_); congr 1
      rw [abs_mul, abs_two]; simp only [α₂]; field_simp
    set s := Real.exp (α₂ - α₁)
    have hs : 0 < s := Real.exp_pos _
    have hmeas : AEStronglyMeasurable
        (fun ω => Real.exp (t * (X₁ ω - μ₁)) * Real.exp (t * (X₂ ω - μ₂))) P := by
      have m1 := hX₁.aestronglyMeasurable
      have m2 := hX₂.aestronglyMeasurable
      exact ((Real.continuous_exp.comp_aestronglyMeasurable
        ((m1.sub aestronglyMeasurable_const).const_mul t))).mul
        (Real.continuous_exp.comp_aestronglyMeasurable
          ((m2.sub aestronglyMeasurable_const).const_mul t))
    have hdom : Integrable (fun ω => (s * Real.exp ((2 * t) * (X₁ ω - μ₁))
        + Real.exp ((2 * t) * (X₂ ω - μ₂)) / s) / 2) P :=
      ((hi₁.const_mul s).add (hi₂.div_const s)).div_const 2
    have hpt : ∀ ω, Real.exp (t * (X₁ ω - μ₁)) * Real.exp (t * (X₂ ω - μ₂)) ≤
        (s * Real.exp ((2 * t) * (X₁ ω - μ₁)) + Real.exp ((2 * t) * (X₂ ω - μ₂)) / s) / 2 := by
      intro ω; rw [sq₁, sq₂]; exact mul_le_half _ _ _ hs
    have hint : Integrable
        (fun ω => Real.exp (t * (X₁ ω - μ₁)) * Real.exp (t * (X₂ ω - μ₂))) P := by
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt ω
    refine ⟨hint, ?_⟩
    calc ∫ ω, Real.exp (t * (X₁ ω - μ₁)) * Real.exp (t * (X₂ ω - μ₂)) ∂P
        ≤ ∫ ω, (s * Real.exp ((2 * t) * (X₁ ω - μ₁))
            + Real.exp ((2 * t) * (X₂ ω - μ₂)) / s) / 2 ∂P := integral_mono hint hdom hpt
      _ = (s * ∫ ω, Real.exp ((2 * t) * (X₁ ω - μ₁)) ∂P
            + (∫ ω, Real.exp ((2 * t) * (X₂ ω - μ₂)) ∂P) / s) / 2 := by
          rw [integral_div, integral_add (hi₁.const_mul s) (hi₂.div_const s), integral_const_mul,
            integral_div]
      _ ≤ (s * Real.exp (2 * α₁) + Real.exp (2 * α₂) / s) / 2 := by
          gcongr
      _ = Real.exp (α₁ + α₂) := by
          have e1 : s * Real.exp (2 * α₁) = Real.exp (α₁ + α₂) := by
            simp only [s]; rw [← Real.exp_add]; ring_nf
          have e2 : Real.exp (2 * α₂) / s = Real.exp (α₁ + α₂) := by
            simp only [s]; rw [← Real.exp_sub]; ring_nf
          rw [e1, e2]; ring
      _ ≤ Real.exp (2 * (v₁ + v₂) * t ^ 2 / (2 * (1 - 2 * max c₁ c₂ * |t|))) := by
          apply Real.exp_le_exp.mpr
          have hd : 0 < 1 - 2 * max c₁ c₂ * |t| := by linarith
          have hd₁ : 1 - 2 * max c₁ c₂ * |t| ≤ 1 - 2 * c₁ * |t| := by
            have := le_max_left c₁ c₂; nlinarith [abs_nonneg t]
          have hd₂ : 1 - 2 * max c₁ c₂ * |t| ≤ 1 - 2 * c₂ * |t| := by
            have := le_max_right c₁ c₂; nlinarith [abs_nonneg t]
          have e2 : 2 * (v₁ + v₂) * t ^ 2 / (2 * (1 - 2 * max c₁ c₂ * |t|))
              = v₁ * t ^ 2 / (1 - 2 * max c₁ c₂ * |t|) + v₂ * t ^ 2 / (1 - 2 * max c₁ c₂ * |t|) := by
            field_simp
          rw [e2]
          have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
          exact add_le_add (div_le_div_of_nonneg_left (mul_nonneg hv₁ ht2) hd hd₁)
            (div_le_div_of_nonneg_left (mul_nonneg hv₂ ht2) hd hd₂)
