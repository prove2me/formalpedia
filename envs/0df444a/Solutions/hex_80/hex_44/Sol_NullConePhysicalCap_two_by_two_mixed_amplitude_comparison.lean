-- Prove2me | solution 1 for NullConePhysicalCap.two_by_two_mixed_amplitude_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:25:10.022814+00:00
-- url     : https://prove2.me/submissions/c9587a9b-2765-4d01-90a5-b26048f298d2

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory
open scoped ComplexConjugate

noncomputable section


private def amplitudeForm (u w : ℂ) (F : Fin 2 → Fin 2 → ℂ) : ℂ :=
  conj u * u * F 0 0 + conj u * w * F 0 1 +
    conj w * u * F 1 0 + conj w * w * F 1 1

private theorem amplitudeGram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) (u w : ℂ) :
    amplitudeForm u w (fun i j => inner ℂ (p i) (p j)) =
      ((‖u • p 0 + w • p 1‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = inner ℂ (u • p 0 + w • p 1) (u • p 0 + w • p 1) := by
      simp only [amplitudeForm, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right]
      ring
    _ = _ := by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

private theorem amplitudeKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (p : Fin 2 → E) (b : E) (u w : ℂ) :
    amplitudeForm u w (fun i j => inner ℂ (p i) b * inner ℂ b (p j)) =
      ((‖inner ℂ (u • p 0 + w • p 1) b‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = inner ℂ (u • p 0 + w • p 1) b * inner ℂ b (u • p 0 + w • p 1) := by
      simp only [amplitudeForm, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right]
      ring
    _ = _ := by rw [Complex.ofReal_pow, ← Complex.mul_conj', inner_conj_symm]

private theorem amplitudeIntegral
    {Y : Type*} [MeasurableSpace Y] (π : Measure Y)
    (f : Fin 2 → Fin 2 → Y → ℂ) (hf : ∀ i j, Integrable (f i j) π)
    (u w : ℂ) :
    (∫ y, amplitudeForm u w (fun i j => f i j y) ∂π) =
      amplitudeForm u w (fun i j => ∫ y, f i j y ∂π) := by
  have h (c : ℂ) (i j : Fin 2) : Integrable (fun y => c * f i j y) π :=
    (hf i j).const_mul c
  have h₀₀ := h (conj u * u) 0 0
  have h₀₁ := h (conj u * w) 0 1
  have h₁₀ := h (conj w * u) 1 0
  have h₁₁ := h (conj w * w) 1 1
  unfold amplitudeForm
  erw [integral_add ((h₀₀.add h₀₁).add h₁₀) h₁₁,
    integral_add (h₀₀.add h₀₁) h₁₀, integral_add h₀₀ h₀₁]
  simp only [integral_const_mul]

private theorem amplitudeScalarCriterion (d e : ℝ) (z : ℂ) :
    (∀ u w : ℂ,
      0 ≤ ‖u‖ ^ 2 * d + 2 * (conj u * w * z).re + ‖w‖ ^ 2 * e) ↔
      0 ≤ d ∧ 0 ≤ e ∧ ‖z‖ ^ 2 ≤ d * e := by
  constructor
  · intro h
    have hd : 0 ≤ d := by simpa using h 1 0
    have he : 0 ≤ e := by simpa using h 0 1
    refine ⟨hd, he, ?_⟩
    have test (s t : ℝ) :
        0 ≤ s ^ 2 * ‖z‖ ^ 2 * d - 2 * s * t * ‖z‖ ^ 2 + t ^ 2 * e := by
      convert h (-(s : ℂ) * z) (t : ℂ) using 1 <;>
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
    by_contra! hbad
    by_cases hd₀ : d = 0
    · have hp : 0 < ‖z‖ ^ 2 := by simpa [hd₀] using hbad
      have ht := test (e + 1) (‖z‖ ^ 2)
      rw [hd₀] at ht
      have hpos := mul_pos (show 0 < e + 2 by linarith) (mul_pos hp hp)
      nlinarith only [ht, hpos]
    · have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd₀)
      have hpos := mul_pos hdpos (sub_pos.mpr hbad)
      nlinarith only [test 1 d, hpos]
  · rintro ⟨hd, he, hz⟩ u w
    have hroot : ‖z‖ ≤ Real.sqrt d * Real.sqrt e := by
      apply (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      rwa [mul_pow, Real.sq_sqrt hd, Real.sq_sqrt he]
    have hprod := mul_le_mul_of_nonneg_left hroot (mul_nonneg (norm_nonneg u) (norm_nonneg w))
    have hre := (abs_le.mp (Complex.abs_re_le_norm (conj u * w * z))).1
    simp only [norm_mul, Complex.norm_conj] at hre
    have hs := sq_nonneg (‖u‖ * Real.sqrt d - ‖w‖ * Real.sqrt e)
    simp only [sub_sq, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt he] at hs
    nlinarith only [hre, hprod, hs]

private theorem amplitudeCriterion (F : Fin 2 → Fin 2 → ℂ)
    (hs : F 1 0 = conj (F 0 1)) :
    (∀ u w : ℂ, 0 ≤ (amplitudeForm u w F).re) ↔
      0 ≤ (F 0 0).re ∧ 0 ≤ (F 1 1).re ∧
        ‖F 0 1‖ ^ 2 ≤ (F 0 0).re * (F 1 1).re := by
  have expand (u w : ℂ) :
      (amplitudeForm u w F).re =
        ‖u‖ ^ 2 * (F 0 0).re + 2 * (conj u * w * F 0 1).re +
          ‖w‖ ^ 2 * (F 1 1).re := by
    simp only [amplitudeForm, hs, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [expand]
  exact amplitudeScalarCriterion _ _ _

theorem solution
    {H K Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [MeasurableSpace Y]
    (C : H →L[ℂ] K) (q : Fin 2 → H) (independent : LinearIndependent ℂ q)
    (π : Measure Y) [IsProbabilityMeasure π] (v : ℕ → Y → H)
    (unit : ∀ n, ∀ᵐ y ∂π, ‖v n y‖ ≤ 1)
    (intK : ∀ n i j, Integrable
      (fun y => inner ℂ (q i) (v n y) * inner ℂ (v n y) (q j)) π)
    (intQ : ∀ n x, Integrable (fun y => ‖inner ℂ x (v n y)‖ ^ 2) π)
    {B ε m : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hεm : ε < m) :
    let R := fun (n : ℕ) (i j : Fin 2) =>
      (B : ℂ) * (∫ y, inner ℂ (q i) (v n y) * inner ℂ (v n y) (q j) ∂π) +
        (ε : ℂ) * inner ℂ (q i) (q j) - inner ℂ (C (q i)) (C (q j))
    (∀ n (a : Fin 2 → ℂ),
      let x := ∑ i, a i • q i
      ‖C x‖ ^ 2 ≤ B * (∫ y, ‖inner ℂ x (v n y)‖ ^ 2 ∂π) + ε * ‖x‖ ^ 2) ↔
    (∀ n, 0 ≤ (R n 0 0).re ∧ 0 ≤ (R n 1 1).re ∧
      ‖R n 0 1‖ ^ 2 ≤ (R n 0 0).re * (R n 1 1).re) := by
  classical
  intro R
  let k (n : ℕ) (i j : Fin 2) (y : Y) :=
    inner ℂ (q i) (v n y) * inner ℂ (v n y) (q j)
  have herm (n : ℕ) : conj (R n 0 1) = R n 1 0 := by
    have hk : conj (∫ y, k n 0 1 y ∂π) = ∫ y, k n 1 0 y ∂π := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards with y
      simp only [k, map_mul, inner_conj_symm]
      exact mul_comm _ _
    dsimp only [k] at hk
    simp only [R, map_sub, map_add, map_mul, Complex.conj_ofReal, hk, inner_conj_symm]
  have value (n : ℕ) (u w : ℂ) :
      (amplitudeForm u w (R n)).re =
        B * (∫ y, ‖inner ℂ (u • q 0 + w • q 1) (v n y)‖ ^ 2 ∂π) +
          ε * ‖u • q 0 + w • q 1‖ ^ 2 - ‖C (u • q 0 + w • q 1)‖ ^ 2 := by
    let x := u • q 0 + w • q 1
    have hk : amplitudeForm u w (fun i j => ∫ y, k n i j y ∂π) =
        ((∫ y, ‖inner ℂ x (v n y)‖ ^ 2 ∂π : ℝ) : ℂ) := by
      rw [← amplitudeIntegral π (k n) (intK n) u w, ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with y
      exact amplitudeKernel q (v n y) u w
    have hC : amplitudeForm u w (fun i j => inner ℂ (C (q i)) (C (q j))) =
        ((‖C x‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [x, map_add, ContinuousLinearMap.map_smul] using
        amplitudeGram (fun i => C (q i)) u w
    have full : amplitudeForm u w (R n) =
        (B : ℂ) * ((∫ y, ‖inner ℂ x (v n y)‖ ^ 2 ∂π : ℝ) : ℂ) +
          (ε : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖C x‖ ^ 2 : ℝ) : ℂ) := by
      calc
        _ = (B : ℂ) * amplitudeForm u w (fun i j => ∫ y, k n i j y ∂π) +
              (ε : ℂ) * amplitudeForm u w (fun i j => inner ℂ (q i) (q j)) -
              amplitudeForm u w (fun i j => inner ℂ (C (q i)) (C (q j))) := by
                dsimp only [amplitudeForm, R, k]
                ring
        _ = _ := by rw [hk, hC, amplitudeGram]
    simpa only [x, Complex.sub_re, Complex.add_re, ← Complex.ofReal_mul,
      Complex.ofReal_re] using congrArg Complex.re full
  calc
    _ ↔ (∀ n (u w : ℂ), 0 ≤ (amplitudeForm u w (R n)).re) := by
      constructor
      · intro h n u w
        rw [value]
        apply sub_nonneg.mpr
        simpa [Fin.sum_univ_two] using h n ![u, w]
      · intro h n a
        have ha := h n (a 0) (a 1)
        rw [value] at ha
        simpa only [Fin.sum_univ_two] using (sub_nonneg.mp ha)
    _ ↔ _ := forall_congr' fun n => amplitudeCriterion (R n) (herm n).symm

end
#print axioms solution
