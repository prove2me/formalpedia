-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.eq_C_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:13:27.744329+00:00
-- url     : https://prove2.me/submissions/f762e09b-2aaf-4be5-ad32-0698638ea92f

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2


open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace BIn
open SmoothAmbEq.Gaussian

theorem betain (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) (ω : Ω) :
    betaZ M W z t β s ω ^ 2 ≤ 3 * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2
      + (M.σ ^ 2)⁻¹ * (W s.toNNReal ω - W t.toNNReal ω) ^ 2) := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hs : 0 ≤ s := ht.trans hts
  have hζ0 : 0 ≤ M.ζ s := by unfold Model.ζ; positivity
  have hζle : M.ζ s ≤ M.σ₀ ^ 2 := by
    unfold Model.ζ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs (pow_nonneg (sq_nonneg M.σ₀) 2), sq_nonneg M.σ₀]
  have hζ2 : M.ζ s ^ 2 ≤ M.σ₀ ^ 4 := by
    have := pow_le_pow_left₀ hζ0 hζle 2
    calc M.ζ s ^ 2 ≤ (M.σ₀ ^ 2) ^ 2 := this
      _ = M.σ₀ ^ 4 := by ring
  set a := β / M.ζ t
  set b := z * (s - t) / M.σ ^ 2
  set c := (W s.toNNReal ω - W t.toNNReal ω) / M.σ
  have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have hsum : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have e : a ^ 2 + b ^ 2 + c ^ 2 = (M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2
      + (M.σ ^ 2)⁻¹ * (W s.toNNReal ω - W t.toNNReal ω) ^ 2 := by
    simp only [a, b, c]; field_simp
  have hb : betaZ M W z t β s ω = M.ζ s * (a + b + c) := rfl
  rw [hb, mul_pow, ← e]
  calc M.ζ s ^ 2 * (a + b + c) ^ 2 ≤ M.σ₀ ^ 4 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
        mul_le_mul hζ2 h3 (sq_nonneg _) (by positivity)
    _ = 3 * M.σ₀ ^ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring

end BIn



open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace CBeta
open SmoothAmbEq.Gaussian

theorem cbeta (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z β C : ℝ) (hC : 0 ≤ C) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) (hsmall : 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t) < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (3 * C * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2
          + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2))
        * (1 / Real.sqrt (1 - 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t)))) := by
  set A := 3 * C * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2) with hA
  set κ := 3 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ with hκ
  set D : Ω → ℝ := fun ω => W s.toNNReal ω - W t.toNNReal ω with hD
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ≤
      ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp (κ * D ω ^ 2 + 0 * D ω)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    have h := BIn.betain M W z β ht hts ω
    have := mul_le_mul_of_nonneg_left h hC
    simp only [hA, hκ, hD]
    nlinarith [this]
  have hlaw : HasLaw D (gaussianReal 0 (s - t).toNNReal) P := by
    have := hW.toIsPreBrownianReal.hasLaw_sub s.toNNReal t.toNNReal
    have e : nndist ((s.toNNReal : ℝ≥0) : ℝ) ((t.toNNReal : ℝ≥0) : ℝ) = (s - t).toNNReal := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (ht.trans hts), Real.coe_toNNReal _ ht,
        Real.coe_toNNReal _ (sub_nonneg.2 hts), abs_of_nonneg (sub_nonneg.2 hts)]
    convert this using 2 <;> first | rfl | exact e.symm
  have hv : (((s - t).toNNReal : ℝ≥0) : ℝ) = s - t := Real.coe_toNNReal _ (sub_nonneg.2 hts)
  have hlt : 2 * κ * (((s - t).toNNReal : ℝ≥0) : ℝ) < 1 := by
    rw [hv, hκ]; linarith
  have hC2 := (SmoothAmbEq.Gaussian.lemma_C_2 0 κ 0 (s - t).toNNReal).1 hlt
  have hlc := hlaw.lintegral_comp (f := fun x => ENNReal.ofReal (Real.exp (κ * x ^ 2 + 0 * x)))
    (by fun_prop)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp A) * ENNReal.ofReal (Real.exp (κ * D ω ^ 2 + 0 * D ω)) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp A) * ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * D ω ^ 2 + 0 * D ω)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp A) * ENNReal.ofReal
          (1 / Real.sqrt (1 - 2 * κ * (((s - t).toNNReal : ℝ≥0) : ℝ)) *
            Real.exp ((2 * κ * 0 ^ 2 + 2 * 0 * 0 + 0 ^ 2 * (((s - t).toNNReal : ℝ≥0) : ℝ)) /
              (2 * (1 - 2 * κ * (((s - t).toNNReal : ℝ≥0) : ℝ))))) := by
        rw [hlc, hC2.1]
    _ = ENNReal.ofReal (Real.exp A * (1 / Real.sqrt (1 - 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hv]
        congr 1
        simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_div, Real.exp_zero, mul_one, hκ]
        congr 3; ring
    _ ≤ _ := le_refl _

end CBeta


open SmoothAmbEq.Gaussian in
theorem solution (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z β C : ℝ)
    (hC : 0 ≤ C) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hsmall : 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t) < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (C * betaZ M W z t β s ω ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (3 * C * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2
          + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2))
        * (1 / Real.sqrt (1 - 6 * C * M.σ₀ ^ 4 * (M.σ ^ 2)⁻¹ * (s - t)))) :=
  CBeta.cbeta M P W hW z β C hC ht hts hsmall

