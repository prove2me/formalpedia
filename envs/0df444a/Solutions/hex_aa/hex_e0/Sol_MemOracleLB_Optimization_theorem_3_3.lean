-- Prove2me | solution 1 for MemOracleLB.Optimization.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:11.451052+00:00
-- url     : https://prove2.me/submissions/49fcf635-f9cf-4b8a-8532-7ec0aa5a59ed

import Mathlib
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_72.hex_15.Thm_MemOracleLB_Optimization_lemma_3_4
import Theorems.hex_65.hex_3e.Thm_MemOracleLB_Optimization_lemma_3_5
import Theorems.hex_a4.hex_ba.Thm_MemOracleLB_Optimization_T33_pinsker_base
import Theorems.hex_99.hex_7d.Thm_MemOracleLB_Optimization_T33_exposed_entropy_le
import Theorems.hex_c4.hex_42.Thm_MemOracleLB_Optimization_T33_second_moment_le
import Theorems.hex_1b.hex_df.Thm_MemOracleLB_Optimization_T33_random_projection_entropy

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33Main
open MemOracleLB.Optimization

lemma hasDensity_of_entropy {d : ℕ} (μ : Measure (E d)) (h : gaussianEntropy μ ≠ ⊤) :
    HasDensity μ := by
  have h1 : μ ≪ stdGaussian (E d) := (klDiv_ne_top_iff.1 h).1
  refine h1.trans ?_
  rw [SubdetDiameter.Gauss.stdGaussian_density d]
  exact withDensity_absolutelyContinuous _ _

noncomputable def Kt {d : ℕ} (μ : Fin d → Measure (E d)) : ℝ :=
  ∑ i, (gaussianEntropy (μ i)).toReal

noncomputable def psi (d₀ : ℕ) {d : ℕ} (μ : Fin d → Measure (E d)) : ℝ :=
  2 * averageFlip μ + 4 * d₀ * Kt μ / (d : ℝ) ^ 2

noncomputable def Pp (d₀ d : ℕ) : ℝ := 1 - 20 / (d₀ : ℝ) * ∑ l ∈ Finset.Ioc d₀ d, ((l : ℝ))⁻¹

def Good {d : ℕ} (μ : Fin d → Measure (E d)) : Prop :=
  (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, gaussianEntropy (μ i) ≠ ⊤)

lemma Kt_nonneg {d : ℕ} (μ : Fin d → Measure (E d)) : 0 ≤ Kt μ :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

lemma flip_nonneg {d : ℕ} (μ : Fin d → Measure (E d)) (i : Fin d) : 0 ≤ flip μ i :=
  measureReal_nonneg

lemma averageFlip_nonneg {d : ℕ} (μ : Fin d → Measure (E d)) : 0 ≤ averageFlip μ :=
  div_nonneg (Finset.sum_nonneg fun i _ => flip_nonneg μ i) (Nat.cast_nonneg _)

lemma Pp_le_one (d₀ d : ℕ) : Pp d₀ d ≤ 1 := by
  unfold Pp
  have : 0 ≤ 20 / (d₀ : ℝ) * ∑ l ∈ Finset.Ioc d₀ d, ((l : ℝ))⁻¹ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

lemma Pp_self (d₀ : ℕ) : Pp d₀ d₀ = 1 := by simp [Pp]

lemma Pp_succ (d₀ m : ℕ) (h : d₀ ≤ m) :
    Pp d₀ (m + 1) = Pp d₀ m - 20 / ((d₀ : ℝ) * (m + 1)) := by
  unfold Pp
  rw [Finset.sum_Ioc_succ_top (by omega)]
  push_cast
  rw [mul_add]
  have : 20 / (d₀ : ℝ) * ((m : ℝ) + 1)⁻¹ = 20 / ((d₀ : ℝ) * (m + 1)) := by
    field_simp
  rw [this]; ring

/-- Quadratic form of the Bochner integral of an operator-valued function. -/
lemma inner_integral_apply {d : ℕ} (μ : Measure (E d)) (F : E d → (E d →L[ℝ] E d))
    (hF : Integrable F μ) (x : E d) :
    ⟪x, (∫ y, F y ∂μ) x⟫ = ∫ y, ⟪x, F y x⟫ ∂μ := by
  rw [ContinuousLinearMap.integral_apply hF x]
  exact (integral_inner (hF.apply_continuousLinearMap x) x).symm

lemma momentOperator_quad {d : ℕ} (μ : Measure (E d)) (h2 : SecondMomentFinite μ) (x : E d) :
    ⟪x, momentOperator μ x⟫ = ∫ y, ⟪y, x⟫ ^ 2 ∂μ := by
  unfold momentOperator
  have hF : Integrable (fun y : E d => (InnerProductSpace.toDual ℝ (E d) y).smulRight y) μ := by
    refine Integrable.mono' h2 (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    calc ‖(InnerProductSpace.toDual ℝ (E d) y).smulRight y‖
        ≤ ‖InnerProductSpace.toDual ℝ (E d) y‖ * ‖y‖ := ContinuousLinearMap.norm_smulRight_apply _ _ |>.le
      _ = ‖y‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]; ring
  rw [inner_integral_apply μ _ hF x]
  congr 1; funext y
  simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, inner_smul_right,
    real_inner_comm]
  ring

lemma angularMomentOperator_quad {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ] (x : E d) :
    ⟪x, angularMomentOperator μ x⟫ = ∫ y, ⟪unit y, x⟫ ^ 2 ∂μ := by
  unfold angularMomentOperator
  have hmeas : Measurable (fun y : E d =>
      (‖y‖ ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ (E d) y).smulRight y) := by
    have h1 : Continuous (fun y : E d => (InnerProductSpace.toDual ℝ (E d) y).smulRight y) := by
      fun_prop
    exact (measurable_norm.pow_const 2).inv.smul h1.measurable
  have hF : Integrable (fun y : E d =>
      (‖y‖ ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ (E d) y).smulRight y) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul]
    calc ‖(‖y‖ ^ 2)⁻¹‖ * ‖(InnerProductSpace.toDual ℝ (E d) y).smulRight y‖
        ≤ ‖(‖y‖ ^ 2)⁻¹‖ * (‖InnerProductSpace.toDual ℝ (E d) y‖ * ‖y‖) := by
          gcongr; exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
      _ ≤ 1 := by
          rw [LinearIsometryEquiv.norm_map]
          rcases eq_or_ne ‖y‖ 0 with h | h
          · simp [h]
          · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            rw [show ‖y‖ * ‖y‖ = ‖y‖ ^ 2 by ring, inv_mul_cancel₀ (by positivity)]
  rw [inner_integral_apply μ _ hF x]
  congr 1; funext y
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, unit, inner_smul_right, inner_smul_left, real_inner_comm,
    RCLike.conj_to_real]
  rw [← inv_pow]; ring


lemma good_exposed {m : ℕ} (μ : Fin (m + 1) → Measure (E (m + 1))) (hG : Good μ)
    (r : Fin (m + 1)) (x : E (m + 1)) :
    Good (exposedLaws μ r x) ∧
      Kt (exposedLaws μ r x) ≤ Kt μ - (gaussianEntropy (μ r)).toReal := by
  obtain ⟨hμ, hK⟩ := hG
  have hmeas := fun j => (@MemOracleLB.Optimization.T33.exposed_entropy_le m (μ (r.succAbove j))
    (hμ _) x)
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · haveI := hμ (r.succAbove j)
    exact Measure.isProbabilityMeasure_map (hmeas j).1.aemeasurable
  · exact ne_top_of_le_ne_top (hK _) (hmeas j).2
  · unfold Kt
    rw [Fin.sum_univ_succAbove _ r, add_sub_cancel_left]
    refine Finset.sum_le_sum fun j _ => ?_
    exact ENNReal.toReal_mono (hK _) (hmeas j).2

lemma case1_lambda (d₀ m : ℕ) (hd₀ : 2 ≤ d₀) (hm : d₀ ≤ m)
    (μ : Fin (m + 1) → Measure (E (m + 1))) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤)
    (h2 : ∀ i, SecondMomentFinite (μ i))
    (hM : ∀ i, momentOperator (μ i) = ((m + 1 : ℕ) : ℝ) • angularMomentOperator (μ i))
    (hnorm : ‖(((m + 1 : ℕ) : ℝ))⁻¹ • (∑ i, momentOperator (μ i)) -
        ContinuousLinearMap.id ℝ (E (m + 1))‖ ≤ 1 / d₀)
    (hc : ∀ i, (gaussianEntropy (μ i)).toReal ≤ ((m : ℝ) + 1) / d₀) :
    ∀ (i : Fin (m + 1)) (x : E (m + 1)),
        (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
          (fun _ => ((m : ℝ) - 1 + 7 / d₀) / ((m : ℝ) + 1)) i * ‖x‖ ^ 2 := by
  have hd₀pos : (0 : ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
  have hmR : (d₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (2 : ℝ) ≤ m := by
    have : (2:ℝ) ≤ d₀ := by exact_mod_cast hd₀
    linarith
  haveI := hμ
  have hmpos : (0 : ℝ) < m := by linarith
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  -- quadratic forms of the second-moment operators
  have hang : ∀ r x, ∫ y, ⟪unit y, x⟫ ^ 2 ∂(μ r) = ⟪x, momentOperator (μ r) x⟫ / ((m : ℝ) + 1) := by
    intro r x
    rw [hM r, ContinuousLinearMap.smul_apply, inner_smul_right, angularMomentOperator_quad, hcast]
    field_simp
  have hsum : ∀ x : E (m + 1), ((m : ℝ) + 1) * (1 - 1 / d₀) * ‖x‖ ^ 2 ≤
      ∑ r, ⟪x, momentOperator (μ r) x⟫ := by
    intro x
    set T := (((m + 1 : ℕ) : ℝ))⁻¹ • (∑ i, momentOperator (μ i)) - ContinuousLinearMap.id ℝ (E (m + 1))
    have h1 : |⟪x, T x⟫| ≤ 1 / d₀ * ‖x‖ ^ 2 := by
      calc |⟪x, T x⟫| ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
        _ ≤ ‖x‖ * (1 / d₀ * ‖x‖) := by gcongr
        _ = 1 / d₀ * ‖x‖ ^ 2 := by ring
    have h2 : ⟪x, T x⟫ = ((m : ℝ) + 1)⁻¹ * ∑ r, ⟪x, momentOperator (μ r) x⟫ - ‖x‖ ^ 2 := by
      simp only [T, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply, inner_sub_right,
        inner_smul_right, inner_sum, real_inner_self_eq_norm_sq, hcast]
    rw [h2] at h1
    have h3 := neg_abs_le (((m : ℝ) + 1)⁻¹ * ∑ r, ⟪x, momentOperator (μ r) x⟫ - ‖x‖ ^ 2)
    have h4 : ((m : ℝ) + 1)⁻¹ * ∑ r, ⟪x, momentOperator (μ r) x⟫ ≥ (1 - 1 / d₀) * ‖x‖ ^ 2 := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)
    rw [mul_inv_cancel_left₀ (by positivity : (m:ℝ) + 1 ≠ 0)] at h5
    linarith
  have hMi : ∀ i (x : E (m + 1)), ⟪x, momentOperator (μ i) x⟫ ≤
      (4 * (gaussianEntropy (μ i)).toReal + 2 * Real.log 2) * ‖x‖ ^ 2 := by
    intro i x
    rw [momentOperator_quad _ (h2 i)]
    rcases eq_or_ne x 0 with hx | hx
    · subst hx; simp
    have hu : ‖unit x‖ = 1 := by
      simp [unit, norm_smul, hx]
    have hC3 := MemOracleLB.Optimization.T33.second_moment_le (μ i) (hK i) (h2 i) (unit x) hu
    have heq : (fun y => ⟪y, x⟫ ^ 2) = fun y => ‖x‖ ^ 2 * ⟪unit x, y⟫ ^ 2 := by
      funext y
      simp only [unit, inner_smul_left, RCLike.conj_to_real, real_inner_comm x y]
      have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp
    rw [heq, integral_const_mul]
    nlinarith [sq_nonneg ‖x‖]
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hratio : (1 : ℝ) ≤ ((m : ℝ) + 1) / d₀ := by
    rw [le_div_iff₀ hd₀pos]; linarith
  set Λ : ℝ := ((m : ℝ) - 1 + 7 / d₀) / ((m : ℝ) + 1) with hΛdef
  have hΛ : ∀ (i : Fin (m + 1)) (x : E (m + 1)),
      (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
        (fun _ => Λ) i * ‖x‖ ^ 2 := by
    intro i x
    have hint : ∀ r, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r) =
        ‖x‖ ^ 2 - ⟪x, momentOperator (μ r) x⟫ / ((m : ℝ) + 1) := by
      intro r
      have hmeasu : Measurable (fun y : E (m + 1) => ⟪unit y, x⟫ ^ 2) := by
        unfold unit; fun_prop
      have hi : Integrable (fun y : E (m + 1) => ⟪unit y, x⟫ ^ 2) (μ r) := by
        refine Integrable.mono' (integrable_const (‖x‖ ^ 2)) hmeasu.aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hu1 : ‖unit y‖ ≤ 1 := by
          rcases eq_or_ne y 0 with hy | hy
          · simp [unit, hy]
          · simp [unit, norm_smul, hy]
        have := abs_real_inner_le_norm (unit y) x
        have h0 : |⟪unit y, x⟫| ≤ ‖x‖ := this.trans (by nlinarith [norm_nonneg x])
        nlinarith [abs_nonneg ⟪unit y, x⟫, sq_abs ⟪unit y, x⟫]
      rw [integral_sub (integrable_const _) hi, integral_const, hang r x]
      simp
    simp only [hint]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, ← Finset.sum_div,
      Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have hs := hsum x
    have hmi := hMi i x
    have hki := hc i
    have hx2 := sq_nonneg ‖x‖
    have e1 : (4 * (gaussianEntropy (μ i)).toReal + 2 * Real.log 2) * ‖x‖ ^ 2 ≤
        6 * (((m : ℝ) + 1) / d₀) * ‖x‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hx2; linarith
    have hsub : ((m : ℝ) + 1) * (1 - 7 / d₀) * ‖x‖ ^ 2 ≤
        (∑ r, ⟪x, momentOperator (μ r) x⟫) - ⟪x, momentOperator (μ i) x⟫ := by
      have : ((m : ℝ) + 1) * (1 - 7 / d₀) * ‖x‖ ^ 2 =
          ((m : ℝ) + 1) * (1 - 1 / d₀) * ‖x‖ ^ 2 - 6 * (((m : ℝ) + 1) / d₀) * ‖x‖ ^ 2 := by ring
      linarith
    simp only [hΛdef]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ) + 1)]
    push_cast
    have : ((m : ℝ) - 1 + 7 / d₀) / ((m : ℝ) + 1) * ‖x‖ ^ 2 * ((m : ℝ) + 1) =
        ((m : ℝ) - 1 + 7 / d₀) * ‖x‖ ^ 2 := by field_simp
    rw [this]
    have h7 : ((∑ r, ⟪x, momentOperator (μ r) x⟫) - ⟪x, momentOperator (μ i) x⟫) / ((m:ℝ) + 1) ≥
        (1 - 7 / d₀) * ‖x‖ ^ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
    have e : ((m : ℝ) - 1 + 7 / d₀) * ‖x‖ ^ 2 = m * ‖x‖ ^ 2 - (1 - 7 / d₀) * ‖x‖ ^ 2 := by ring
    rw [e, nsmul_eq_mul]
    linarith
  exact hΛ

/-- The core inductive step, for normalized rows. -/
lemma core_step (d₀ m : ℕ) (hd₀ : 2 ≤ d₀) (hm : d₀ ≤ m)
    (IH : ∀ μ' : Fin m → Measure (E m), Good μ' → Pp d₀ m ≤ psi d₀ μ')
    (μ : Fin (m + 1) → Measure (E (m + 1))) (hG : Good μ)
    (hν : averageFlip μ < 1 / 2) (hKs : Kt μ < ((m : ℝ) + 1) ^ 2 / (4 * d₀))
    (h2 : ∀ i, SecondMomentFinite (μ i))
    (hM : ∀ i, momentOperator (μ i) = ((m + 1 : ℕ) : ℝ) • angularMomentOperator (μ i))
    (hnorm : ‖(((m + 1 : ℕ) : ℝ))⁻¹ • (∑ i, momentOperator (μ i)) -
        ContinuousLinearMap.id ℝ (E (m + 1))‖ ≤ 1 / d₀) :
    Pp d₀ (m + 1) ≤ psi d₀ μ := by
  have hm1 : 1 ≤ m := by omega
  have hd₀pos : (0 : ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
  have hmR : (d₀ : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (2 : ℝ) ≤ m := by have : (2:ℝ) ≤ d₀ := by exact_mod_cast hd₀
                               linarith
  obtain ⟨hμ, hK⟩ := hG
  haveI := hμ
  have hdens : ∀ i, HasDensity (μ i) := fun i => hasDensity_of_entropy _ (hK i)
  obtain ⟨h34r, h34⟩ := lemma_3_4 hm1 μ hdens
  have hPp := Pp_succ d₀ m hm
  have hKnn := Kt_nonneg μ
  have hνnn := averageFlip_nonneg μ
  set ν := averageFlip μ with hνdef
  set K := Kt μ with hKdef
  unfold psi
  push_cast
  by_cases hc : ∀ i, (gaussianEntropy (μ i)).toReal ≤ ((m : ℝ) + 1) / d₀
  · -- Case 1: all row entropies are small
    have hmpos : (0 : ℝ) < m := by linarith
    set Λ : ℝ := ((m : ℝ) - 1 + 7 / d₀) / ((m : ℝ) + 1) with hΛdef
    have hΛ := case1_lambda d₀ m hd₀ hm μ hμ hK h2 hM hnorm hc
    -- apply the sampled entropy-reduction lemma
    have hfinal : ∀ η > 0, Pp d₀ (m + 1) ≤ 2 * ν + 4 * d₀ * K / ((m : ℝ) + 1) ^ 2 + η := by
      intro η hη
      set a : ℝ := 4 * d₀ / (m : ℝ) ^ 2 with ha
      have ha0 : 0 ≤ a := by positivity
      obtain ⟨r, x, -, hx⟩ := MemOracleLB.Optimization.T33.random_projection_entropy hm1 μ hμ hK
        (fun _ => Λ) hΛ (fun r x => 2 * averageFlip (exposedLaws μ r x))
        (fun r => (h34r r).1.const_mul 2) a ha0 η hη
      obtain ⟨hGx, -⟩ := good_exposed μ ⟨hμ, hK⟩ r x
      have hIH := IH _ hGx
      unfold psi at hIH
      have hg : (∑ r, ∫ y, 2 * averageFlip (exposedLaws μ r y) ∂(μ r)) / ((m : ℝ) + 1) = 2 * ν := by
        simp only [integral_const_mul, ← Finset.mul_sum]
        rw [mul_div_assoc, h34]
      have hsK : ∑ i, Λ * (gaussianEntropy (μ i)).toReal = Λ * K := by
        rw [← Finset.mul_sum]; rfl
      have hK'def : ∑ j, (gaussianEntropy (exposedLaws μ r x j)).toReal = Kt (exposedLaws μ r x) := rfl
      simp only [hK'def] at hx
      push_cast at hx
      rw [hg, hsK] at hx
      have hstep : Pp d₀ m ≤ 2 * ν + a * (Λ * K) + η := by
        refine hIH.trans (le_of_eq_of_le ?_ hx)
        rw [ha]; ring
      have hcoef : a * Λ ≤ (1 + 20 / ((d₀ : ℝ) * (m + 1))) * (4 * d₀ / ((m : ℝ) + 1) ^ 2) := by
        have hD : (1 + 20 / ((d₀ : ℝ) * (m + 1))) * (4 * d₀ / ((m : ℝ) + 1) ^ 2) - a * Λ =
            4 * ((d₀ : ℝ) * (m + 1) + 13 * (m : ℝ) ^ 2 - 14 * m - 7) /
              ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3) := by
          rw [ha, hΛdef]; field_simp; ring
        have hnum : 0 ≤ 4 * ((d₀ : ℝ) * (m + 1) + 13 * (m : ℝ) ^ 2 - 14 * m - 7) := by
          nlinarith
        have := div_nonneg hnum (by positivity : (0:ℝ) ≤ (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 3)
        linarith
      have hX : 4 * d₀ * K / ((m : ℝ) + 1) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        rw [lt_div_iff₀ (by positivity)] at hKs; linarith
      have hX0 : 0 ≤ 4 * d₀ * K / ((m : ℝ) + 1) ^ 2 := by positivity
      have hlin : a * (Λ * K) ≤ (1 + 20 / ((d₀ : ℝ) * (m + 1))) * (4 * d₀ * K / ((m : ℝ) + 1) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hcoef hKnn
        calc a * (Λ * K) = a * Λ * K := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have ht : 0 ≤ 20 / ((d₀ : ℝ) * (m + 1)) := by positivity
      rw [hPp]
      set X := 4 * d₀ * K / ((m : ℝ) + 1) ^ 2
      set t := 20 / ((d₀ : ℝ) * (m + 1))
      have e1 : (1 + t) * X = X + t * X := by ring
      have e2 := mul_le_mul_of_nonneg_left hX.le ht
      linarith
    exact le_of_forall_pos_le_add hfinal
  · -- Case 2: one row carries large entropy
    push_neg at hc
    obtain ⟨r, hr⟩ := hc
    obtain ⟨hint, hint1, hint2⟩ := h34r r
    obtain ⟨x, hx⟩ := exists_le_integral hint
    obtain ⟨hGx, hKx⟩ := good_exposed μ ⟨hμ, hK⟩ r x
    have hIH := IH _ hGx
    unfold psi at hIH
    have hflr := flip_nonneg μ r
    have hkr_le : (gaussianEntropy (μ r)).toReal ≤ K := by
      rw [hKdef, Kt]
      exact Finset.single_le_sum (f := fun i => (gaussianEntropy (μ i)).toReal)
        (fun i _ => ENNReal.toReal_nonneg) (Finset.mem_univ r)
    have hνx : averageFlip (exposedLaws μ r x) ≤ ((m + 1 : ℝ) * ν) / m := by
      rw [hint1, hint2] at hx
      calc _ ≤ _ := hx
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          push_cast; linarith
    set kr := (gaussianEntropy (μ r)).toReal
    set K' := Kt (exposedLaws μ r x)
    have hK'nn : 0 ≤ K' := Kt_nonneg _
    have hmpos : (0 : ℝ) < m := by linarith
    -- key inequality
    have key : 2 * ((m + 1 : ℝ) * ν / m) + 4 * d₀ * (K - kr) / (m : ℝ) ^ 2 ≤
        2 * ν + 4 * d₀ * K / ((m : ℝ) + 1) ^ 2 := by
      have hA : 4 * d₀ * K < ((m : ℝ) + 1) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)] at hKs; linarith
      have hB : 4 * ((m : ℝ) + 1) < 4 * d₀ * kr := by
        rw [div_lt_iff₀ hd₀pos] at hr; linarith
      have hmp : (0:ℝ) < (m:ℝ)^2 * ((m:ℝ)+1)^2 := by positivity
      have hD : 2 * ((m + 1 : ℝ) * ν / m) + 4 * d₀ * (K - kr) / (m : ℝ) ^ 2 -
          (2 * ν + 4 * d₀ * K / ((m : ℝ) + 1) ^ 2) =
          (2 * ν * m * ((m:ℝ) + 1) ^ 2 + (4 * d₀ * K) * (2 * m + 1) - (4 * d₀ * kr) * ((m:ℝ) + 1) ^ 2)
            / ((m:ℝ)^2 * ((m:ℝ)+1)^2) := by
        field_simp; ring
      have hnum : 2 * ν * m * ((m:ℝ) + 1) ^ 2 + (4 * d₀ * K) * (2 * m + 1) -
          (4 * d₀ * kr) * ((m:ℝ) + 1) ^ 2 ≤ 0 := by
        have e1 : 2 * ν * m * ((m:ℝ) + 1) ^ 2 ≤ m * ((m:ℝ) + 1) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hν.le (by positivity : (0:ℝ) ≤ 2 * m * ((m:ℝ)+1)^2)
          nlinarith
        have e2 : (4 * d₀ * K) * (2 * m + 1) ≤ ((m:ℝ) + 1) ^ 2 * (2 * m + 1) :=
          mul_le_mul_of_nonneg_right hA.le (by positivity)
        have e3 : 4 * ((m:ℝ) + 1) * ((m:ℝ) + 1) ^ 2 ≤ (4 * d₀ * kr) * ((m:ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hB.le (by positivity)
        nlinarith
      have : 2 * ((m + 1 : ℝ) * ν / m) + 4 * d₀ * (K - kr) / (m : ℝ) ^ 2 -
          (2 * ν + 4 * d₀ * K / ((m : ℝ) + 1) ^ 2) ≤ 0 := by
        rw [hD]; exact div_nonpos_of_nonpos_of_nonneg hnum hmp.le
      linarith
    have h1 : Pp d₀ m ≤ 2 * ((m + 1 : ℝ) * ν / m) + 4 * d₀ * (K - kr) / (m : ℝ) ^ 2 := by
      refine hIH.trans ?_
      gcongr
    have : 0 ≤ 20 / ((d₀ : ℝ) * (m + 1)) := by positivity
    linarith

lemma claim (d₀ : ℕ) (hd₀ : 2 ≤ d₀) : ∀ d, d₀ ≤ d →
    ∀ μ : Fin d → Measure (E d), Good μ → Pp d₀ d ≤ psi d₀ μ := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro μ hG
    obtain ⟨hμ, hK⟩ := hG
    have h := MemOracleLB.Optimization.T33.pinsker_base (by omega) μ hμ hK
    rw [Pp_self]; unfold psi
    have hK0 := Kt_nonneg μ
    have hd₀pos : (0 : ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
    have e : 4 * (d₀ : ℝ) * Kt μ / (d₀ : ℝ) ^ 2 = 2 * Kt μ / d₀ + 2 * Kt μ / d₀ := by
      field_simp; ring
    have : 0 ≤ 2 * Kt μ / d₀ := by positivity
    have h' : 1 ≤ 2 * averageFlip μ + 2 * Kt μ / d₀ := h
    rw [e]; linarith
  | succ m hm IH =>
    intro μ hG
    obtain ⟨hμ, hK⟩ := hG
    have hd₀pos : (0 : ℝ) < d₀ := by exact_mod_cast (show 0 < d₀ by omega)
    have hPp1 := Pp_le_one d₀ (m + 1)
    have hνnn := averageFlip_nonneg μ
    have hK0 := Kt_nonneg μ
    by_cases hν : 1 / 2 ≤ averageFlip μ
    · unfold psi
      have : 0 ≤ 4 * (d₀ : ℝ) * Kt μ / (((m + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      linarith
    by_cases hKs : (((m : ℝ) + 1) ^ 2 / (4 * d₀)) ≤ Kt μ
    · unfold psi
      have : 1 ≤ 4 * (d₀ : ℝ) * Kt μ / (((m + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hKs
        push_cast; linarith
      linarith
    push_neg at hν hKs
    haveI := hμ
    obtain ⟨μ', hμ', hflip, hsumK, h2, hM, hnorm⟩ :=
      lemma_3_5 (d := m + 1) (by omega) (1 / (d₀ : ℝ)) (by positivity)
        (by
          have : (2:ℝ) ≤ d₀ := by exact_mod_cast (show 2 ≤ d₀ by omega)
          exact one_div_le_one_div_of_le (by norm_num) this)
        μ hK
    have hsumfin : (∑ i, gaussianEntropy (μ i)) ≠ ⊤ := by
      rw [ne_eq, ENNReal.sum_eq_top]; push_neg; exact fun i _ => hK i
    have hK' : ∀ i, gaussianEntropy (μ' i) ≠ ⊤ := by
      intro i
      have h1 : gaussianEntropy (μ' i) ≤ ∑ j, gaussianEntropy (μ' j) :=
        Finset.single_le_sum (f := fun j => gaussianEntropy (μ' j)) (fun _ _ => by positivity)
          (Finset.mem_univ i)
      exact ne_top_of_le_ne_top hsumfin (h1.trans hsumK)
    have hKt' : Kt μ' ≤ Kt μ := by
      unfold Kt
      rw [← ENNReal.toReal_sum (fun i _ => hK' i), ← ENNReal.toReal_sum (fun i _ => hK i)]
      exact ENNReal.toReal_mono hsumfin hsumK
    have hav : averageFlip μ' = averageFlip μ := by simp [averageFlip, hflip]
    have hstep := core_step d₀ m hd₀ hm IH μ' ⟨hμ', hK'⟩ (hav ▸ hν) (lt_of_le_of_lt hKt' hKs)
      h2 hM hnorm
    refine hstep.trans ?_
    unfold psi
    rw [hav]
    gcongr

end MemOracleLB.Optimization.T33Main

open MemOracleLB.Optimization MemOracleLB.Optimization.T33Main in
theorem solution : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ m : ℕ, N ≤ m → ∀ μ : Fin m → Measure (E m),
      (∀ i, IsProbabilityMeasure (μ i)) → (∀ i, gaussianEntropy (μ i) ≠ ⊤) →
      (∑ i, gaussianEntropy (μ i)) ≤ ENNReal.ofReal (c * (m : ℝ) ^ 2 / Real.log m) →
      1 / 8 ≤ averageFlip μ := by
  refine ⟨1 / 1616, by norm_num, 1000, by norm_num, ?_⟩
  intro m hm μ hμ hK hsum
  have hmR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hlog : 2 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hmpos]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hlog1000 : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (1000 : ℝ) < 2.7182818283 ^ 7 := by norm_num
      _ ≤ Real.exp 1 ^ 7 := by gcongr
  have hlogup : Real.log m ≤ m / 1000 + 6 := by
    have h1 : Real.log m = Real.log 1000 + Real.log (m / 1000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < m / 1000 by positivity)
    linarith
  set L := Real.log m with hL
  set d₀ := ⌈100 * L⌉₊ with hd₀
  have hd₀1 : 100 * L ≤ d₀ := Nat.le_ceil _
  have hd₀2 : (d₀ : ℝ) < 100 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hd₀m : d₀ ≤ m := by
    have : (d₀ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hd₀two : 2 ≤ d₀ := by
    have : (2 : ℝ) ≤ d₀ := by linarith
    exact_mod_cast this
  have hd₀pos : (0 : ℝ) < d₀ := by linarith
  have hP := claim d₀ hd₀two m hd₀m μ ⟨hμ, hK⟩
  -- harmonic bound
  have hH : ∑ l ∈ Finset.Ioc d₀ m, ((l : ℝ))⁻¹ ≤ 1 + L := by
    have hsub : Finset.Ioc d₀ m ⊆ Finset.Icc 1 m := by
      intro l hl; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hl ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun l : ℕ => ((l : ℝ))⁻¹) (fun _ _ _ => by positivity)
    have h2 : (∑ l ∈ Finset.Icc 1 m, ((l : ℝ))⁻¹) = (harmonic m : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    have h3 := harmonic_le_one_add_log m
    linarith
  have hPp : 7 / 10 ≤ Pp d₀ m := by
    unfold Pp
    have hS0 : 0 ≤ ∑ l ∈ Finset.Ioc d₀ m, ((l : ℝ))⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    have : 20 / (d₀ : ℝ) * ∑ l ∈ Finset.Ioc d₀ m, ((l : ℝ))⁻¹ ≤ 3 / 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd₀pos]
      nlinarith
    linarith
  have hKt : Kt μ ≤ (1 / 1616) * (m : ℝ) ^ 2 / L := by
    unfold Kt
    rw [← ENNReal.toReal_sum (fun i _ => hK i)]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have hX : 4 * (d₀ : ℝ) * Kt μ / (m : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hK0 := Kt_nonneg μ
    have hLpos : 0 < L := by linarith
    rw [le_div_iff₀ hLpos] at hKt
    -- 16 d₀ K L ≤ 16 (100 L + 1) K L ≤ ... use d₀ ≤ 101 L
    have hd : (d₀ : ℝ) ≤ 101 * L := by linarith
    have h1 : 4 * (d₀ : ℝ) * Kt μ * L ≤ 4 * (101 * L) * Kt μ * L := by
      have := mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 4 * Kt μ * L)
      nlinarith
    have h2 : 4 * (101 * L) * Kt μ * L ≤ 1 / 4 * (m : ℝ) ^ 2 * L := by
      have := mul_le_mul_of_nonneg_left hKt (by positivity : (0:ℝ) ≤ 404 * L)
      nlinarith
    have h3 : 4 * (d₀ : ℝ) * Kt μ * L ≤ 1 / 4 * (m : ℝ) ^ 2 * L := h1.trans h2
    nlinarith
  unfold psi at hP
  linarith
