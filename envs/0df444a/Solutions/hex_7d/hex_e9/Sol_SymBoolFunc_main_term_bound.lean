-- Prove2me | solution 1 for SymBoolFunc.main_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:08.013039+00:00
-- url     : https://prove2.me/submissions/a1700180-cc09-4211-be9b-13e89e349061

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector

section

namespace SymBoolFunc

open Polynomial Finset

theorem coeffL1Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL1Norm P :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

/-- Exchange of summation in `eq:main-term`. -/
theorem sum_coeff_mul_eq (A T : ℂ[X]) (E : ℤ → ℂ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (A * T).coeff k * E k =
      ∑ l ∈ range (N + 1), T.coeff l * ∑ i ∈ range (N + 1 - l), A.coeff i * E (l + i) := by
  simp only [mul_sum]
  rw [← sum_range_diag_flip (N + 1) (fun l i ↦ T.coeff l * (A.coeff i * E (l + i)))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul, ← sum_range_reflect]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl' : l ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega]
  have : ((l : ℤ) + ((k - l : ℕ) : ℤ)) = k := by push_cast [Nat.cast_sub hl']; ring
  rw [this]; ring

theorem sum_range_coeff_eq_of_le (A : ℂ[X]) (F : ℕ → ℂ) {M : ℕ} (hM : A.natDegree + 1 ≤ M) :
    ∑ i ∈ range M, A.coeff i * F i = ∑ i ∈ range (A.natDegree + 1), A.coeff i * F i := by
  symm
  refine sum_subset (range_subset_range.mpr hM) fun i hi hni ↦ ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hni), zero_mul]

theorem sum_norm_coeff_le (A : ℂ[X]) (M : ℕ) :
    ∑ i ∈ range M, ‖A.coeff i‖ ≤ coeffL1Norm A := by
  classical
  calc ∑ i ∈ range M, ‖A.coeff i‖ = ∑ i ∈ range M ∩ A.support, ‖A.coeff i‖ := by
        refine (sum_subset inter_subset_left fun i hi hni ↦ ?_).symm
        have : i ∉ A.support := fun h ↦ hni (mem_inter.mpr ⟨hi, h⟩)
        rw [notMem_support_iff.mp this, norm_zero]
    _ ≤ ∑ i ∈ A.support, ‖A.coeff i‖ :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ norm_nonneg _
    _ = coeffL1Norm A := rfl

/-- Step 1 of Theorem `thm:endpoint-comparison`: the main term. -/
theorem main_term_bound__sol {n t N : ℕ} {A T : ℂ[X]} {E X v : ℤ → ℂ} {e ω : ℂ}
    {Xb δ B Tl Vh : ℝ} (htN : t + A.natDegree < N) (hNn : N ≤ n)
    (hE : ∀ k, E k = X k - v k)
    (hv : ∀ l : ℤ, ∑ i ∈ range (A.natDegree + 1), A.coeff i * v (l + i) = 0)
    (hX : ∀ k : ℕ, k ≤ n → ‖X k‖ ≤ Xb)
    (hEt : E t = e + ω) (hω : ‖ω‖ ≤ δ) (hδ : 0 ≤ δ)
    (hEmid : ∀ k : ℕ, t < k → k ≤ N → ‖E k‖ ≤ δ)
    (hTlow : ∑ l ∈ range t, ‖T.coeff l‖ ≤ B * Tl)
    (hTt : T.coeff t = (-1) ^ t * B) (hB : 0 ≤ B)
    (hThigh : ∀ l, t < l → l ≤ N → ‖T.coeff l‖ ≤ B * Vh) (hVh : 0 ≤ Vh) (hXb : 0 ≤ Xb) :
    ‖∑ k ∈ range (N + 1), (A * T).coeff k * E k - (-1) ^ t * B * (A.coeff 0 * e)‖ ≤
      B * (Tl * (coeffL1Norm A * Xb) + coeffL1Norm A * δ + N * Vh * (coeffL1Norm A * δ)) := by
  set HA := coeffL1Norm A with hHA
  have hHA0 : 0 ≤ HA := coeffL1Norm_nonneg A
  set dA := A.natDegree with hdA
  set Y : ℕ → ℂ := fun l ↦ ∑ i ∈ range (N + 1 - l), A.coeff i * E (l + i) with hY
  rw [sum_coeff_mul_eq]
  -- the three ranges
  have hsplit : ∑ l ∈ range (N + 1), T.coeff l * Y l =
      ∑ l ∈ range t, T.coeff l * Y l + T.coeff t * Y t +
        ∑ l ∈ Ico (t + 1) (N + 1), T.coeff l * Y l := by
    rw [← sum_range_add_sum_Ico _ (show t + 1 ≤ N + 1 by omega), sum_range_succ]
  -- `Y_l` for `l ≤ t`
  have hYfull : ∀ l, l ≤ t → Y l = ∑ i ∈ range (dA + 1), A.coeff i * E (l + i) := by
    intro l hl
    exact sum_range_coeff_eq_of_le A (fun i ↦ E (l + i)) (by omega)
  have hYlow : ∀ l, l < t → ‖Y l‖ ≤ HA * Xb := by
    intro l hl
    rw [hYfull l hl.le]
    have : ∑ i ∈ range (dA + 1), A.coeff i * E (l + i) =
        ∑ i ∈ range (dA + 1), A.coeff i * X (l + i) := by
      have h0 := hv l
      simp only [hE, mul_sub, sum_sub_distrib, h0, sub_zero]
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (dA + 1), ‖A.coeff i * X (l + i)‖ ≤ ∑ i ∈ range (dA + 1), ‖A.coeff i‖ * Xb :=
          sum_le_sum fun i hi ↦ by
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
            have := hX (l + i) (by omega)
            push_cast at this; exact this
      _ = (∑ i ∈ range (dA + 1), ‖A.coeff i‖) * Xb := by rw [sum_mul]
      _ ≤ HA * Xb := mul_le_mul_of_nonneg_right (sum_norm_coeff_le A _) hXb
  have hYt : ‖Y t - A.coeff 0 * e‖ ≤ HA * δ := by
    rw [hYfull t le_rfl, sum_range_succ', Nat.cast_zero, add_zero, hEt]
    have : ∑ i ∈ range dA, A.coeff (i + 1) * E (t + (i + 1 : ℕ)) + A.coeff 0 * (e + ω) -
        A.coeff 0 * e = ∑ i ∈ range dA, A.coeff (i + 1) * E (t + (i + 1 : ℕ)) + A.coeff 0 * ω := by
      ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ i ∈ range dA, A.coeff (i + 1) * E (t + (i + 1 : ℕ))‖ ≤
        ∑ i ∈ range dA, ‖A.coeff (i + 1)‖ * δ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hi' := mem_range.mp hi
      have := hEmid (t + (i + 1)) (by omega) (by omega)
      push_cast at this ⊢; exact this
    have h2 : ‖A.coeff 0 * ω‖ ≤ ‖A.coeff 0‖ * δ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
    have h3 : ∑ i ∈ range dA, ‖A.coeff (i + 1)‖ * δ + ‖A.coeff 0‖ * δ =
        (∑ i ∈ range (dA + 1), ‖A.coeff i‖) * δ := by
      rw [sum_range_succ' (fun i ↦ ‖A.coeff i‖), add_mul, sum_mul]
    have h4 := sum_norm_coeff_le A (dA + 1)
    nlinarith
  have hYhigh : ∀ l, t < l → l ≤ N → ‖Y l‖ ≤ HA * δ := by
    intro l hl1 hl2
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (N + 1 - l), ‖A.coeff i * E (l + i)‖ ≤
          ∑ i ∈ range (N + 1 - l), ‖A.coeff i‖ * δ := sum_le_sum fun i hi ↦ by
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hi' := mem_range.mp hi
            have := hEmid (l + i) (by omega) (by omega)
            push_cast at this; exact this
      _ = (∑ i ∈ range (N + 1 - l), ‖A.coeff i‖) * δ := by rw [sum_mul]
      _ ≤ HA * δ := mul_le_mul_of_nonneg_right (sum_norm_coeff_le A _) hδ
  rw [hsplit, hTt]
  have e1 : ∑ l ∈ range t, T.coeff l * Y l + (-1) ^ t * B * Y t +
      ∑ l ∈ Ico (t + 1) (N + 1), T.coeff l * Y l - (-1) ^ t * B * (A.coeff 0 * e) =
      ∑ l ∈ range t, T.coeff l * Y l + (-1) ^ t * B * (Y t - A.coeff 0 * e) +
      ∑ l ∈ Ico (t + 1) (N + 1), T.coeff l * Y l := by ring
  rw [e1]
  have b1 : ‖∑ l ∈ range t, T.coeff l * Y l‖ ≤ B * Tl * (HA * Xb) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ range t, ‖T.coeff l * Y l‖ ≤ ∑ l ∈ range t, ‖T.coeff l‖ * (HA * Xb) :=
          sum_le_sum fun l hl ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hYlow l (mem_range.mp hl))
              (norm_nonneg _)
      _ = (∑ l ∈ range t, ‖T.coeff l‖) * (HA * Xb) := by rw [sum_mul]
      _ ≤ B * Tl * (HA * Xb) := mul_le_mul_of_nonneg_right hTlow (by positivity)
  have b2 : ‖(-1) ^ t * B * (Y t - A.coeff 0 * e)‖ ≤ B * (HA * δ) := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left hYt hB
  have b3 : ‖∑ l ∈ Ico (t + 1) (N + 1), T.coeff l * Y l‖ ≤ N * (B * Vh * (HA * δ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l ∈ Ico (t + 1) (N + 1), ‖T.coeff l * Y l‖ ≤
          ∑ l ∈ Ico (t + 1) (N + 1), B * Vh * (HA * δ) := sum_le_sum fun l hl ↦ by
            obtain ⟨hl1, hl2⟩ := mem_Ico.mp hl
            rw [norm_mul]
            exact mul_le_mul (hThigh l (by omega) (by omega)) (hYhigh l (by omega) (by omega))
              (norm_nonneg _) (by positivity)
      _ = ((N + 1 - (t + 1) : ℕ) : ℝ) * (B * Vh * (HA * δ)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ N * (B * Vh * (HA * δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by omega : N + 1 - (t + 1) ≤ N)
  calc _ ≤ ‖∑ l ∈ range t, T.coeff l * Y l‖ + ‖(-1) ^ t * B * (Y t - A.coeff 0 * e)‖ +
        ‖∑ l ∈ Ico (t + 1) (N + 1), T.coeff l * Y l‖ := norm_add₃_le
    _ ≤ B * Tl * (HA * Xb) + B * (HA * δ) + N * (B * Vh * (HA * δ)) := by linarith
    _ = _ := by ring

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.main_term_bound__sol := @SymBoolFunc.main_term_bound__sol
