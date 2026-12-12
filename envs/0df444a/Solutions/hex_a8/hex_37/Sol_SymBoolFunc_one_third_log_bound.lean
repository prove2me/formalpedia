-- Prove2me | solution 1 for SymBoolFunc.one_third_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:10:08.257394+00:00
-- url     : https://prove2.me/submissions/c465a21c-50a8-4e0f-9bd4-8dac59f5d461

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
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_4f.hex_98.Thm_SymBoolFunc_agreement_interval
import Theorems.hex_72.hex_75.Thm_SymBoolFunc_central_recurrence
import Theorems.hex_03.hex_94.Thm_SymBoolFunc_long_agreement_impossible
import Theorems.hex_0a.hex_4b.Thm_SymBoolFunc_short_agreement_impossible

section

namespace SymBoolFunc

open Polynomial

theorem boolValue_injective {K : Type*} [Zero K] [One K] [NeZero (1 : K)] :
    Function.Injective (boolValue (K := K)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all

section Interpolation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem natDegree_gridInterpolant_le (H : Fin (n + 1) → K) :
    (gridInterpolant H).natDegree ≤ n := by
  apply Polynomial.natDegree_le_of_degree_le
  simpa [gridInterpolant] using Lagrange.degree_interpolate_le (s := Finset.univ) H
    (grid_injective (K := K) (n := n)).injOn

end Interpolation

theorem degree_le {n : ℕ} (F : Profile n) : degree F ≤ n :=
  natDegree_gridInterpolant_le _

theorem deficit_add_degree {n : ℕ} (F : Profile n) : deficit F + degree F = n :=
  Nat.sub_add_cancel (degree_le F)

theorem nonconstant_interpolant_ne_const {n : ℕ} {F : Profile n} (hF : Nonconstant F)
    (c : ℚ) : interpolant F ≠ C c := by
  intro h
  obtain ⟨i, j, hij⟩ := hF
  apply hij
  apply boolValue_injective (K := ℚ)
  have hi := eval_interpolant F i
  have hj := eval_interpolant F j
  simp only [h, eval_C] at hi hj
  exact hi.symm.trans hj

theorem nonconstant_interpolant_ne_zero {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    interpolant F ≠ 0 := by
  simpa using nonconstant_interpolant_ne_const hF 0

/-- The root-count part of Lemma `lem:degree-and-moments`. -/
theorem root_count_degree_lower_bound {n : ℕ} {F : Profile n} (hF : Nonconstant F) :
    n + 1 ≤ 2 * degree F := by
  by_contra hn
  have hdeg : (interpolant F * (interpolant F - 1)).natDegree < n + 1 := by
    have hsub : (interpolant F - 1).natDegree ≤ (interpolant F).natDegree := by
      simpa using (Polynomial.natDegree_sub_le (interpolant F) 1)
    have hmul := Polynomial.natDegree_mul_le (p := interpolant F) (q := interpolant F - 1)
    dsimp [degree] at hn
    omega
  have hz : interpolant F * (interpolant F - 1) = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (Finset.univ : Finset (Fin (n + 1))) (grid_injective (K := ℚ)).injOn
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)
    · intro i _
      simp only [eval_mul, eval_sub, eval_one, eval_interpolant]
      cases F i <;> norm_num
  rcases mul_eq_zero.mp hz with h | h
  · exact nonconstant_interpolant_ne_zero hF h
  · exact nonconstant_interpolant_ne_const hF 1 (by simpa using sub_eq_zero.mp h)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

/-- Section 10.3 (conclusion): for large `Λ_*` and then large `n`, no nonconstant profile has
deficit at least `⌈Λ_*^{2/3} n^{1/3} ℓ^{2/3}⌉`. -/
theorem eventually_no_large_deficit :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Profile n, Nonconstant F →
      deficit F < deficitScale Λs n := by
  filter_upwards [central_recurrence, agreement_interval, short_agreement_impossible,
    long_agreement_impossible] with Λs h₁ h₂ h₃ h₄
  filter_upwards [h₁, h₂, h₃, h₄, eventually_ge_atTop 1] with n hc ha hs hl hn
  intro F hF
  by_contra hge
  let S : Standing Λs n := ⟨F, hF, Nat.le_of_not_lt hge⟩
  obtain ⟨C⟩ := hc S
  rcases ha S C with ⟨W, hW0, hfull⟩ | ⟨S', C', W, hD⟩
  · apply hl S C W _ (Or.inr hfull)
    have hu : W.u = n := by simp [WorkingBlock.u, hW0]
    rw [hu]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · by_cases hu : (W.u : ℝ) ≤ n / 128
    · exact hs S' C' W hD hu
    · exact hl S' C' W (lt_of_not_ge hu) (Or.inl hD)

theorem maxDeficit_one : maxDeficit 1 = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro F hF
  have h := root_count_degree_lower_bound (Finset.mem_filter.mp hF).2
  have hd := deficit_add_degree F
  omega

/-- For `n ≥ 3`, `ℓ = log(n+3) ≤ 2 log n`. -/
theorem ellOf_le_two_log {n : ℕ} (hn : 3 ≤ n) : ellOf n ≤ 2 * Real.log n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [ellOf, ← Real.log_rpow (by linarith), Real.rpow_two]
  exact Real.log_le_log (by linarith) (by nlinarith)

/-- Theorem `thm:one-third-degree-bound`: there is an absolute constant `C > 0` such that
`Δ(n) ≤ C n^{1/3} (log n)^{2/3}` for every positive integer `n`. -/
theorem one_third_log_bound__sol :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (maxDeficit n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
  classical
  obtain ⟨Λs, hev, hΛ⟩ := (eventually_no_large_deficit.and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  set N : ℕ := max N₀ 3 with hNdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hlog2 _
  set C : ℝ := max ((2 : ℝ) ^ (2 / 3 : ℝ) * Λs ^ (2 / 3 : ℝ)) (N / Real.log 2 ^ (2 / 3 : ℝ))
    with hC
  have hC1 : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) * Λs ^ (2 / 3 : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨C, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro n hn
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have h1 : n = 1 := by omega
    subst h1
    simp [maxDeficit_one]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlogpos : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
  have hn13 : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hlogpow : Real.log 2 ^ (2 / 3 : ℝ) ≤ Real.log n ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hlog2.le hlogn (by norm_num)
  have hRHS : C * Real.log 2 ^ (2 / 3 : ℝ) ≤
      C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
    have hCpos : 0 ≤ C := (lt_of_lt_of_le hC1 (le_max_left _ _)).le
    calc C * Real.log 2 ^ (2 / 3 : ℝ) ≤ C * Real.log n ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogpow hCpos
      _ ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hCpos
          nlinarith [Real.rpow_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)) (2 / 3 : ℝ)]
  rcases Nat.lt_or_ge n N with hnN | hnN
  · -- finitely many small sizes: `Δ(n) ≤ n < N`
    have hmax : (maxDeficit n : ℝ) ≤ n := by
      have : maxDeficit n ≤ n := Finset.sup_le fun F _ ↦ Nat.sub_le _ _
      exact_mod_cast this
    have hN : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
    have hCN : (N : ℝ) ≤ C * Real.log 2 ^ (2 / 3 : ℝ) := by
      have := le_max_right ((2 : ℝ) ^ (2 / 3 : ℝ) * Λs ^ (2 / 3 : ℝ))
        (N / Real.log 2 ^ (2 / 3 : ℝ))
      rw [← hC] at this
      rwa [div_le_iff₀ hl2] at this
    linarith
  · -- large sizes: `Δ(n) < ⌈Λ_*^{2/3} n^{1/3} ℓ^{2/3}⌉`
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hnN
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hnN
    have hbound := hN₀ n hn0
    set x : ℝ := Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * ellOf n ^ (2 / 3 : ℝ) with hx
    have hx0 : 0 ≤ x := by
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hell : 0 ≤ ellOf n := Real.log_nonneg (by linarith)
      positivity
    have hmax : maxDeficit n ≤ ⌈x⌉₊ - 1 := by
      apply Finset.sup_le
      intro F hF
      have := hbound F (Finset.mem_filter.mp hF).2
      rw [deficitScale, ← hx] at this
      omega
    have hxle : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
      have hc : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
      rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | hpos
      · simp [h0, hx0]
      · rw [Nat.cast_sub hpos, Nat.cast_one]
        linarith
    have hell : ellOf n ^ (2 / 3 : ℝ) ≤ (2 * Real.log n) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg (by have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
        (ellOf_le_two_log hn3) (by norm_num)
    have hxC : x ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
      have hmul : (2 * Real.log n) ^ (2 / 3 : ℝ) =
          (2 : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) :=
        Real.mul_rpow (by norm_num) hlogpos.le
      have hpos : 0 ≤ Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc x ≤ Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.log n) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hell hpos
        _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Λs ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) *
              Real.log n ^ (2 / 3 : ℝ) := by rw [hmul]; ring
        _ ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n ^ (2 / 3 : ℝ) := by
            gcongr
            exact le_max_left _ _
    calc (maxDeficit n : ℝ) ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hmax
      _ ≤ x := hxle
      _ ≤ _ := hxC

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.one_third_log_bound__sol := @SymBoolFunc.one_third_log_bound__sol
