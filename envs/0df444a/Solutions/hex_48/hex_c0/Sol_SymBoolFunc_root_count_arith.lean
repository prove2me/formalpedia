-- Prove2me | solution 1 for SymBoolFunc.root_count_arith
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:13.18676+00:00
-- url     : https://prove2.me/submissions/7bc7b512-3f79-4ab0-924d-2c339ec12a82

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

section

namespace SymBoolFunc

open Complex
open scoped Real

/-- `(b² - a²)/2 ≤ log cos a - log cos b` for `0 ≤ a ≤ b < π/2`. -/
theorem log_cos_gain {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π / 2) :
    (b ^ 2 - a ^ 2) / 2 ≤ Real.log (Real.cos a) - Real.log (Real.cos b) := by
  let h : ℝ → ℝ := fun x ↦ -Real.log (Real.cos x) - x ^ 2 / 2
  have hcos : ∀ x ∈ Set.Ico 0 (π / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ico 0 (π / 2), HasDerivAt h (Real.tan x - x) x := by
    intro x hx
    have hc := hcos x hx
    have h1 : HasDerivAt (fun x ↦ Real.log (Real.cos x)) (-Real.sin x / Real.cos x) x := by
      have := (Real.hasDerivAt_cos x).log hc.ne'
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.neg.sub h2 using 1 <;> try with_reducible_and_instances rfl
    rw [Real.tan_eq_sin_div_cos]; ring
  have hmono : MonotoneOn h (Set.Ico 0 (π / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (π / 2))
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
      linarith [Real.le_tan hx.1.le hx.2]
  have := hmono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab
  simp only [h] at this
  linarith

/-- Lemma `lem:angles-and-weights`(a). -/
theorem angles_weights_gain (n : ℕ) {θ' α : ℝ} (h0 : 0 ≤ θ') (h1 : θ' < α) (h2 : α < π) :
    (n : ℝ) / 8 * (α ^ 2 - θ' ^ 2) ≤
      n * Real.log (Real.cos (θ' / 2) / Real.cos (α / 2)) := by
  have hg := log_cos_gain (a := θ' / 2) (b := α / 2) (by linarith) (by linarith) (by linarith)
  have hc1 : 0 < Real.cos (θ' / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.log_div hc1.ne' hc2.ne']
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem exp_ge_of_d9 {k : ℕ} : (2.718 : ℝ) ^ k ≤ Real.exp k := by
  have h := Real.exp_one_gt_d9
  have : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith) k

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have := exp_ge_of_d9 (k := 2); push_cast at this; nlinarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem pow_eq_exp_log {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

theorem cos_ratio_pow_le {n : ℕ} {θ α : ℝ} (h0 : 0 ≤ θ) (h1 : θ < α) (h2 : α < π) :
    (2 * Real.cos (α / 2)) ^ n * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ ≤
      Real.exp (-((n : ℝ) / 8 * (α ^ 2 - θ ^ 2))) := by
  have hg := angles_weights_gain n h0 h1 h2
  have hc1 : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have e : (2 * Real.cos (α / 2)) ^ n * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ =
      Real.exp (-(n * Real.log (Real.cos (θ / 2) / Real.cos (α / 2)))) := by
    rw [Real.exp_neg, ← pow_eq_exp_log (div_pos hc1 hc2), div_pow, inv_div, mul_pow, mul_pow]
    field_simp
  rw [e, Real.exp_le_exp]
  linarith

theorem rc_gain {n τ α α₂ θ : ℝ} (hn : 0 ≤ n) (hα₁ : α₂ - 4 * τ ≤ α) (hα4 : 0 ≤ α₂ - 4 * τ)
    (hθ0 : 0 ≤ θ) (hθα : θ ≤ α₂ - 8 * τ) :
    n * τ * α₂ - 6 * n * τ ^ 2 ≤ n / 8 * (α ^ 2 - θ ^ 2) := by
  have h1 : (α₂ - 4 * τ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hα4 hα₁ 2
  have h2 : θ ^ 2 ≤ (α₂ - 8 * τ) ^ 2 := pow_le_pow_left₀ hθ0 hθα 2
  have h3 : (α₂ - 4 * τ) ^ 2 - (α₂ - 8 * τ) ^ 2 ≤ α ^ 2 - θ ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ n / 8)
  have e : n / 8 * ((α₂ - 4 * τ) ^ 2 - (α₂ - 8 * τ) ^ 2) = n * τ * α₂ - 6 * n * τ ^ 2 := by ring
  linarith

theorem log_le_of_one_le {w : ℝ} (hw : 1 ≤ w) : Real.log (32 * w) ≤ 4.5 * w := by
  have h1 : Real.log (32 * w) = Real.log 32 + Real.log w := Real.log_mul (by norm_num) (by linarith)
  have h2 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h3 : Real.log 32 ≤ 3.5 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  linarith

theorem rc_removed {K : ℕ} {M ℓ Λs τ σ w CK : ℝ} (hτ : 0 < τ) (hσ8 : 8 * τ ≤ σ)
    (hσw : σ ≤ 4 * w * τ) (hw : 1 ≤ w) (hΛ1 : 1 ≤ Λs) (hK : (K : ℝ) ≤ CK * M * ℓ / (Λs * w))
    (hCK : 0 ≤ CK) (hMℓ : 0 ≤ M * ℓ) :
    (8 * σ / τ) ^ K ≤ Real.exp (4.5 * CK * (M * ℓ)) := by
  have hpos : 0 < 8 * σ / τ := div_pos (by linarith) hτ
  rw [pow_eq_exp_log hpos, Real.exp_le_exp]
  have h1 : 8 * σ / τ ≤ 32 * w := by rw [div_le_iff₀ hτ]; linarith
  have h2 : Real.log (8 * σ / τ) ≤ 4.5 * w :=
    (Real.log_le_log hpos h1).trans (log_le_of_one_le hw)
  have h3 : 0 ≤ Real.log (8 * σ / τ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (K : ℝ) * Real.log (8 * σ / τ) ≤ K * (4.5 * w) := mul_le_mul_of_nonneg_left h2 hK0
    _ ≤ CK * M * ℓ / (Λs * w) * (4.5 * w) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 4.5 * CK * (M * ℓ) / Λs := by field_simp
    _ ≤ 4.5 * CK * (M * ℓ) := div_le_self (by positivity) hΛ1

theorem rc_separated {Ns : ℕ} {n τ α₂ D₀ : ℝ} (hτ : 0 < τ) (h16 : 16 * τ ≤ α₂)
    (hNs : (Ns : ℝ) ≤ D₀) (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂) :
    (5 * α₂ / (τ / 128)) ^ Ns ≤ Real.exp (n * τ * α₂ / 16) := by
  have hr : 16 ≤ α₂ / τ := by rw [le_div_iff₀ hτ]; linarith
  have e : 5 * α₂ / (τ / 128) = 640 * (α₂ / τ) := by field_simp; ring
  rw [e, pow_eq_exp_log (by positivity), Real.exp_le_exp]
  have hl16 : Real.log 16 ≤ Real.log (α₂ / τ) := Real.log_le_log (by norm_num) hr
  have hl640 : Real.log 640 ≤ 3 * Real.log 16 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog : Real.log (640 * (α₂ / τ)) ≤ 4 * Real.log (α₂ / τ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]; linarith
  have hl0 : 0 ≤ Real.log (640 * (α₂ / τ)) := Real.log_nonneg (by nlinarith)
  have hlα : 0 ≤ Real.log (α₂ / τ) := le_trans (Real.log_nonneg (by norm_num)) hl16
  calc (Ns : ℝ) * Real.log (640 * (α₂ / τ)) ≤ D₀ * Real.log (640 * (α₂ / τ)) :=
        mul_le_mul_of_nonneg_right hNs hl0
    _ ≤ D₀ * (4 * Real.log (α₂ / τ)) := by
        rcases le_or_gt 0 D₀ with h | h
        · exact mul_le_mul_of_nonneg_left hlog h
        · have : (Ns : ℝ) < 0 := lt_of_le_of_lt hNs h
          exact absurd this (not_lt.mpr (Nat.cast_nonneg _))
    _ = 64 * D₀ * Real.log (α₂ / τ) / 16 := by ring
    _ ≤ n * τ * α₂ / 16 := by linarith

theorem rc_tail {n : ℕ} {τ X H₀ κ ℓ CF CE M : ℝ} (hn : 0 < n) (hH₀ : H₀ ≤ CE * M * ℓ)
    (hκ : 1 / n ≤ κ) (hℓ : Real.exp ℓ = n + 3) (hMℓX : CE * M * ℓ + 3 * ℓ ≤ (CE + 3) * X)
    (hCF : 0 ≤ CF) (hX : 0 ≤ X) (hCE : 0 ≤ CE) :
    Real.exp (n * τ ^ 2 / 2 + CF * X) + 3 * (n + 1) * (Real.exp H₀ / κ) ≤
      2 * Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have h1 : Real.exp (n * τ ^ 2 / 2 + CF * X) ≤ Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 3 * (n + 1) / κ ≤ Real.exp (3 * ℓ) := by
    rw [div_le_iff₀ hκ0, show 3 * ℓ = ℓ + ℓ + ℓ by ring, Real.exp_add, Real.exp_add, hℓ]
    have : 1 ≤ n * κ := by rwa [div_le_iff₀ hn0, mul_comm] at hκ
    have hκ' : (0 : ℝ) ≤ κ := hκ0.le
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * (n + 1))]
  have h3 : 3 * (n + 1) * (Real.exp H₀ / κ) ≤ Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X) := by
    calc 3 * (n + 1) * (Real.exp H₀ / κ) = Real.exp H₀ * (3 * (n + 1) / κ) := by ring
      _ ≤ Real.exp (CE * M * ℓ) * Real.exp (3 * ℓ) :=
          mul_le_mul (Real.exp_le_exp.mpr hH₀) h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (CE * M * ℓ + 3 * ℓ) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- Step 5 of Lemma `lem:root-count`: the bound of `inner_value_le` is at most
`e^{-n τ α₂/4}`. -/
theorem root_count_arith__sol {n K Ns : ℕ} {M ℓ Λs τ α α₂ θ η σ κ w Nd D₀ H₀ CF CE CK CDeg : ℝ}
    (hn : 0 < n) (hτ : 0 < τ) (h16 : 16 * τ ≤ α₂) (hα₂1 : α₂ ≤ 1 / 16)
    (hα₁ : α₂ - 4 * τ ≤ α) (hαα : α ≤ α₂) (hθ0 : 0 < θ) (hθα : θ ≤ α₂ - 8 * τ)
    (hσ8 : 8 * τ ≤ σ) (hσw : σ ≤ 4 * w * τ) (hw : 1 ≤ w)
    (hΛ1 : 1 ≤ Λs) (hK : (K : ℝ) ≤ CK * M * ℓ / (Λs * w)) (hNs : (Ns : ℝ) ≤ D₀)
    (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂) (hNdη : Nd * η ≤ CDeg * (M ^ 2 * ℓ * τ))
    (hH₀ : H₀ ≤ CE * M * ℓ) (hκ : 1 / n ≤ κ) (hℓ : Real.exp ℓ = n + 3) (hℓ1 : 1 ≤ ℓ)
    (hM1 : 1 ≤ M) (hMτ : 1 ≤ M * τ) (hCF : 0 ≤ CF) (hCE : 0 ≤ CE) (hCK : 0 ≤ CK)
    (hCD : 0 ≤ CDeg) (hscale : 16 * Λs * M ^ 2 * ℓ ≤ n * α₂)
    (hΛC : 4.5 * CK + CDeg + CF + CE + 5 ≤ Λs) :
    (2 * Real.cos (α / 2)) ^ n *
        (2 * ((8 * σ / τ) ^ K * (5 * α₂ / (τ / 128)) ^ Ns) *
          (Real.exp (Nd * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹)) *
        (Real.exp (n * τ ^ 2 / 2 + CF * M ^ 2 * ℓ * τ) + 3 * (n + 1) * (Real.exp H₀ / κ)) ≤
      Real.exp (-(n * τ * α₂ / 4)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
  have hα0 : 0 < α := by linarith
  set X := M ^ 2 * ℓ * τ with hX
  have hMℓ0 : 0 ≤ M * ℓ := by positivity
  have hX1 : M * ℓ ≤ X := by
    have h := mul_le_mul_of_nonneg_left hMτ hMℓ0
    have e : M * ℓ * (M * τ) = X := by rw [hX]; ring
    linarith
  have hℓX : ℓ ≤ X := le_trans (le_mul_of_one_le_left (by linarith) hM1) hX1
  have hX0 : 0 ≤ X := by linarith
  have hXn : X ≤ n * τ * α₂ / (16 * Λs) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hscale hτ.le
    have e1 : X * (16 * Λs) = τ * (16 * Λs * M ^ 2 * ℓ) := by rw [hX]; ring
    have e2 : τ * (n * α₂) = n * τ * α₂ := by ring
    linarith
  have hCX : (4.5 * CK + CDeg + CF + CE + 5) * X ≤ n * τ * α₂ / 16 := by
    have h1 : (4.5 * CK + CDeg + CF + CE + 5) * X ≤ Λs * X :=
      mul_le_mul_of_nonneg_right hΛC hX0
    have h2 : Λs * X ≤ Λs * (n * τ * α₂ / (16 * Λs)) :=
      mul_le_mul_of_nonneg_left hXn (by linarith)
    have h3 : Λs * (n * τ * α₂ / (16 * Λs)) = n * τ * α₂ / 16 := by field_simp
    linarith
  -- the five factors
  have hc1 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc2 : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set P1 := (2 * Real.cos (α / 2)) ^ n * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ with hP1
  set P2 := (8 * σ / τ) ^ K with hP2
  set P3 := (5 * α₂ / (τ / 128)) ^ Ns with hP3
  set P5 := Real.exp (n * τ ^ 2 / 2 + CF * M ^ 2 * ℓ * τ) + 3 * (n + 1) * (Real.exp H₀ / κ)
    with hP5
  have hP1b : P1 ≤ Real.exp (-(n * τ * α₂ - 6 * n * τ ^ 2)) :=
    (cos_ratio_pow_le hθ0.le (by linarith) (by linarith)).trans
      (Real.exp_le_exp.mpr (by linarith [rc_gain hn0.le hα₁ (by linarith) hθ0.le hθα]))
  have hP2b : P2 ≤ Real.exp (4.5 * CK * X) :=
    (rc_removed hτ hσ8 hσw hw hΛ1 hK hCK hMℓ0).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX1 (by positivity)))
  have hP3b : P3 ≤ Real.exp (n * τ * α₂ / 16) := rc_separated hτ h16 hNs hCL
  have hP4b : Real.exp (Nd * η) ≤ Real.exp (CDeg * X) := Real.exp_le_exp.mpr hNdη
  have hP5b : P5 ≤ 2 * Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X) := by
    have e : CF * M ^ 2 * ℓ * τ = CF * X := by rw [hX]; ring
    rw [hP5, e]
    have h1 : CE * M * ℓ ≤ CE * X := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hX1 hCE
    exact rc_tail hn hH₀ hκ hℓ (by linarith) hCF hX0 hCE
  have hP10 : 0 ≤ P1 := by positivity
  have hP20 : 0 ≤ P2 := pow_nonneg (div_nonneg (by linarith) hτ.le) _
  have hP30 : 0 ≤ P3 := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hP50 : 0 ≤ P5 := add_nonneg (Real.exp_pos _).le
    (mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le hκ0.le))
  have hLHS : (2 * Real.cos (α / 2)) ^ n * (2 * (P2 * P3) *
      (Real.exp (Nd * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹)) * P5 =
      2 * (P1 * P2 * P3 * Real.exp (Nd * η) * P5) := by rw [hP1]; ring
  rw [hLHS]
  have hprod : P1 * P2 * P3 * Real.exp (Nd * η) * P5 ≤
      Real.exp (-(n * τ * α₂ - 6 * n * τ ^ 2)) * Real.exp (4.5 * CK * X) *
        Real.exp (n * τ * α₂ / 16) * Real.exp (CDeg * X) *
        (2 * Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X)) := by
    gcongr
  have hexp2 := four_le_exp_two
  calc 2 * (P1 * P2 * P3 * Real.exp (Nd * η) * P5)
      ≤ 2 * (Real.exp (-(n * τ * α₂ - 6 * n * τ ^ 2)) * Real.exp (4.5 * CK * X) *
        Real.exp (n * τ * α₂ / 16) * Real.exp (CDeg * X) *
        (2 * Real.exp (n * τ ^ 2 / 2 + (CF + CE + 3) * X))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 4 * Real.exp (-(n * τ * α₂ - 6 * n * τ ^ 2) + 4.5 * CK * X + n * τ * α₂ / 16 +
          CDeg * X + (n * τ ^ 2 / 2 + (CF + CE + 3) * X)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp 2 * Real.exp (-(n * τ * α₂ - 6 * n * τ ^ 2) + 4.5 * CK * X +
          n * τ * α₂ / 16 + CDeg * X + (n * τ ^ 2 / 2 + (CF + CE + 3) * X)) := by gcongr
    _ = Real.exp (2 + (-(n * τ * α₂ - 6 * n * τ ^ 2) + 4.5 * CK * X + n * τ * α₂ / 16 +
          CDeg * X + (n * τ ^ 2 / 2 + (CF + CE + 3) * X))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(n * τ * α₂ / 4)) := by
        rw [Real.exp_le_exp]
        have hτ2 : (n : ℝ) * τ ^ 2 ≤ n * τ * α₂ / 16 := by
          have := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ n * τ)
          have e : (n : ℝ) * τ * (16 * τ) = 16 * (n * τ ^ 2) := by ring
          linarith
        have hα₂0 : 0 < α₂ := by linarith
        have ha0 : 0 ≤ (n : ℝ) * τ * α₂ := by positivity
        linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.root_count_arith__sol := @SymBoolFunc.root_count_arith__sol
