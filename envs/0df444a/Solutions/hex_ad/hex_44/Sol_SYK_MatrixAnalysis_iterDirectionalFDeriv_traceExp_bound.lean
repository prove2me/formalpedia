-- Prove2me | solution 1 for SYK.MatrixAnalysis.iterDirectionalFDeriv_traceExp_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:41:40.432234+00:00
-- url     : https://prove2.me/submissions/65d5f449-aa78-47f0-89e3-a575dca9fc00

module
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Theorems.hex_7b.hex_79.Thm_SYK_MatrixAnalysis_DirectionalDerivative_iterDirectionalFDeriv_eq_iteratedFDeriv
public import Theorems.hex_7e.hex_34.Thm_SYK_MatrixAnalysis_contDiff_traceExp
public import Theorems.hex_62.hex_34.Thm_SYK_MatrixAnalysis_abs_eigenvalues_le
public import Theorems.hex_72.hex_aa.Thm_SYK_MatrixAnalysis_changeOrigin_coef_bound
public import Theorems.hex_d1.hex_e3.Thm_SYK_MatrixAnalysis_conjDiag_add_const
public import Theorems.hex_24.hex_37.Thm_SYK_MatrixAnalysis_exp_add_smul_one
public import Theorems.hex_65.hex_a7.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_conjDiag_pow
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_87.hex_aa.Thm_SYK_MatrixAnalysis_normalizedTrace_conjDiag_pow
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_0f.hex_3a.Thm_SYK_MatrixAnalysis_normalizedTrace_smul
public import Theorems.hex_22.hex_a7.Thm_SYK_MatrixAnalysis_trace_exp_smul_of_isHermitian
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one


section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace DirectionalDerivative
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end DirectionalDerivative
attribute [local instance] _root_.SYK.MatrixAnalysis.realNormedSpace
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section RealScalars
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
attribute [local instance] _root_.SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_88
attribute [local instance] _root_.SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_91
attribute [local instance] _root_.SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_94
namespace DerivAux
open scoped Nat in
/-- Sharp bound on the iterated derivatives of the normalized trace exponential at a Hermitian
point: each direction contributes its operator norm. -/
private theorem iteratedFDeriv_traceExp_bound_hermitian [Nonempty n] (A : Matrix n n 𝕜)
    (hA : A.IsHermitian) (k : ℕ) (v : Fin k → Matrix n n 𝕜) :
    ‖iteratedFDeriv ℝ k traceExp A v‖ ≤ (∏ i, ‖v i‖) * ‖traceExp A‖ := by
  set c0 := ‖A‖ with hc0
  set ν : n → ℝ := fun j => hA.eigenvalues j + c0 with hν_def
  have hν : ∀ j, 0 ≤ ν j := fun j => by
    have := abs_eigenvalues_le A hA j
    simp only [ν]
    linarith [neg_abs_le (hA.eigenvalues j)]
  set D := conjDiag A hA ν with hD_def
  have hDeq : D = A + ((c0 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := conjDiag_add_const A hA c0
  have hDtr : ∀ l : ℕ, ‖normalizedTrace (D ^ l)‖ =
      (∑ j, ν j ^ l) / Fintype.card n := fun l => by
    rw [normalizedTrace_conjDiag_pow, RCLike.norm_ofReal, abs_of_nonneg
      (div_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg (hν j) l) (Nat.cast_nonneg _))]
  have hDs : ∀ l : ℕ, 1 ≤ l →
      normalizedSchattenNorm l D ^ l = ‖normalizedTrace (D ^ l)‖ := fun l hl => by
    rw [hDtr, normalizedSchattenNorm_conjDiag_pow A hA ν hν l hl]
  have htE : ‖traceExp A‖ = (∑ j, Real.exp (hA.eigenvalues j)) / Fintype.card n := by
    have h := trace_exp_smul_of_isHermitian A hA 1
    rw [one_smul] at h
    simp only [one_mul] at h
    rw [traceExp, normalizedTrace, h, ← RCLike.ofReal_sum, ← RCLike.ofReal_natCast,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_eq_div]
  set S := (∑ j, Real.exp (ν j)) / Fintype.card n with hS_def
  have hS : HasSum (fun l : ℕ => ‖normalizedTrace (D ^ l)‖ / (l ! : ℝ)) S := by
    have h1 : ∀ j, HasSum (fun l : ℕ => ν j ^ l / (l ! : ℝ)) (Real.exp (ν j)) := fun j => by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (ν j)
    have h2 := (hasSum_sum (s := Finset.univ) fun j _ => h1 j).div_const (Fintype.card n : ℝ)
    have hterms : (fun l : ℕ => ‖normalizedTrace (D ^ l)‖ / (l ! : ℝ)) =
        fun l => (∑ j, ν j ^ l / (l ! : ℝ)) / (Fintype.card n : ℝ) := by
      funext l
      rw [hDtr, Finset.sum_div, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hterms, hS_def]
    exact h2
  have hSeq : Real.exp (-c0) * S = ‖traceExp A‖ := by
    rw [htE, hS_def, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ν]
    rw [← Real.exp_add]
    congr 1
    ring
  set a : 𝕜 := ((Real.exp (-c0) : ℝ) : 𝕜) with ha
  set L : Matrix n n 𝕜 →L[𝕜] 𝕜 := a • normalizedTraceCLM with hL
  set P := L.compFormalMultilinearSeries (NormedSpace.expSeries 𝕜 (Matrix n n 𝕜)) with hP
  have hfps : HasFPowerSeriesOnBall (L ∘ NormedSpace.exp) P 0 ⊤ :=
    L.comp_hasFPowerSeriesOnBall NormedSpace.exp_hasFPowerSeriesOnBall
  have hfpsD : HasFPowerSeriesOnBall (L ∘ NormedSpace.exp) (P.changeOrigin D) D ⊤ := by
    have := hfps.changeOrigin (y := D) (by simp)
    simpa using this
  have hfpsR := hfpsD.restrictScalars (𝕜 := ℝ)
  have hshift : (traceExp : Matrix n n 𝕜 → 𝕜) =
      fun X => (L ∘ NormedSpace.exp) (X + ((c0 : ℝ) : 𝕜) • (1 : Matrix n n 𝕜)) := by
    funext X
    simp only [Function.comp_apply, exp_add_smul_one, hL, ha,
      smul_apply, normalizedTraceCLM_apply,
      normalizedTrace_smul, smul_eq_mul, traceExp]
    rw [← mul_assoc, ← RCLike.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      RCLike.ofReal_one, one_mul]
  have hiter : iteratedFDeriv ℝ k traceExp A =
      iteratedFDeriv ℝ k (L ∘ NormedSpace.exp) D := by
    rw [hshift, iteratedFDeriv_comp_add_right']
    simp only
    rw [← hDeq]
  rw [hiter, hfpsR.iteratedFDeriv_eq_sum_of_completeSpace]
  have hcoef : ∀ σ : Equiv.Perm (Fin k),
      ‖(P.changeOrigin D).restrictScalars ℝ k (fun i => v (σ i))‖ ≤
        (∏ i, ‖v i‖) / (k ! : ℝ) * ‖traceExp A‖ := by
    intro σ
    have h := changeOrigin_coef_bound D hDs a S hS k (fun i => v (σ i))
    rw [Equiv.prod_comp σ (fun i => ‖v i‖)] at h
    calc ‖(P.changeOrigin D).restrictScalars ℝ k (fun i => v (σ i))‖
        = ‖(P.changeOrigin D k) (fun i => v (σ i))‖ := rfl
      _ ≤ ‖a‖ * (∏ i, ‖v i‖) / (k ! : ℝ) * S := h
      _ = (∏ i, ‖v i‖) / (k ! : ℝ) * ‖traceExp A‖ := by
          rw [← hSeq, ha, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
          ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => hcoef σ).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp
end DerivAux
end RealScalars
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
attribute [local instance] SYK.MatrixAnalysis.realNormedSpace
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
namespace SYK.MatrixAnalysis
theorem _root_.solution
    [Nonempty n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian)
    (dirs : List (Matrix n n 𝕜)) :
    ‖DirectionalDerivative.iterDirectionalFDeriv traceExp dirs A‖ ≤
      (dirs.map (fun B => ‖B‖)).prod * ‖traceExp A‖ := by
  rw [DirectionalDerivative.iterDirectionalFDeriv_eq_iteratedFDeriv traceExp
    contDiff_traceExp dirs A, ← Fin.prod_univ_fun_getElem dirs norm]
  exact DerivAux.iteratedFDeriv_traceExp_bound_hermitian A hA _ _
end SYK.MatrixAnalysis
