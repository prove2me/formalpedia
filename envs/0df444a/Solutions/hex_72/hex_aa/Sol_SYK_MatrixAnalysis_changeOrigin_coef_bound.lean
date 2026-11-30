-- Prove2me | solution 1 for SYK.MatrixAnalysis.changeOrigin_coef_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:41:05.293487+00:00
-- url     : https://prove2.me/submissions/09c0a951-c756-44cc-ae56-7f14fd9317d8

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_d9.hex_45.Thm_SYK_MatrixAnalysis_word_trace_bound
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section
open scoped ComplexOrder
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section WordBounds
open scoped Nat
section
open scoped ComplexOrder
end
private theorem prod_weight_finSumEquivOfFinset {k l : ℕ} {s : Finset (Fin (k + l))}
    (hs : s.card = l) (hl : sᶜ.card = k) (D : Matrix n n 𝕜) (w : Fin k → Matrix n n 𝕜) :
    (∏ i : Fin (k + l), if i ∈ s then (1 : ℝ) else
        ‖Sum.elim (fun _ : Fin l => D) w ((finSumEquivOfFinset hs hl).symm i)‖) =
      ∏ j, ‖w j‖ := by
  rw [← (finSumEquivOfFinset hs hl).prod_comp, Fintype.prod_sum_type]
  have h1 : ∀ a : Fin l, finSumEquivOfFinset hs hl (Sum.inl a) ∈ s := fun a => by
    rw [finSumEquivOfFinset_inl]; exact Finset.orderEmbOfFin_mem s hs a
  have h2 : ∀ b : Fin k, finSumEquivOfFinset hs hl (Sum.inr b) ∉ s := fun b => by
    rw [finSumEquivOfFinset_inr]
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hl b)
  simp only [h1, h2, if_true, if_false, Finset.prod_const_one, one_mul, Equiv.symm_apply_apply,
    Sum.elim_inr]
omit [RCLike 𝕜] [Fintype n] [DecidableEq n] in
private theorem elim_finSumEquivOfFinset_of_mem {k l : ℕ} {s : Finset (Fin (k + l))}
    (hs : s.card = l) (hl : sᶜ.card = k) (D : Matrix n n 𝕜) (w : Fin k → Matrix n n 𝕜)
    (i : Fin (k + l)) (hi : i ∈ s) :
    Sum.elim (fun _ : Fin l => D) w ((finSumEquivOfFinset hs hl).symm i) = D := by
  rcases h : (finSumEquivOfFinset hs hl).symm i with a | b
  · rfl
  · exfalso
    have : i = finSumEquivOfFinset hs hl (Sum.inr b) := by
      rw [← h, Equiv.apply_symm_apply]
    rw [this, finSumEquivOfFinset_inr] at hi
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem sᶜ hl b) hi
end WordBounds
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
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
open scoped Nat
namespace SYK.MatrixAnalysis
theorem _root_.solution [Nonempty n] (D : Matrix n n 𝕜)
    (hD : ∀ l : ℕ, 1 ≤ l → normalizedSchattenNorm l D ^ l = ‖normalizedTrace (D ^ l)‖)
    (a : 𝕜) (S : ℝ) (hS : HasSum (fun l : ℕ => ‖normalizedTrace (D ^ l)‖ / (l ! : ℝ)) S)
    (k : ℕ) (w : Fin k → Matrix n n 𝕜) :
    ‖(((a • normalizedTraceCLM : Matrix n n 𝕜 →L[𝕜] 𝕜).compFormalMultilinearSeries
        (NormedSpace.expSeries 𝕜 (Matrix n n 𝕜))).changeOrigin D k) w‖ ≤
      ‖a‖ * (∏ i, ‖w i‖) / (k ! : ℝ) * S := by
  set L : Matrix n n 𝕜 →L[𝕜] 𝕜 := a • normalizedTraceCLM with hL
  set P := L.compFormalMultilinearSeries (NormedSpace.expSeries 𝕜 (Matrix n n 𝕜)) with hP
  have hfps : HasFPowerSeriesOnBall (L ∘ NormedSpace.exp) P 0 ⊤ :=
    L.comp_hasFPowerSeriesOnBall NormedSpace.exp_hasFPowerSeriesOnBall
  have hrad : P.radius = ⊤ := top_le_iff.mp hfps.r_le
  have hsum := (P.hasFPowerSeriesOnBall_changeOrigin k (by simp [hrad])).hasSum
    (y := D) (by rw [hrad]; simp)
  rw [zero_add] at hsum
  have hsumw := (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin k => Matrix n n 𝕜) 𝕜 w).hasSum hsum
  simp only [ContinuousMultilinearMap.apply_apply] at hsumw
  refine hsumw.norm_le_of_bounded (hS.mul_left (‖a‖ * (∏ i, ‖w i‖) / (k ! : ℝ))) fun l => ?_
  -- bound on each term
  rw [FormalMultilinearSeries.changeOriginSeries, sum_apply,
    sum_apply]
  have hterm : ∀ s : {s : Finset (Fin (k + l)) // s.card = l},
      ‖P.changeOriginSeriesTerm k l s s.2 (fun _ => D) w‖ ≤
        ‖a‖ * ((k + l)! : ℝ)⁻¹ * ((∏ i, ‖w i‖) * ‖normalizedTrace (D ^ l)‖) := by
    intro s
    have hl : (sᶜ : Finset (Fin (k + l))).card = k := by
      rw [Finset.card_compl, Fintype.card_fin, s.2, Nat.add_sub_cancel]
    rw [FormalMultilinearSeries.changeOriginSeriesTerm,
      ContinuousMultilinearMap.curryFinFinset_apply]
    rw [hP, ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    simp only [NormedSpace.expSeries, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, map_smul, hL,
      normalizedTraceCLM_apply, smul_eq_mul, smul_eq_mul,
      norm_mul, norm_mul, norm_inv, RCLike.norm_natCast, mul_assoc]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)
    have hw := word_trace_bound D hD (k + l)
      (fun i => Sum.elim (fun _ : Fin l => D) w ((finSumEquivOfFinset s.2 hl).symm i))
      (fun i => i ∈ (s : Finset (Fin (k + l))))
      (fun i hi => elim_finSumEquivOfFinset_of_mem s.2 hl D w i hi)
    rw [prod_weight_finSumEquivOfFinset s.2 hl D w] at hw
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter, s.2] using hw
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hterm s).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  have hfact : ((k + l).choose l : ℝ) * ((k + l)! : ℝ)⁻¹ = ((k ! : ℝ) * (l ! : ℝ))⁻¹ := by
    have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ k + l by omega)
    rw [Nat.add_sub_cancel] at h
    have h' : ((k + l).choose l : ℝ) * (l ! : ℝ) * (k ! : ℝ) = ((k + l)! : ℝ) := by
      exact_mod_cast h
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    have hl' : (l ! : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  calc ((k + l).choose l : ℝ) *
        (‖a‖ * ((k + l)! : ℝ)⁻¹ * ((∏ i, ‖w i‖) * ‖normalizedTrace (D ^ l)‖))
      = ‖a‖ * (((k + l).choose l : ℝ) * ((k + l)! : ℝ)⁻¹) *
          ((∏ i, ‖w i‖) * ‖normalizedTrace (D ^ l)‖) := by ring
    _ = ‖a‖ * (∏ i, ‖w i‖) / (k ! : ℝ) * (‖normalizedTrace (D ^ l)‖ / (l ! : ℝ)) := by
        rw [hfact]
        field_simp
    _ ≤ _ := le_rfl
end SYK.MatrixAnalysis
