-- Prove2me | solution 1 for Helfgott.integrable_Farc_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T10:36:50.164479+00:00
-- url     : https://prove2.me/submissions/60c3316b-046c-4d29-a487-9db770cd7669

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

lemma continuous_expSum_if {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) : Continuous (expSum a) := by
  have hf : ∀ n : ℕ, Continuous (fun α : AddCircle (1 : ℝ) => a n * (fourier (n : ℤ) α : ℂ)) :=
    fun n => by fun_prop
  have h := continuous_tsum hf ha (fun n α => by
    have hle : ‖a n * (fourier (n : ℤ) α : ℂ)‖ ≤ ‖a n‖ := by
      have hz : ‖(fourier (n : ℤ) α : ℂ)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      rw [norm_mul, hz, mul_one]
    exact hle)
  have key : (fun x : AddCircle (1 : ℝ) => ∑' n : ℕ,
      a n * (fourier (n : ℤ) : AddCircle (1 : ℝ) → ℂ) x) = expSum a := by
    funext x
    simp only [expSum]
  rw [← key]
  exact h

lemma continuous_expSum_sq_if {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (q : ℕ) :
    Continuous fun β : ℝ =>
      ∑ b ∈ Bset q, ‖expSum a ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by
  have h1 := continuous_expSum_if ha
  refine continuous_finset_sum _ (fun b _ => ?_)
  have h2 : Continuous (fun β : ℝ => ((((((b : ℝ) / (q : ℝ)) + β : ℝ))) : AddCircle (1 : ℝ))) := by
    fun_prop
  exact (h1.comp h2).norm.pow 2

lemma integrable_ite_abs_lt_if {T : ℝ → ℝ} (hT : Continuous T) (w : ℝ) :
    Integrable (fun β : ℝ => if |β| < w then T β else 0) := by
  have heq : (fun β : ℝ => if |β| < w then T β else 0) = (Ioo (-w) w).indicator T := by
    funext β
    simp only [Set.indicator_apply, Set.mem_Ioo, abs_lt]
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  exact (hT.integrableOn_Icc (a := -w) (b := w)).mono_set Ioo_subset_Icc_self

end Helfgott

open Helfgott

theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) (δ₀ R x : ℝ) :
    Integrable (Farc a δ₀ R x) := by
  unfold Farc
  exact integrable_finsetSum (Qset R) (fun q _ =>
    integrable_ite_abs_lt_if (continuous_expSum_sq_if ha q) _)
