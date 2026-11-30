-- Prove2me | solution 1 for SeveralComplexVariables.iteratedPartialDeriv_cauchyTransform_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:21:02.960642+00:00
-- url     : https://prove2.me/submissions/d2911847-99d4-43ad-bda6-d9cba449c8ff

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_32.hex_1c.Thm_SeveralComplexVariables_count_multiIndexList
public import Theorems.hex_de.hex_80.Thm_SeveralComplexVariables_hasDerivAt_cauchyTransform_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


attribute [local simp] SeveralComplexVariables.count_multiIndexList
section
@[expose] public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
namespace SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
private theorem count_cons_eq_update (is : List (Fin d)) (i : Fin d) :
    (fun j => (i :: is).count j) = update (fun j => is.count j) i (is.count i + 1) := by
  funext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji, Ne.symm hji]
private theorem prod_factorial_count_cons (is : List (Fin d)) (i : Fin d) :
    (∏ j, (((i :: is).count j).factorial : ℂ)) =
      (∏ j, ((is.count j).factorial : ℂ)) * (is.count i + 1 : ℂ) := by
  calc
    (∏ j, (((i :: is).count j).factorial : ℂ)) =
        ∏ j, (if j = i then (is.count i + 1 : ℂ) else 1) * ((is.count j).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j; simp [Nat.factorial_succ]
      · simp [hji, Ne.symm hji]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [mul_comm]
end SeveralComplexVariables
end
end
end

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hw : w ∈ polydiscWithRadii c R) (is : List (Fin d)) :
    iteratedPartialDeriv is (cauchyTransform f c R 0) w =
      (∏ j, ((is.count j).factorial : ℂ)) • cauchyTransform f c R (fun j => is.count j) w := by
  induction is generalizing w with
  | nil => simp [iteratedPartialDeriv, Pi.zero_def]
  | cons i is ih =>
    change partialDeriv i (iteratedPartialDeriv is (cauchyTransform f c R 0)) w = _
    have heq : partialDeriv i (iteratedPartialDeriv is (cauchyTransform f c R 0)) w =
        partialDeriv i (fun v => (∏ j, ((is.count j).factorial : ℂ)) •
          cauchyTransform f c R (fun j => is.count j) v) w := by
      apply partialDeriv_congr
      filter_upwards [(isOpen_polydiscWithRadii c R).eventually_mem hw] with v hv
      exact ih hv
    rw [heq, partialDeriv]
    have H := (hasDerivAt_cauchyTransform_update hR hfc hw (fun j => is.count j) i).const_smul
      (∏ j, ((is.count j).factorial : ℂ))
    have HD := H.deriv
    simp only [Pi.smul_def, smul_smul] at HD
    rw [prod_factorial_count_cons, count_cons_eq_update]
    convert! HD using 1
    congr 1
    funext a
    congr 1
    congr 1
    ext j
    by_cases hji : j = i <;> simp [hji]
end SeveralComplexVariables
