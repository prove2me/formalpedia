-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceJointPolynomial_zero_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:38:19.891816+00:00
-- url     : https://prove2.me/submissions/373a9bb6-ebb3-4f09-b0b4-4baa6abe93ad

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
public import Theorems.hex_fc.hex_0c.Thm_DirichletTransform_eval_carlsonAssociatedRecurrenceJointPolynomial
public import Theorems.hex_0d.hex_b0.Thm_DirichletTransform_IsCarlsonGammaRegular_ascPochhammer_ne_zero
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution :
    carlsonAssociatedRecurrenceJointPolynomial (ι := ι) 0 ≠ 0 := by
  intro h
  have H := congrArg (MvPolynomial.eval (carlsonRecurrencePoint (-1) (fun _ : ι => 1)
    (fun _ => 1))) h
  rw [eval_carlsonAssociatedRecurrenceJointPolynomial] at H
  simp only [carlsonAssociatedRecurrencePolynomial, ↓reduceIte, MvPolynomial.eval_C,
    map_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at H
  have heq : (Fintype.card ι : ℂ) - -1 - Fintype.card ι + 1 = 2 := by ring
  rw [heq] at H
  have hreg : IsCarlsonGammaRegular (2 : ℂ) := by
    intro n hn
    have hn' := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hn'
    norm_num at hn'
    linarith
  exact (hreg.ascPochhammer_ne_zero (Fintype.card ι - 1)) H
end DirichletTransform
