-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_carlsonRecurrencePoint_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:46.68131+00:00
-- url     : https://prove2.me/submissions/42bf13b0-f502-4130-873a-e608dab2a9dc

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
public import Theorems.hex_29.hex_29.Thm_MvPolynomial_hasDerivAt_eval_update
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
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (p : MvPolynomial (Option (ι ⊕ ι)) ℂ)
    (a : ℂ) (b z : ι → ℂ) :
    HasDerivAt (fun s => p.eval (carlsonRecurrencePoint s b z))
      ((MvPolynomial.pderiv none p).eval (carlsonRecurrencePoint a b z)) a := by
  have h := p.hasDerivAt_eval_update (carlsonRecurrencePoint a b z) none a
  convert h using 1
  · funext s
    congr 2
    ext i
    cases i <;> simp [carlsonRecurrencePoint]
  · congr 2
    ext i
    cases i <;> simp [carlsonRecurrencePoint]
end DirichletTransform
