-- Prove2me | solution 1 for SeveralComplexVariables.partialDeriv_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:45.058104+00:00
-- url     : https://prove2.me/submissions/baa7b86d-1a0f-4814-8a6f-4da131a2cf75

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_f2.hex_07.Thm_SeveralComplexVariables_fderiv_eq_sum_partialDeriv
public import Theorems.hex_fe.hex_6e.Thm_SeveralComplexVariables_complexJacobian_apply
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {κ : Type*} [Fintype κ]
    {f : (ι → ℂ) → (κ → ℂ)} {g : (κ → ℂ) → F} {z : ι → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) (i : ι) :
    partialDeriv i (g ∘ f) z = ∑ j, complexJacobian f z j i • partialDeriv j g (f z) := by
  rw [partialDeriv_eq_fderiv (hg.comp z hf), fderiv_comp z hg hf]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_eq_sum_partialDeriv hg]
  simp_rw [complexJacobian_apply hf]
end SeveralComplexVariables
