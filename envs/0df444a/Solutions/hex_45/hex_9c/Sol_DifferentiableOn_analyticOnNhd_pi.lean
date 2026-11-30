-- Prove2me | solution 1 for DifferentiableOn.analyticOnNhd_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:53.366459+00:00
-- url     : https://prove2.me/submissions/df48ddcc-3c68-4e3a-b334-9465a37886df

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_e3.hex_51.Def_SeveralComplexVariables_Osgood
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Theorems.hex_d1.hex_45.Thm_SeveralComplexVariables_analyticOnNhd_pi_of_analyticOnNhd_update
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Set
open scoped Classical
variable {ι F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
namespace DifferentiableOn
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) : AnalyticOnNhd ℂ f U := by
  apply SeveralComplexVariables.analyticOnNhd_pi_of_analyticOnNhd_update hU hf.continuousOn
  intro z hz i
  let V : Set ℂ := {w | Function.update z i w ∈ U}
  have hupdate : Continuous (fun w : ℂ ↦ Function.update z i w) := by fun_prop
  have hupdate_diff : Differentiable ℂ (fun w : ℂ ↦ Function.update z i w) :=
    fun w => (hasDerivAt_update z i w).differentiableAt
  have hV : IsOpen V := hU.preimage hupdate
  have hd : DifferentiableOn ℂ (fun w ↦ f (Function.update z i w)) V := by
    intro w hw
    exact (((hf _ hw).differentiableAt (hU.mem_nhds hw)).comp w
      hupdate_diff.differentiableAt).differentiableWithinAt
  exact hd.analyticAt (hV.mem_nhds (by simpa [V] using hz))
end DifferentiableOn
