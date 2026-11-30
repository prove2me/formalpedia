-- Prove2me | solution 1 for SeveralComplexVariables.iteratedPartialDeriv_congrOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:49.313231+00:00
-- url     : https://prove2.me/submissions/a8f00fe1-5126-4bc8-a988-9c9c98b4deda

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr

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
theorem _root_.solution {U : Set (ι → ℂ)} {f g : (ι → ℂ) → F}
    (hU : IsOpen U) (hfg : EqOn f g U) (is : List ι) :
    EqOn (iteratedPartialDeriv is f) (iteratedPartialDeriv is g) U := by
  induction is with
  | nil => exact hfg
  | cons i is ih =>
    intro z hz
    apply partialDeriv_congr
    filter_upwards [hU.eventually_mem hz] with w hw
    exact ih hw
end SeveralComplexVariables
