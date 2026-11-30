-- Prove2me | solution 1 for SeveralComplexVariables.iteratedPartialDeriv_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:36.152271+00:00
-- url     : https://prove2.me/submissions/02f89522-2a48-43ec-b13f-44a188c18f77

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_3f.hex_98.Thm_SeveralComplexVariables_partialDeriv_congr
public import Theorems.hex_4d.hex_ee.Thm_SeveralComplexVariables_partialDeriv_partialDeriv_comm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
theorem _root_.solution {U : Set (ι → ℂ)} {f : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) {is js : List ι} (h : is.Perm js) :
    EqOn (iteratedPartialDeriv is f) (iteratedPartialDeriv js f) U := by
  induction h with
  | nil => intro z hz; rfl
  | cons i h ih =>
      intro z hz
      apply partialDeriv_congr
      filter_upwards [hU.eventually_mem hz] with w hw
      exact ih hw
  | swap i j is =>
      intro z hz
      exact partialDeriv_partialDeriv_comm (hf.iteratedPartialDeriv hU is) hU hz j i
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
end SeveralComplexVariables
