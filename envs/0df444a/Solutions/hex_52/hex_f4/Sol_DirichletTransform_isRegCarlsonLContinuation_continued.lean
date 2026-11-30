-- Prove2me | solution 1 for DirichletTransform.isRegCarlsonLContinuation_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:56:57.871141+00:00
-- url     : https://prove2.me/submissions/49f78e64-b81d-4eb3-bca9-0b0adca67ebb

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Theorems.hex_a3.hex_08.Thm_DirichletTransform_analyticOnNhd_regCarlsonLContinued
public import Theorems.hex_f8.hex_c8.Thm_DirichletTransform_regCarlsonLContinued_eq_integral

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    IsRegCarlsonContinuation (carlsonLKernel t) z (regCarlsonLContinued t z hz) :=
  ⟨analyticOnNhd_regCarlsonLContinued t hz,
    fun _ hb => regCarlsonLContinued_eq_integral t hz hb⟩
end DirichletTransform
