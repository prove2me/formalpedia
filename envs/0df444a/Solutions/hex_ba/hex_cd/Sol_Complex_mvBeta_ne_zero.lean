-- Prove2me | solution 1 for Complex.mvBeta_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:08.504285+00:00
-- url     : https://prove2.me/submissions/4dd99297-145b-4fa4-8967-25385753e399

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
public import Theorems.hex_58.hex_a5.Thm_Complex_sum_re_pos_of_mem_mvBetaConvergent

set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution [Nonempty ι] {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b ≠ 0 := by
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Gamma_ne_zero_of_re_pos (hb i)
  · exact Gamma_ne_zero_of_re_pos (sum_re_pos_of_mem_mvBetaConvergent hb)
end Complex
