-- Prove2me | solution 1 for PaperI.Split.lambdaE_mul_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:43.498889+00:00
-- url     : https://prove2.me/submissions/7cac6f72-7450-42dc-ae0f-c43219068d18

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_94.hex_c9.Thm_PaperI_Split_kappa_nonneg
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (e : CliqueEdge G) :
    lambdaE G e * kappa G e = min (kappa G e) 1 := by
  by_cases h : G.kappa e = 0 <;> simp_all +decide [Split.lambdaE]
  cases min_cases (1 : ℝ) (G.kappa e)⁻¹ <;> cases min_cases (G.kappa e) 1 <;>
    nlinarith [inv_mul_cancel₀ h, show 0 ≤ G.kappa e from kappa_nonneg G e]
end PaperI.Split
