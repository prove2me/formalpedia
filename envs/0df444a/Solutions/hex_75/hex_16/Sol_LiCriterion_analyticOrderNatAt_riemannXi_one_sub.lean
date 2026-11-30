-- Prove2me | solution 1 for LiCriterion.analyticOrderNatAt_riemannXi_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:16.035633+00:00
-- url     : https://prove2.me/submissions/adbf37cf-4e94-44e6-9c26-6710f844f31a

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_0a.hex_59.Thm_LiCriterion_riemannXi_one_sub
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_1b.hex_19.Thm_LiCriterion_xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero
attribute [local simp] LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity



set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (s : ℂ) :
    analyticOrderNatAt riemannXi (1 - s) = analyticOrderNatAt riemannXi s := by
  have hg : AnalyticAt ℂ (fun w : ℂ => 1 - w) s := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun w : ℂ => 1 - w) s ≠ 0 := by simp
  have hcomp : (riemannXi ∘ fun w : ℂ => 1 - w) = riemannXi :=
    funext fun w => riemannXi_one_sub w
  have h := analyticOrderAt_comp_of_deriv_ne_zero
    (f := riemannXi) (g := fun w : ℂ => 1 - w) hg hg'
  rw [hcomp] at h
  simp only [analyticOrderNatAt, h]
end LiCriterion
