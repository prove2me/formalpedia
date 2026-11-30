-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.repB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:13:52.114405+00:00
-- url     : https://prove2.me/submissions/563a0541-a3b1-424b-93d9-e181af3fd137

import Definitions.hex_bb.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_FunctionalRepresentationByContraction
import Definitions.hex_b5.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_SecondOperatorMemSecondFamily
import Theorems.hex_51.hex_6e.Thm_PositivityTheory_Rg_Sw_LC_CoreC_first_operator_mem_first_family
import Theorems.hex_26.hex_8c.Thm_PositivityTheory_Rg_Sw_LC_CoreC_second_operator_mem_second_family
import Theorems.hex_b6.hex_2d.Thm_PositivityTheory_Rg_Sw_LC_CoreC_nondeg
import Theorems.hex_bb.hex_c4.Thm_PositivityTheory_Rg_Sw_LC_CoreC_Bop_box
import Theorems.hex_1b.hex_18.Thm_PositivityTheory_Rg_Sw_LC_CoreC_contr_sub
import Theorems.hex_07.hex_bc.Thm_PositivityTheory_Rg_Sw_LC_CoreC_contraction_first_operator_adjoint
import Theorems.hex_aa.hex_82.Thm_PositivityTheory_Rg_Sw_LC_CoreC_dop_split
import Theorems.hex_56.hex_48.Thm_PositivityTheory_Rg_Sw_LC_CoreC_functional_representation_by_contraction
import Theorems.hex_55.hex_45.Thm_PositivityTheory_Rg_Sw_LC_CoreC_monomial_mem_second_family
import Theorems.hex_76.hex_8b.Thm_PositivityTheory_Rg_Sw_LC_CoreC_representing_operator_mem_first_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finsupp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
open CoreC
namespace PositivityTheory.Rg.Sw.LC
theorem _root_.solution : RepB := by
  intro m n ε c hc Λ hΛ
  refine ⟨Bop ε c Λ, fun R f hf => Bop_box ε c Λ R f hf, fun f hf g hg => functional_representation_by_contraction ε hc Λ hΛ hf hg, ?_⟩
  intro a b f hf
  have hB1 : Bop ε c Λ (D1 ε c a b f) ∈ F1 ε := representing_operator_mem_first_family ε c Λ _
  have hB2 : D1 ε c a b (Bop ε c Λ f) ∈ F1 ε := first_operator_mem_first_family ε c a b (representing_operator_mem_first_family ε c Λ f)
  rw [← sub_eq_zero]
  refine nondeg ε hc (Submodule.sub_mem _ hB1 hB2) fun u hu => ?_
  have hg : (monomial u (1 : ℂ) : PX m n) ∈ F2 ε := monomial_mem_second_family ε hu 1
  rw [sub_mul, contr_sub, ← functional_representation_by_contraction ε hc Λ hΛ (first_operator_mem_first_family ε c a b hf) hg,
    contraction_first_operator_adjoint ε hc a b (representing_operator_mem_first_family ε c Λ f) hg, ← functional_representation_by_contraction ε hc Λ hΛ hf (second_operator_mem_second_family ε c a b hg), sub_neg_eq_add,
    ← map_add, ← dop_split ε c a b hf hg, hΛ]
end PositivityTheory.Rg.Sw.LC
