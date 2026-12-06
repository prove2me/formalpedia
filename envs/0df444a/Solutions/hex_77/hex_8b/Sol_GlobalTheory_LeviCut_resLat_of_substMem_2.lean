-- Prove2me | solution 2 for GlobalTheory.LeviCut.resLat_of_substMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:18.519336+00:00
-- url     : https://prove2.me/submissions/744d5f46-5ed4-4d20-8803-8bdfc1b596a3

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_a8.hex_4e.Thm_GlobalTheory_LeviCut_mem_range_map_of_flat
import Theorems.hex_6b.hex_27.Thm_GlobalTheory_LeviCut_flat_quot_dualWeyl
import Theorems.hex_71.hex_e8.Thm_GlobalTheory_LeviCut_resT_mem_lTensor
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_LeviCut_resT_mem_rTensor
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_LeviCut_toQ_tmul
import Theorems.hex_d6.hex_e7.Thm_GlobalTheory_LeviCut_toQ_resT
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution : SubstMem → ResLat := by
  intro hS p q ν f hf
  have := flat_quot_dualWeyl q (fun j => ν (Fin.natAdd p j))
  obtain ⟨w, hw⟩ := mem_range_map_of_flat (dualWeyl ℤ p p (fun i => ν (Fin.castAdd q i)))
    (dualWeyl ℤ q q (fun j => ν (Fin.natAdd p j))) (resT ℤ p q f)
    (resT_mem_lTensor hS p q ν f hf) (resT_mem_rTensor hS p q ν f hf)
  rw [← toQ_resT, ← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, toQ_tmul]
    exact Submodule.subset_span ⟨a.1, a.2, b.1, b.2, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
end GlobalTheory.LeviCut
