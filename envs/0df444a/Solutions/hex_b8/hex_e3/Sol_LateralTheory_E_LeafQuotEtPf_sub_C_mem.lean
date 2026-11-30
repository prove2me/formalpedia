-- Prove2me | solution 1 for LateralTheory.E.LeafQuotEtPf.sub_C_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:29.808383+00:00
-- url     : https://prove2.me/submissions/cd587f5d-3551-406d-a8a3-56a34c3e8503

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf
namespace LateralTheory.E.LeafQuotEtPf
theorem _root_.solution {d : ℕ} {C : Type} [CommRing C] (p : MvPolynomial (Fin d) C) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ J0 d C := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : p + q - MvPolynomial.C (MvPolynomial.constantCoeff (p + q)) =
      (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) +
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) := by simp; ring
    rw [this]; exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
end LateralTheory.E.LeafQuotEtPf
