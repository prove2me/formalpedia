-- Prove2me | solution 1 for GlobalTheory.PDivGroup.finite_tate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:50.385674+00:00
-- url     : https://prove2.me/submissions/11ba97b7-bc38-4b8d-bc2a-893b0d7cccf3

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_TateFree_surjective_of_mod
import Theorems.hex_b0.hex_74.Thm_GlobalTheory_PDivGroup_TateOver_conv_eq_one_iff
import Theorems.hex_06.hex_d7.Thm_GlobalTheory_PDivGroup_TateOver_eq_zero_of_forall_pow_smul
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_69.hex_46.Thm_GlobalTheory_PDivGroup_natCard_pts_eq
import Theorems.hex_33.hex_37.Thm_GlobalTheory_PDivGroup_pt_surjective
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply

set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv TateFree
variable {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O)
variable (C : Type) [Field C] [Algebra O C] [IsIntegrallyClosedIn O C] [IsAlgClosed C]
  [CharZero C]
include C
variable [Fact p.Prime]
namespace GlobalTheory.PDivGroup
theorem _root_.solution : Module.Finite ℤ_[p] G.Tate := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : Finite (G.A 1 →ₐ[O] O) :=
    Nat.finite_of_card_ne_zero (by rw [G.natCard_pts_eq C]; positivity)
  choose l hl using G.pt_surjective C 1
  refine .of_surjective (Finsupp.linearCombination ℤ_[p] l)
    (surjective_of_mod _ TateOver.eq_zero_of_forall_pow_smul fun y => ?_)
  obtain ⟨z, hz⟩ := (TateOver.conv_eq_one_iff (y - l (y.pt 1)) 1).1 <| by
    have h : tateLevel G 1 (y - l (y.pt 1)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun y => Additive.ofMul (toConv y)) (hl _).symm
    exact h
  exact ⟨Finsupp.single (y.pt 1) 1, z, by simpa using hz⟩
end GlobalTheory.PDivGroup
