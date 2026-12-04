-- Prove2me | solution 1 for GlobalTheory.FunObj.neg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:11:11.202506+00:00
-- url     : https://prove2.me/submissions/4d712dd5-426a-4116-adbb-bc438346dd83

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_29.hex_af.Thm_GlobalTheory_FunObj_neg_sub_mem_block
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
namespace GlobalTheory.FunObj
theorem _root_.solution (P : Finset ℚ) (c sh sh' : ℚ) (t : ℕ) :
    ((P ∪ TPar.block c t).image (· + sh')).image Neg.neg =
      ((P.image (· + sh)).image Neg.neg).image (· + (sh - sh')) ∪ TPar.block (-c - sh') t := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
    rcases mem_union.1 hw with h | h
    · exact mem_union_left _ (mem_image.2 ⟨-(w + sh), mem_image.2 ⟨w + sh, mem_image.2 ⟨w, h, rfl⟩, rfl⟩, by ring⟩)
    · refine mem_union_right _ ?_
      have := neg_sub_mem_block (h := sh').2 h
      rwa [show -w - sh' = -(w + sh') by ring] at this
  · intro hx
    rcases mem_union.1 hx with h | h
    · obtain ⟨_, hy, rfl⟩ := mem_image.1 h
      obtain ⟨_, hy', rfl⟩ := mem_image.1 hy
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hy'
      exact mem_image.2 ⟨w + sh', mem_image.2 ⟨w, mem_union_left _ hw, rfl⟩, by ring⟩
    · refine mem_image.2 ⟨-x + -sh' + sh', mem_image.2 ⟨-x - sh', mem_union_right _ ?_, by ring⟩, by ring⟩
      refine (neg_sub_mem_block (h := sh')).1 ?_
      rwa [show -(-x - sh') - sh' = x by ring]
end GlobalTheory.FunObj
