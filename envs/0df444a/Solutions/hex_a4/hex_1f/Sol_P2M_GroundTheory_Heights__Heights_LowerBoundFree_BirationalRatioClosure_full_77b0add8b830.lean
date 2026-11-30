-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_full_77b0add8b830
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:15.525766+00:00
-- url     : https://prove2.me/submissions/224cd9b1-ea58-4654-9b0c-3b73745a8228

import Mathlib
import Definitions.hex_29.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBirationalRatioClosure
import Definitions.hex_3e.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBirationalRatioClosure
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_eq_prod_mul_6bdcccb158b0
import Theorems.hex_90.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_mem_closure_03ca6f673ecb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.BirationalRatioClosure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BirationalRatioClosure
theorem _root_.solution : BirationalRatioClosure.Statement := by
  intro K _ ι _ Ω _ y c hy hc
  refine eq_top_iff.2 fun s _ ↦ ?_
  obtain ⟨d, g, h, hg, hh, hh0, hgs⟩ := hy s
  have hP : (∏ k, y ⟨k, c k⟩ ^ d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (hc k)
  rw [aeval_eq_prod_mul y c hc hg, aeval_eq_prod_mul y c hc hh] at hgs
  rw [aeval_eq_prod_mul y c hc hh] at hh0
  have hr := right_ne_zero_of_mul hh0
  have hs : s = aeval (fun p ↦ y p / y ⟨p.1, c p.1⟩) g / aeval (fun p ↦ y p / y ⟨p.1, c p.1⟩) h := by
    rw [eq_div_iff hr]
    exact (mul_left_cancel₀ hP (hgs.trans (mul_left_comm _ _ _))).symm
  rw [hs]
  exact div_mem (aeval_mem_closure y c g) (aeval_mem_closure y c h)
end GroundTheory.Heights₂.Heights.LowerBoundFree.BirationalRatioClosure
