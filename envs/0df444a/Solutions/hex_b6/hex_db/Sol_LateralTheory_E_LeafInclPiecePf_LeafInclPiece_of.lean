-- Prove2me | solution 1 for LateralTheory.E.LeafInclPiecePf.LeafInclPiece_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:17:42.539067+00:00
-- url     : https://prove2.me/submissions/efd45a60-822c-40a0-b523-62fb4c95d63b

import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Theorems.hex_87.hex_09.Thm_LateralTheory_E_LeafInclPiecePf_bcLift_lvl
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclPiecePf
namespace LateralTheory.E.LeafInclPiecePf
theorem _root_.solution (hA : LeafInclMap) (hB : LeafInclOpen) : LeafInclPiece := by
  intro k _ Ω _ _ X f hf U W hWU R hR DU DW qU qW vU vW hqU hqW hU hW
  obtain ⟨R1, h1, hR1, ψ, hψ, hc⟩ := hA k Ω f hf U W hWU R hR DU DW qU qW vU vW hqU hqW hU hW
  obtain ⟨R', h1R', hR', H⟩ := hB k Ω f hf U W hWU R hR DU DW qU qW vU vW hqU hqW hU hW R1 h1 hR1 ψ hψ hc
  refine ⟨R', h1.trans h1R', hR', fun R'' h hR'' => ?_⟩
  have h1' : R1 ≤ R'' := h1R'.trans hR''
  refine ⟨descMap h1 h h1' qU qW ψ hψ, H R'' h h1' hR'', pullback.lift_snd _ _ _, ?_⟩
  apply pullback.hom_ext
  · simp only [descMap, Category.assoc, pullback.lift_fst]
    rw [reassoc_of% (bcLift_lvl h1 h h1' hW.w), reassoc_of% hc]
    unfold bcLift
    erw [pullback.lift_fst, pullback.lift_fst]
  · simp only [descMap, Category.assoc, pullback.lift_snd]
    unfold bcLift
    erw [pullback.lift_snd, pullback.lift_snd]
    simp only [Category.assoc, Scheme.homOfLE_ι_assoc]
end LateralTheory.E.LeafInclPiecePf
