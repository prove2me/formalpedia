-- Prove2me | solution 1 for LateralTheory.E.LeafConsPfB.LeafGlob_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:49.2074+00:00
-- url     : https://prove2.me/submissions/7e648700-9dda-4667-a449-0eca6eebbf7d

import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
import Theorems.hex_7f.hex_64.Thm_LateralTheory_E_LeafConsPfB_rpl_congr
import Theorems.hex_47.hex_7d.Thm_P2M_LateralTheory_E_LeafConsPfB_rpl_comp__ad74fd34f40f
import Theorems.hex_4d.hex_b0.Thm_LateralTheory_E_LeafConsPfB_L1
import Theorems.hex_98.hex_87.Thm_LateralTheory_E_LeafConsPfB_L3
import Theorems.hex_2b.hex_c9.Thm_LateralTheory_E_LeafConsPfB_L2
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_b2.hex_1b.Thm_LateralTheory_E_LeafConsPfA_rpl_bij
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfB
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafConsPfA
namespace LateralTheory.E.LeafConsPfB
theorem _root_.solution : LateralTheory.E.LeafConsPf.LeafGlob := by
  intro q _ i B W Y0 Y1 Y2 ι _ p g1 g2 K0 K1 K2 L f g ℓ l0 l1 l2 lL r0 r1 r2 rL mf mg mℓ
  refine ⟨fun n y => l0 (top B) n (TT q i p ι n y), fun n y => l2 (top B) n (TT q i (g2 ≫ g1 ≫ p) ι n y),
    fun n c => lL (top B) n (TL q i ι n c), ?_, ?_, ?_, ?_⟩
  · intro n
    exact (r2.1 _ n).1.comp (rpl_bij _ _ _ _ _ _ _ _).1
  · intro n
    exact (rL.1 _ n).2.comp (rpl_bij _ _ _ _ _ _ _ _).2
  · intro n y
    have h1 := mf (top B) n (TT q i p ι n y)
    have h2 := mg (top B) n (rpl q i (prU p ι (top B)) (prU (g1 ≫ p) ι (top B)) (mW p g1 ι (top B)) (mY p g1 (top B))
      (pullback.lift_fst _ _ _).symm n (TT q i p ι n y))
    show l2 (top B) n _ = l0 (top B) n (TT q i p ι n y) ≫ (shiftFunctor _ n).map (f ≫ g)
    rw [Functor.map_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [← h1, ← h2]
    refine congrArg (l2 (top B) n) ?_
    rw [rpl_comp', rpl_comp', rpl_comp']
    apply rpl_congr
    · simpa only [Category.assoc] using L2 ι p g1 g2
    · simpa only [Category.assoc] using L1 p g1 g2
  · intro n c
    have h := mℓ (top B) n (TL q i ι n c)
    refine Eq.trans ?_ h
    refine congrArg (l2 (top B) n) ?_
    rw [rpl_comp', rpl_comp']
    apply rpl_congr
    · simpa only [Category.assoc] using L3 (g2 ≫ g1 ≫ p) ι
    · simp only [toBY]; exact pullback.condition
end LateralTheory.E.LeafConsPfB
