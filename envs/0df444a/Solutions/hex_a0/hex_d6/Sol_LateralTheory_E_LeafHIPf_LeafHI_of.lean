-- Prove2me | solution 1 for LateralTheory.E.LeafHIPf.LeafHI_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:48:19.016715+00:00
-- url     : https://prove2.me/submissions/9e16da87-c841-4ef1-8307-6c28a73bb5a6

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_09.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_LeafHIPf
import Theorems.hex_94.hex_e8.Thm_LateralTheory_E_LeafHIPf_step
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafHIPf
namespace LateralTheory.E.LeafHIPf
theorem _root_.solution : LateralTheory.E.t_E6Cut.LeafHI := by
  intro b3 c4 q _ i X hq
  refine b3 q (𝔸(Fin 1; X) ↘ X) (𝟙 X) hq i (fun A _ s _ => ?_)
  have hqA : IsUnit (q : A) := by
    simpa using hq.map (s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom
  exact step _ X A s _ (Category.comp_id _) _ ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) (c4 q A hqA i)
end LateralTheory.E.LeafHIPf
