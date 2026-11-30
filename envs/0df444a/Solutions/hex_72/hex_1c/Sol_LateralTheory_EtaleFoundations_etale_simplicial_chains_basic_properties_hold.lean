-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_simplicial_chains_basic_properties_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:44.849848+00:00
-- url     : https://prove2.me/submissions/0578ed59-5b34-4757-9c36-3796ad32ee1c

import Definitions.hex_f2.hex_29.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsFreeDescription
import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold
import Theorems.hex_95.hex_84.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chainsN_d
import Theorems.hex_3d.hex_f7.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_map_f
import Theorems.hex_f9.hex_b3.Thm_P2M_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_d__494b09a3a0dd
import Theorems.hex_bf.hex_ad.Thm_LateralTheory_EtaleFoundations_ChainsBasicPf_chains_le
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.ChainsBasicPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSimplicialChainsFreeDescription := by
  intro R _
  refine ⟨fun E => chains_le R E, fun {E E'} f p => ?_, fun E p => ?_⟩
  · rw [chains_map_f R f p]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [chains_d' R E p]
    exact chainsN_d R E p
end LateralTheory.EtaleFoundations
