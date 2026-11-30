-- Prove2me | solution 1 for LateralTheory.E.LeafDiscPf.LeafDisc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:13:52.580196+00:00
-- url     : https://prove2.me/submissions/8517b353-7261-498b-b92d-a755f6a344fc

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
import Theorems.hex_72.hex_7e.Thm_LateralTheory_E_LeafDiscPf_pullK_comp
import Theorems.hex_63.hex_3a.Thm_LateralTheory_E_LeafDiscPf_pullK_id
import Theorems.hex_c9.hex_80.Thm_LateralTheory_E_LeafDiscPf_retr
import Theorems.hex_fc.hex_73.Thm_P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a
import Theorems.hex_dc.hex_51.Thm_P2M_LateralTheory_E_LeafDiscPf_nat__81d712014b35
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory.E.LeafDiscPf
namespace LateralTheory.E.LeafDiscPf
theorem _root_.solution : LateralTheory.E.LeafLevelPf.LeafDisc := by
  intro R _ F P Q g n hs
  let a := mappingCone.map _ _ (ι R P) (ι R Q) (natι R g)
  let b := mappingCone.map _ _ (π R P) (π R Q) (natπ R g)
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b, ← mappingCone.map_comp, retr, mappingCone.map_id]
  refine ⟨fun x y => ?_⟩
  have hx := pullK_comp R a b F n x
  have hy := pullK_comp R a b F n y
  rw [hab, pullK_id] at hx hy
  rw [hx, hy, Subsingleton.elim (HK.pull R b F n x) (HK.pull R b F n y)]
end LateralTheory.E.LeafDiscPf
