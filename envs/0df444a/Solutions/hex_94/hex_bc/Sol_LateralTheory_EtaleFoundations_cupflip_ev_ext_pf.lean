-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.cupflip_ev_ext_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:57:22.905018+00:00
-- url     : https://prove2.me/submissions/228dba3b-42f1-41b6-8bc6-29c7a1b3f1b1

import Definitions.hex_24.hex_b4.Def_Development_EtaleCohomology_TateTwists_CcCupFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Definitions.hex_0c.hex_3b.Def_Development_EtaleCohomology_TateTwists_CcAwFlipPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_bb.hex_28.Thm_LateralTheory_Fin_EtaleCochainExistsOfNaturalEvaluation_intersectionNumber_baseChange
import Theorems.hex_53.hex_11.Thm_LateralTheory_Fin_EtaleFreeSheafUniversalProperty_intersectionNumber_baseChange
import Theorems.hex_6b.hex_41.Thm_LateralTheory_Fin_EtaleSimplicialChainsFreeDescription_intersectionNumber_baseChange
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
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.cupflip_ev_ext := by
  intro R _ E I n α β hab
  refine Cochain.ext _ _ fun p q hpq => ?_
  rcases le_or_gt p 0 with hp | hp
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, p = -(N : ℤ) := ⟨p.natAbs, by omega⟩
    have key : (chainsXIso R E N).inv ≫ α.v _ q hpq = (chainsXIso R E N).inv ≫ β.v _ q hpq := by
      refine (LateralTheory.Fin.EtaleFreeSheafUniversalProperty.intersectionNumber_baseChange R _ _).2.1 _ _ fun U x => ?_
      exact hab N q hpq U x
    simpa using congrArg (fun f => (chainsXIso R E N).hom ≫ f) key
  · have := (LateralTheory.Fin.EtaleSimplicialChainsFreeDescription.intersectionNumber_baseChange R).1 E
    have hz : IsZero (((chains R).obj E).X p) := CochainComplex.isZero_of_isStrictlyLE _ 0 p hp
    exact hz.eq_of_src _ _
end LateralTheory.EtaleFoundations
