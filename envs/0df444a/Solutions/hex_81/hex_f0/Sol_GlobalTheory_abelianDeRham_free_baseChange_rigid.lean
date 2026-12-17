-- Prove2me | solution 1 for GlobalTheory.abelianDeRham_free_baseChange_rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:56.413407+00:00
-- url     : https://prove2.me/submissions/a09b14ff-1458-4b9a-a58b-7164b014f0ed

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatements
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_71.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamFreeBaseChangeRigid
import Theorems.hex_66.hex_48.Thm_GlobalTheory_AbelianPrim_abelianDeRham_free
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_59.hex_ba.Thm_GlobalTheory_Published_AbelianDeRham_rigid_of_free_of_crystallineDeRham
import Theorems.hex_fb.hex_42.Thm_GlobalTheory_Published_abelianDeRhamStructure_crystallineDeRham_of_hypotheses
import Theorems.hex_aa.hex_5f.Thm_GlobalTheory_SmoothLift_crystallineSmoothLift_of_relations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.AbelianHodgeDeRham →
    GlobalTheory.Published.AbelianDeRham.Free ∧ GlobalTheory.Published.AbelianDeRham.BaseChange ∧
      GlobalTheory.Published.AbelianDeRham.Rigid := by
  intro hH
  obtain ⟨⟨hfree, -, hbc⟩, hcrys⟩ :=
    GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses
      GlobalTheory.SmoothLift.crystallineSmoothLift_of_relations hH
  have hF : GlobalTheory.Published.AbelianDeRham.Free := GlobalTheory.AbelianPrim.abelianDeRham_free hfree
  exact ⟨hF, hbc, GlobalTheory.Published.AbelianDeRham.rigid_of_free_of_crystallineDeRham hF hcrys⟩
end GlobalTheory
