-- Prove2me | solution 1 for GlobalTheory.abelianDeRham_of_crystallineSmoothLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:05:34.200666+00:00
-- url     : https://prove2.me/submissions/a82c0765-affb-4313-9ed2-92f4e3ad9c8f

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverOneEqZero
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
import Definitions.hex_af.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatementsStatement
import Definitions.hex_dd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDualStatement
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamOfHyp
import Theorems.hex_66.hex_48.Thm_GlobalTheory_AbelianPrim_abelianDeRham_free
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_59.hex_ba.Thm_GlobalTheory_Published_AbelianDeRham_rigid_of_free_of_crystallineDeRham
import Theorems.hex_0f.hex_45.Thm_GlobalTheory_T_abelianDeRham_poincareDuality_of_cube_dual
import Theorems.hex_c9.hex_32.Thm_GlobalTheory_T_crystallineDeRham_abelianStructure_of_statements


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
theorem _root_.solution : GlobalTheory.Published.CrystallineSmoothLift →
    GlobalTheory.Published.AbelianHodgeDeRham → GlobalTheory.Published.CubeTheorem → GlobalTheory.Published.DualAbelianScheme →
    GlobalTheory.Published.PoincareDeRhamDuality → GlobalTheory.Published.AbelianDeRham := by
  intro hL hH hC hD hP
  obtain ⟨⟨hfree, hhodge, hbc⟩, hcrys⟩ := GlobalTheory.T.crystallineDeRham_abelianStructure_of_statements hL hH
  have hF : GlobalTheory.Published.AbelianDeRham.Free := GlobalTheory.AbelianPrim.abelianDeRham_free hfree
  exact ⟨hF, hhodge, hbc,
    GlobalTheory.Published.AbelianDeRham.rigid_of_free_of_crystallineDeRham hF hcrys,
    GlobalTheory.T.abelianDeRham_poincareDuality_of_cube_dual hC hD hP hF⟩
end GlobalTheory
