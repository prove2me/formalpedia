-- Prove2me | solution 1 for UpperTheory.TNZ.step_parabKO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:52:49.382834+00:00
-- url     : https://prove2.me/submissions/6bbe49dc-9dec-4b53-b6aa-e33455fe06a7

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_d4.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ParabolicMaximalCompact
import Theorems.hex_1f.hex_2e.Thm_UpperTheory_TNZ_ParabolicMaximalCompact_leviProj_mem_KO
import Theorems.hex_42.hex_77.Thm_GlobalTheory_LocGL_deltaHalf_of_mem_leviK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
namespace UpperTheory.TNZ
theorem _root_.solution : ParabolicInductionKernel := by
  intro k _ _ _ _ s n d hd p hp
  have h := fun a => ParabolicMaximalCompact.leviProj_mem_KO d hd p hp a
  exact ⟨h, deltaHalf_of_mem_leviK ((Subgroup.mem_pi _).2 fun a _ => h a)⟩
end UpperTheory.TNZ
