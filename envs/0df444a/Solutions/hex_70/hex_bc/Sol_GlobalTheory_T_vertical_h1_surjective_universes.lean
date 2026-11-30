-- Prove2me | solution 1 for GlobalTheory.T.vertical_h1_surjective_universes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:11:47.934251+00:00
-- url     : https://prove2.me/submissions/b0f73640-ea6d-477b-a729-0bc3e789a185

import Mathlib
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniverses
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniversesStatement
import Theorems.hex_9a.hex_c0.Thm_GlobalTheory_CxCoh_VertSurj_instances


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : VertHas.{1,1} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{1,0} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h1) := by
  first | exact @GlobalTheory.CxCoh.VertSurj.instances | exact GlobalTheory.CxCoh.VertSurj.instances | (intros; apply GlobalTheory.CxCoh.VertSurj.instances <;> assumption)
end _root_.GlobalTheory.T
