-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertSurj.instances
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:56.098612+00:00
-- url     : https://prove2.me/submissions/b2aee3bf-aa6a-4a4c-8f91-83baa0660e02

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniverses
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_CxCoh_VertSurj_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertSurj
universe a b
namespace GlobalTheory.CxCoh.VertSurj
theorem _root_.solution : VertHas.{1,1} (fun m ↦ Function.Surjective m.h1) ∧
    VertHas.{1,0} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h1) :=
  ⟨main, main, main⟩
end GlobalTheory.CxCoh.VertSurj
