-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertSurjTwo.inst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:21:19.883366+00:00
-- url     : https://prove2.me/submissions/f4753ace-7b3a-4d6e-80fe-3198e3183d24

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniverses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertSurjTwo
universe a b
variable {C' : Type b} [Category.{0} C']
namespace GlobalTheory.CxCoh.VertSurjTwo
theorem _root_.solution : VertHas.{1,1} (fun m ↦ Function.Surjective m.h2) ∧
    VertHas.{1,0} (fun m ↦ Function.Surjective m.h2) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h2) :=
  ⟨main, main, main⟩
end GlobalTheory.CxCoh.VertSurjTwo
