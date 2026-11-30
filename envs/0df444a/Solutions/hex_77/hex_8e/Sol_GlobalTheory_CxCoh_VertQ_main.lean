-- Prove2me | solution 1 for GlobalTheory.CxCoh.VertQ.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:40:50.260192+00:00
-- url     : https://prove2.me/submissions/4d326fe9-3a64-4fab-b11d-2aa2206566e8

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses
import Theorems.hex_b0.hex_8f.Thm_GlobalTheory_CxCoh_VertQ_vertical_h0_injective
import Theorems.hex_83.hex_90.Thm_GlobalTheory_CxCoh_VertQ_vertical_h0_surjective
import Theorems.hex_24.hex_62.Thm_GlobalTheory_CxCoh_VertQ_vertical_h1_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertQ
universe a b
variable {C : Type a} [Category.{0} C] {C' : Type b} [Category.{0} C']
namespace GlobalTheory.CxCoh.VertQ
theorem _root_.solution : VertHas.{a,b} (fun m ↦ Function.Bijective m.h0 ∧ Function.Injective m.h1) :=
  fun m hq => ⟨⟨vertical_h0_injective m hq, vertical_h0_surjective m hq⟩, vertical_h1_injective m hq⟩
end GlobalTheory.CxCoh.VertQ
