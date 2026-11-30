-- Prove2me | solution 1 for GlobalTheory.T.exists_mem_good_of_closedImmersions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:56.898963+00:00
-- url     : https://prove2.me/submissions/ff7b4b32-b378-4ae7-9ee8-10e23cca2c8c

import Mathlib
import Definitions.hex_66.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMem
import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_85.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMemStatement
import Theorems.hex_79.hex_fa.Thm_GlobalTheory_FerrandPush_exists_good_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Y₀ Y₁ Y₂ : Scheme.{0}} (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂) [IsClosedImmersion i₁] [Surjective i₁] [IsClosedImmersion i₂] [Surjective i₂] (x : Y₀), ∃ U ∈ GlobalTheory.FerrandPush.good i₁ i₂, x ∈ U := by
  first | exact @GlobalTheory.FerrandPush.exists_good_mem | exact GlobalTheory.FerrandPush.exists_good_mem | (intros; apply GlobalTheory.FerrandPush.exists_good_mem <;> assumption)
end _root_.GlobalTheory.T
