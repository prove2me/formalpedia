-- Prove2me | solution 1 for GlobalTheory.KZ.GalCont.adjoin_le_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:32.777548+00:00
-- url     : https://prove2.me/submissions/6b5a588c-78ee-44e8-89a6-af81a801b966

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Theorems.hex_e9.hex_7d.Thm_GlobalTheory_KZ_GalCont_gal_j

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.GalCont
theorem _root_.solution (X : Tower Ω ε) : IntermediateField.adjoin Ω {X.jK} ≤ fixField X := by
  rw [IntermediateField.adjoin_simple_le_iff]
  exact ⟨∅, fun s _ => gal_j X s⟩
end GlobalTheory.KZ.GalCont
