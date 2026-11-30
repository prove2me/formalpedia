-- Prove2me | solution 1 for GlobalTheory.CartanDiagSigns.sign_split_symm_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:17:29.876314+00:00
-- url     : https://prove2.me/submissions/36c2e1e9-fc06-4d48-a685-46b54cfc06fe

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CartanDiagSigns
open Formalism.BasicNotions.Examples₂.CD
namespace GlobalTheory.CartanDiagSigns
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (a : {i // ε i = true}) :
    (e0 ε).symm a.1 = Sum.inl (Fintype.equivFin {i // ε i = true} a) := by
  refine (Equiv.symm_apply_eq (e0 ε)).mpr ?_
  show a.1 = (Equiv.sumCompl fun i => ε i = true)
    (Sum.inl ((Fintype.equivFin {i // ε i = true}).symm (Fintype.equivFin {i // ε i = true} a)))
  rw [Equiv.symm_apply_apply]
  rfl
end GlobalTheory.CartanDiagSigns
