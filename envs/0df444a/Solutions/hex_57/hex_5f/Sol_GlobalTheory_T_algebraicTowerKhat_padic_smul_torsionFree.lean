-- Prove2me | solution 1 for GlobalTheory.T.algebraicTowerKhat_padic_smul_torsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:59:13.007075+00:00
-- url     : https://prove2.me/submissions/63304104-b32c-4cf3-a5c0-d1ed8de5df05

import Mathlib
import Definitions.hex_0b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTowerKhatPadicSmulTorsionFree
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_1a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTowerKhatPadicSmulTorsionFreeStatement
import Theorems.hex_9a.hex_95.Thm_GlobalTheory_KZ_H3_khat_torsionFree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], [IsAlgClosed Ω] → ∀ (c : ℤ_[l]) (x : X.Khat l), c ≠ 0 → c • x = 0 → x = 0 := by
  first | exact @GlobalTheory.KZ.H3.khat_torsionFree | exact GlobalTheory.KZ.H3.khat_torsionFree | (intros; apply GlobalTheory.KZ.H3.khat_torsionFree <;> assumption)
end _root_.GlobalTheory.T
