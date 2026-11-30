-- Prove2me | solution 1 for GlobalTheory.T.parabolic_double_coset_of_equal_corank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:45.881132+00:00
-- url     : https://prove2.me/submissions/b40e56db-21ac-4445-b8bc-e8bebeb34ef8

import Mathlib
import Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bf.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorankStatement
import Theorems.hex_f7.hex_1a.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (n : ℕ) (g₁ g₂ : GL (Ix n) k), iD g₁ = iD g₂ →
    ∃ (a d : GL (Fin n) k) (b : Matrix (Fin n) (Fin n) k) (x : GL (Ix n) k),
      x.1.toBlocks₁₂ = 0 ∧ g₂ = pM a d b * g₁ * x := by
  first | exact @GlobalTheory.CompanionTheory.Jp.Dbl.main | exact GlobalTheory.CompanionTheory.Jp.Dbl.main | (intros; apply GlobalTheory.CompanionTheory.Jp.Dbl.main <;> assumption)
end _root_.GlobalTheory.T
