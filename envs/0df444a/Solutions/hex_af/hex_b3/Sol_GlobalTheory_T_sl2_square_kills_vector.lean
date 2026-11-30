-- Prove2me | solution 1 for GlobalTheory.T.sl2_square_kills_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:18:37.061199+00:00
-- url     : https://prove2.me/submissions/c948e6c5-17d7-411c-bfa9-60392a035d39

import Mathlib
import Definitions.hex_7a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVector
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVectorStatement
import Theorems.hex_da.hex_11.Thm_GlobalTheory_CompanionTheory_RealCount_sl2_square_kills


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (E : Fin n → Fin n → Module.End ℂ Z), Formalism.REAL.GlRel E →
    (∀ x y (f g : Z), ⟪E x y f, g⟫_ℂ = ⟪f, E y x g⟫_ℂ) → ∀ {i j : Fin n}, i ≠ j → ∀ {a : Z}, a ≠ 0 →
    ∀ {p r : ℝ}, E i i a = (p : ℂ) • a → E j j a = (r : ℂ) • a → (∃ m : ℤ, p - r = m) → -1 ≤ p - r →
    (E i j a = 0 ∨ E j i a = 0) → ((E i j) ^ 2) a = 0 := by
  first | exact @GlobalTheory.CompanionTheory.RealCount.sl2_square_kills | exact GlobalTheory.CompanionTheory.RealCount.sl2_square_kills | (intros; apply GlobalTheory.CompanionTheory.RealCount.sl2_square_kills <;> assumption)
end _root_.GlobalTheory.T
