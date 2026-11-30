-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.top_ne_three_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:15:24.410596+00:00
-- url     : https://prove2.me/submissions/46a9c610-c336-4395-af82-73878725c004

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (τ : ℕ) : (⊤ : ℕ∞) ≠ 3 * (τ : ℕ∞) := by
  have : (3 : ℕ∞) * (τ : ℕ∞) = ((3 * τ : ℕ) : ℕ∞) := by push_cast; rfl
  rw [this]; exact (ENat.natCast_ne_top _).symm
end GroundTheory.Arith.Abelian
