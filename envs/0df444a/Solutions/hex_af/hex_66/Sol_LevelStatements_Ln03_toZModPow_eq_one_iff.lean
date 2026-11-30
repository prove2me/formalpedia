-- Prove2me | solution 1 for LevelStatements.Ln03.toZModPow_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:23.684814+00:00
-- url     : https://prove2.me/submissions/aabd5b43-2fb7-4dee-b017-60b97c9b3b62

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_91.hex_b8.Thm_LevelStatements_Ln03_pow_dvd_iff_le_valuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace LevelStatements.Ln03
theorem _root_.solution (k : ℕ) (x : ℤ_[l]) (hx : x - 1 ≠ 0) :
    PadicInt.toZModPow k x = 1 ↔ k ≤ (x - 1).valuation := by
  have h1 : PadicInt.toZModPow k x = 1 ↔ PadicInt.toZModPow k (x - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
  rw [h1, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    pow_dvd_iff_le_valuation _ hx]
end LevelStatements.Ln03
