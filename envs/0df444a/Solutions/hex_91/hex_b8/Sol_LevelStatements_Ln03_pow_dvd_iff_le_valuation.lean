-- Prove2me | solution 1 for LevelStatements.Ln03.pow_dvd_iff_le_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:39.39063+00:00
-- url     : https://prove2.me/submissions/482230c8-9410-4795-987a-1c38a22f7fba

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation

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
theorem _root_.solution (x : ℤ_[l]) (hx : x ≠ 0) (n : ℕ) :
    (l : ℤ_[l]) ^ n ∣ x ↔ n ≤ x.valuation := by
  first
  | (rw [← Ideal.mem_span_singleton]; exact PadicInt.mem_span_pow_iff_le_valuation x hx n)
  | (rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow];
     exact PadicInt.norm_le_pow_iff_le_valuation x hx n)
end LevelStatements.Ln03
