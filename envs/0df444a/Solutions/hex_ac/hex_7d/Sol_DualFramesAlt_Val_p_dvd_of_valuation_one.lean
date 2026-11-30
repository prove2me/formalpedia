-- Prove2me | solution 1 for DualFramesAlt.Val.p_dvd_of_valuation_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:54.903471+00:00
-- url     : https://prove2.me/submissions/9453995c-99c1-4f76-a4e2-1584df379e62

import Mathlib
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Theorems.hex_a9.hex_5f.Thm_DualFramesAlt_Val_emult_of_valuation_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.Val
open scoped BigOperators
variable {p : ℕ} [hp : Fact p.Prime]
namespace DualFramesAlt.Val
theorem _root_.solution {x : ℤ_[p]} (hx : x ≠ 0) (h1 : x.valuation = 1) :
    (p : ℤ_[p]) ∣ x := by
  have h := emult_of_valuation_one hx h1
  by_contra hn
  rw [emultiplicity_eq_zero.mpr hn] at h
  exact zero_ne_one h
end DualFramesAlt.Val
