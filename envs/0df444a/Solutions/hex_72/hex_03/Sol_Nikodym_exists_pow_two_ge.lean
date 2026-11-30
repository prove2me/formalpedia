-- Prove2me | solution 1 for Nikodym.exists_pow_two_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:34.162211+00:00
-- url     : https://prove2.me/submissions/03cb6d35-d4de-4486-aa7a-faab2228dbe0

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (3 * h : ℝ) / 2 ^ m ≤ ε / 2 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((3 * h : ℝ) / (ε / 2)) one_lt_two
  refine ⟨m, ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos _
  rw [div_le_iff₀ h2m, mul_comm (ε / 2)]
  exact (div_lt_iff₀ hε2 |>.1 hm).le
end Nikodym
