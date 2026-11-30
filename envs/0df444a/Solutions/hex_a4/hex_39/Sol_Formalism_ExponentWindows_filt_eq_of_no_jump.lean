-- Prove2me | solution 1 for Formalism.ExponentWindows.filt_eq_of_no_jump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:47:35.887652+00:00
-- url     : https://prove2.me/submissions/c64ea10e-b0f7-49f0-9880-822de6e9d69b

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D]
namespace Formalism.ExponentWindows
theorem _root_.solution (Fil : ℤ → Submodule K D) (a c : ℤ) (hac : a ≤ c)
    (h : ∀ u, a ≤ u → u < c → Fil u = Fil (u+1)) : Fil a = Fil c := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = a + k := ⟨(c - a).toNat, by omega⟩
  clear hac
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 := ih (fun u h1 h2 => h u h1 (by omega))
    have e2 := h (a + k) (by omega) (by omega)
    rw [e1, e2]
    congr 1
    push_cast
    ring
end Formalism.ExponentWindows
