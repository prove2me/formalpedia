-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.val_pow_pk_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:54:34.274553+00:00
-- url     : https://prove2.me/submissions/5895e3c4-0749-460a-99f4-b5724fdc23e9

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_3e.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_p_sub_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem withTop_rat_natCast_nonneg (k : ℕ) : (0 : WithTop ℚ) ≤ (k : WithTop ℚ) := by
  exact_mod_cast (Nat.cast_nonneg k : (0 : ℚ) ≤ k)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) (k : ℕ) : v (x ^ (p ^ k) - 1) = v (x - 1) + (k : WithTop ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ v (x ^ (p ^ k) - 1) := by
      rw [ih]
      exact le_trans hy (le_add_of_nonneg_right (withTop_rat_natCast_nonneg k))
    rw [pow_succ p k, pow_mul x (p ^ k) p, val_pow_p_sub_one v hp hp2 hv hk, ih,
      Nat.cast_succ, add_assoc]
end Formalism.MainNotions.UnusedSlot80.LTE
