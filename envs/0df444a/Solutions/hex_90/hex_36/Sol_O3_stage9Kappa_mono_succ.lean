-- Prove2me | solution 1 for O3.stage9Kappa_mono_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:41.860606+00:00
-- url     : https://prove2.me/submissions/9a0b6775-4478-40f9-8759-3295b61e67cd

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_f0.hex_88.Thm_O3_stage9Theta_succ_le
import Theorems.hex_11.hex_5e.Thm_O3_stage9Kappa_of_pos
import Theorems.hex_9e.hex_7d.Thm_O3_stage9Kappa_zero_le_one

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hin : i < n) :
    stage9Kappa n i ≤ stage9Kappa n (i + 1) := by
  by_cases hi : i = 0
  · subst i
    exact stage9Kappa_zero_le_one (by omega)
  · have hip : 0 < i := Nat.pos_of_ne_zero hi
    rw [stage9Kappa_of_pos hip,
      stage9Kappa_of_pos (by omega : 0 < i + 1)]
    have ht0sq : 0 ≤ (stage9Theta n 0) ^ 2 := sq_nonneg _
    have hti := stage9Theta_pos n i
    have htis := stage9Theta_pos n (i + 1)
    have hmono := stage9Theta_succ_le hin
    have hsq : (stage9Theta n (i + 1)) ^ 2 ≤ (stage9Theta n i) ^ 2 := by
      nlinarith
    exact div_le_div_of_nonneg_left ht0sq (by positivity) (by nlinarith)
end O3
