-- Prove2me | solution 1 for O3.stage9Kappa_eq_next_mul_one_sub_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:29.42481+00:00
-- url     : https://prove2.me/submissions/12928614-3e3b-4bf4-8cda-feba147e4901

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_2e.hex_bb.Thm_O3_stage9Theta_ne_zero
import Theorems.hex_dc.hex_93.Thm_O3_stage9Delta_eq_kappa_div_theta

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hin : i < n) :
    stage9Kappa n i =
      stage9Kappa n (i + 1) * (1 - 1 / stage9Theta n i) := by
  have hd := stage9Delta_eq_kappa_div_theta hin
  unfold stage9Delta at hd
  have ht := stage9Theta_ne_zero n i
  field_simp [ht] at hd ⊢
  nlinarith
end O3
