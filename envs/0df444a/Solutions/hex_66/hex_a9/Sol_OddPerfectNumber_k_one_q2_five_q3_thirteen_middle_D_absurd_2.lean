-- Prove2me | solution 2 for OddPerfectNumber.k_one_q2_five_q3_thirteen_middle_D_absurd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:53:46.104477+00:00
-- url     : https://prove2.me/submissions/b7714bfc-588d-44a6-8241-d350ca901ba3

import Mathlib
import Theorems.hex_48.hex_82.Thm_OddPerfectNumber_k_one_q2_five_q3_thirteen_middle_D_candidates
theorem solution (D p q4 : Nat)
    (hDlow : 45 ≤ D) (hDhigh : D < 214)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hp_eq : p = 2 * D - 1)
    (hq4 : q4.Prime) (hq4gt : 19531 < q4) (hq4le : q4 ≤ 89)
    (hq4dvd : q4 ∣ D) :
    False := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
