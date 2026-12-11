-- Prove2me | solution 2 for HeisenbergSU3Chasms.commuting_two_state_cross_term_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:07:10.226965+00:00
-- url     : https://prove2.me/submissions/fe4c1465-f37c-43c1-9de3-828a9ad6096d

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_30.hex_8d.Thm_HeisenbergSU3Chasms_sumN_add
import Theorems.hex_ac.hex_76.Thm_HeisenbergSU3Chasms_sumN_mul_left
import Theorems.hex_85.hex_19.Thm_HeisenbergSU3Chasms_sumN_nonneg
import Theorems.hex_59.hex_3b.Thm_HeisenbergSU3Chasms_sumN_reverse

open HeisenbergSU3Chasms

theorem solution (m : Nat) (N0 : Rat) (N_shift Re_inner : Nat → Rat)
    (hdiff : ∀ c, c < m → 0 ≤ N_shift c + N0 - 2 * Re_inner c) :
    let lhs := sumN m (fun c => (N_shift (m - 1 - c) - N0) / 4 - (Re_inner c - N0) / 2)
    let rhs := sumN m (fun c => (N_shift c + N0 - 2 * Re_inner c) / 4)
    lhs = rhs ∧ 0 ≤ lhs := by
  intro lhs rhs
  have heq : lhs = rhs := by
    dsimp only [lhs, rhs]
    have hsplitL : sumN m (fun c => (N_shift (m - 1 - c) - N0) / 4 - (Re_inner c - N0) / 2) =
        (1 / 4 : Rat) * sumN m (fun c => N_shift (m - 1 - c)) +
        (1 / 4 : Rat) * sumN m (fun _ => N0) +
        (-1 / 2 : Rat) * sumN m Re_inner := by
      have hexp : (fun c => (N_shift (m - 1 - c) - N0) / 4 - (Re_inner c - N0) / 2) =
          (fun c => ((1 / 4 : Rat) * N_shift (m - 1 - c) + (1 / 4 : Rat) * N0) + (-1 / 2 : Rat) * Re_inner c) := by
        funext c; grind
      rw [hexp, sumN_add, sumN_add, sumN_mul_left, sumN_mul_left, sumN_mul_left]
    have hsplitR : sumN m (fun c => (N_shift c + N0 - 2 * Re_inner c) / 4) =
        (1 / 4 : Rat) * sumN m N_shift +
        (1 / 4 : Rat) * sumN m (fun _ => N0) +
        (-1 / 2 : Rat) * sumN m Re_inner := by
      have hexp : (fun c => (N_shift c + N0 - 2 * Re_inner c) / 4) =
          (fun c => ((1 / 4 : Rat) * N_shift c + (1 / 4 : Rat) * N0) + (-1 / 2 : Rat) * Re_inner c) := by
        funext c; grind
      rw [hexp, sumN_add, sumN_add, sumN_mul_left, sumN_mul_left, sumN_mul_left]
    rw [hsplitL, hsplitR, sumN_reverse m N_shift]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact sumN_nonneg m _ (fun c hc => by have h := hdiff c hc; grind)
