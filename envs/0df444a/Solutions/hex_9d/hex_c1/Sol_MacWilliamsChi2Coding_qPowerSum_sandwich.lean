-- Prove2me | solution 1 for MacWilliamsChi2Coding.qPowerSum_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:40:53.998071+00:00
-- url     : https://prove2.me/submissions/d545842f-a69e-4b46-b8f9-ea21824775ef

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_32.hex_9f.Thm_MacWilliamsChi2Coding_Q_add_le_add
import Theorems.hex_21.hex_c6.Thm_MacWilliamsChi2Coding_Q_le_trans
import Theorems.hex_34.hex_f5.Thm_MacWilliamsChi2Coding_Q_mul_le_mul_of_nonneg_left
import Theorems.hex_e8.hex_5c.Thm_MacWilliamsChi2Coding_Q_ofNat_add_mul
import Theorems.hex_00.hex_3d.Thm_MacWilliamsChi2Coding_Q_pow_antitone

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (x : Q) (wlo whi : Nat) (ws : List (Nat × Nat))
    (hx0 : Q.le (Q.ofNat 0) x) (hx1 : Q.le x (Q.ofNat 1))
    (hsupp : ∀ p ∈ ws, wlo ≤ p.1 ∧ p.1 ≤ whi) :
    Q.le (Q.mul (Q.ofNat (wCountNat ws)) (Q.pow x whi)) (qPowerSum x ws) ∧
    Q.le (qPowerSum x ws) (Q.mul (Q.ofNat (wCountNat ws)) (Q.pow x wlo)) := by
  induction ws with
  | nil =>
    simp only [wCountNat, qPowerSum]
    constructor <;> (simp only [Q.le, Q.mul, Q.ofNat]; omega)
  | cons p rest ih =>
    rcases p with ⟨w, c⟩
    have hp := hsupp (w, c) (List.Mem.head _)
    have hrest := ih (fun q hq => hsupp q (List.Mem.tail _ hq))
    have hc_nn : Q.le (Q.ofNat 0) (Q.ofNat c) := by simp only [Q.le, Q.ofNat]; omega
    have hlo_term : Q.le (Q.mul (Q.ofNat c) (Q.pow x whi)) (Q.mul (Q.ofNat c) (Q.pow x w)) :=
      Q.mul_le_mul_of_nonneg_left hc_nn (Q.pow_antitone hx0 hx1 hp.2)
    have hhi_term : Q.le (Q.mul (Q.ofNat c) (Q.pow x w)) (Q.mul (Q.ofNat c) (Q.pow x wlo)) :=
      Q.mul_le_mul_of_nonneg_left hc_nn (Q.pow_antitone hx0 hx1 hp.1)
    simp only [wCountNat, qPowerSum]
    constructor
    · exact Q.le_trans (Q.ofNat_add_mul c (wCountNat rest) (Q.pow x whi)).2
        (Q.add_le_add hlo_term hrest.1)
    · exact Q.le_trans (Q.add_le_add hhi_term hrest.2)
        (Q.ofNat_add_mul c (wCountNat rest) (Q.pow x wlo)).1
