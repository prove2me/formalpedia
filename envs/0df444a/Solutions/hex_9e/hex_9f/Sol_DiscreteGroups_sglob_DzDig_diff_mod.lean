-- Prove2me | solution 1 for DiscreteGroups.sglob.DzDig.diff_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:50.62412+00:00
-- url     : https://prove2.me/submissions/b52fdacd-e988-40d2-b0ea-f1fd47665f40

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset
namespace DiscreteGroups.sglob.DzDig
theorem _root_.solution {N a b u : ℕ} (hN : 0 < N) (hle : u * b % N ≤ u * a % N) :
    u * (a % N + (N - b % N)) % N = u * a % N - u * b % N := by
  have hb := Nat.mod_lt b hN
  have h1 : u * (a % N + (N - b % N)) + u * (b % N) = u * (a % N) + N * u := by
    have h0 : a % N + (N - b % N) + b % N = a % N + N := by omega
    calc u * (a % N + (N - b % N)) + u * (b % N) = u * (a % N + (N - b % N) + b % N) := by ring
      _ = u * (a % N + N) := by rw [h0]
      _ = u * (a % N) + N * u := by ring
  have h3 : (u * (a % N + (N - b % N)) + u * (b % N)) % N = u * a % N := by
    rw [h1, Nat.add_mul_mod_self_left, Nat.mul_mod_mod]
  rw [Nat.add_mod, Nat.mul_mod_mod] at h3
  have hr := Nat.mod_lt (u * (a % N + (N - b % N))) hN
  have hx := Nat.mod_lt (u * a) hN
  rcases Nat.lt_or_ge (u * (a % N + (N - b % N)) % N + u * b % N) N with h | h
  · rw [Nat.mod_eq_of_lt h] at h3; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h3; omega
end DiscreteGroups.sglob.DzDig
