-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.weighted_threshold_exceeds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:38.411001+00:00
-- url     : https://prove2.me/submissions/d09e3c98-55df-4199-a73e-e6ac8497d372

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (d F : ℕ) (hn : 0 < G.vertices.card) (hd : 0 < d)
    (hF : 2 * G.vertices.card ≤ 3 * F) (hm : 128 * F ≤ G.arcs.length) :
    -- the weighted threshold ⌈(m + n) d / n⌉ exceeds 85 d because m ≥ 128 F and F ≥ 2n/3 ...
    85 * d < separatorThreshold G d ∧
    -- ... so a branch of indegree-plus-one mass (c + 2) b + c, with c = 64 and b = d - 1,
    -- which is below 67 d, stays below the threshold
    (64 + 2) * (d - 1) + 64 < 67 * d ∧ (64 + 2) * (d - 1) + 64 < separatorThreshold G d := by
  set n := G.vertices.card with hnn
  set t := separatorThreshold G d with ht
  have hM : G.size = n + G.arcs.length := rfl
  have hceil : G.size * d ≤ n * t := by
    have h1 := Nat.div_add_mod (G.size * d + n - 1) n
    have h2 := Nat.mod_lt (G.size * d + n - 1) hn
    have h3 : t = (G.size * d + n - 1) / n := by rw [ht]; unfold separatorThreshold; rfl
    rw [h3]; omega
  have hM3 : 259 * n ≤ 3 * G.size := by omega
  have h85 : 85 * d < t := by
    by_contra hc
    push_neg at hc
    have e1 : 3 * (G.size * d) ≤ 3 * (n * t) := Nat.mul_le_mul_left 3 hceil
    have e2 : 259 * n * d ≤ 3 * G.size * d := Nat.mul_le_mul_right d hM3
    have e3 : n * t ≤ n * (85 * d) := Nat.mul_le_mul_left n hc
    nlinarith
  refine ⟨h85, by omega, by omega⟩
