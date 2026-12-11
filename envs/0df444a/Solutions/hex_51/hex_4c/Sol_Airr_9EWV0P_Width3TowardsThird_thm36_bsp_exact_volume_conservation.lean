-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm36_bsp_exact_volume_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:32:04.587766+00:00
-- url     : https://prove2.me/submissions/3c91601a-348f-4e24-a040-d35a8beec192

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution {d : Nat} :
    ∀ (t : BSPTree d) (D : Nat), bspDepth t ≤ D → bspVolScaled D t = 2 ^ D := by
  intro t
  induction t with
  | leaf _ =>
    intro D _
    simp [bspVolScaled]
  | split _ l r ihl ihr =>
    intro D hD
    cases D with
    | zero =>
      simp [bspDepth] at hD
    | succ k =>
      simp only [bspVolScaled]
      have hdl : bspDepth l ≤ k := by
        simp only [bspDepth] at hD; omega
      have hdr : bspDepth r ≤ k := by
        simp only [bspDepth] at hD; omega
      rw [ihl k hdl, ihr k hdr]
      rw [Nat.pow_succ, Nat.mul_two]
