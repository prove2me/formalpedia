-- Prove2me | solution 1 for LangtonsAnt.GuardedPar.le
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:31.573513+00:00
-- url     : https://prove2.me/submissions/46c778bb-3d9e-4ca2-9166-79f44bac6d11

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P) {σ : State} {s₁ s₂ : Int} {τ : State}
    {a b : Int} {m₁ m₂ : Nat} (h : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂) : a ≤ b := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih
  | seamUp₁ _ _ hb _ _ _ => exact hb
  | seamDown₁ _ ha _ _ ih => omega
  | seamUp₂ _ hb _ _ ih => omega
  | seamDown₂ _ _ hb _ _ _ => exact hb
  | forward₁ _ hc ih =>
    have h1 := hc.lo 0 hP
    have h2 := hc.hi 0 hP
    omega
  | backward₁ _ _ hb _ => exact hb
  | forward₂ _ _ hb _ => exact hb
  | backward₂ _ hc ih =>
    have h1 := hc.lo 0 hP
    have h2 := hc.hi 0 hP
    omega
