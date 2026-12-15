-- Prove2me | solution 1 for LangtonsAnt.GuardedT.blockT
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:21.047233+00:00
-- url     : https://prove2.me/submissions/1d5a9bdf-847e-4ab9-8112-a732f7dca0f9

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
import Theorems.hex_31.hex_fa.Thm_LangtonsAnt_GuardedT_steps_high
import Theorems.hex_7a.hex_6e.Thm_LangtonsAnt_GuardedT_steps_low
import Theorems.hex_3b.hex_c8.Thm_LangtonsAnt_applyEvsT_sound
import Theorems.hex_b0.hex_fc.Thm_LangtonsAnt_clearChk_sound

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {n : Nat} {σ : State}
    {s₀ : Int} {k : Nat} {s : Int} {m : Nat} {V : Cell → Prop} {evs : List Ev} {s' : Int} {x : Nat}
    (hg : GuardedT d.lvl P n σ s₀ k τ s m V) (he : applyEvsT d b evs s = some (s', x))
    (hc : clearChk d b.ps b.c'.pos s' = true) :
    GuardedT d.lvl P n σ s₀ (k + P) (run P τ) s' (m + x)
      (fun z => (V z ∨ (0 < x ∧ CrossCells d n τ z)) ∨
        ∃ i, i < P ∧ z = mv (decide (s' ≤ d.lev τ.pos)) n d (run i τ).pos) := by
  have hg1 := applyEvsT_sound hb evs s s' x m V he hg
  rcases clearChk_sound hb hc with hlow | hhigh
  · have hside : decide (s' ≤ d.lev τ.pos) = false := by
      have := hlow 0 (Nat.zero_le P)
      have h0 : d.lev τ.pos < s' - 4 := this
      exact decide_eq_false (by omega)
    rw [hside]
    exact hg1.steps_low P hlow
  · have hside : decide (s' ≤ d.lev τ.pos) = true := by
      have := hhigh 0 (Nat.zero_le P)
      have h0 : s' ≤ d.lev τ.pos := this
      exact decide_eq_true h0
    rw [hside]
    exact hg1.steps_high P hhigh
