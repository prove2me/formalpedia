-- Prove2me | solution 1 for LangtonsAnt.Side.safe
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:58.224566+00:00
-- url     : https://prove2.me/submissions/a7b04bc5-de4b-4ab7-9455-74f20e6ebda4

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_38.hex_10.Thm_LangtonsAnt_nsmul_keeps

open LangtonsAnt in
theorem solution {LB : Leveling} {b : Int} {u : Cell} {P : Nat} {X : State} (h : Side LB b u P X)
    {J : Nat} {Y : State}
    (hpos : ∀ k, k ≤ J → ∃ i j, i ≤ P ∧ (run k Y).pos = (run i X).pos + Cell.nsmul j u) :
    Safe LB b J Y := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have key : ∀ k, k ≤ J → LB.lev (run k Y).pos < b - 4 := by
      intro k hk
      obtain ⟨i, j, hi, e⟩ := hpos k hk
      rw [e]
      exact nsmul_keeps (f := fun p => LB.lev p < b - 4) h2 j _ (h1 i hi)
    exact ⟨fun k hk => key k (by omega), by have := key J (Nat.le_refl J); omega⟩
  · right
    intro k hk
    obtain ⟨i, j, hi, e⟩ := hpos k hk
    rw [e]
    exact nsmul_keeps (f := fun p => b ≤ LB.lev p) h2 j _ (h1 i hi)
