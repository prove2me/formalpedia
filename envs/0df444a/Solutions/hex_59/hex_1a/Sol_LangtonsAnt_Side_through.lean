-- Prove2me | solution 1 for LangtonsAnt.Side.through
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:20.882124+00:00
-- url     : https://prove2.me/submissions/6c0618e7-7d17-415c-bea8-00bb86e6f8fc

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
import Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
import Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos

open LangtonsAnt in
theorem solution {LB : Leveling} {b : Int} {u : Cell} {P : Nat} {τ : State} {Cs : List Layer}
    (h : Side LB b u P τ) (ht : All (Transp LB (b - 4) b) Cs)
    (hrun : ∀ i, i ≤ P → run i (stack Cs τ) = stack Cs (run i τ)) :
    Side LB b u P (stack Cs τ) := by
  have hpos : ∀ i, i ≤ P → (run i (stack Cs τ)).pos = mvs Cs (run i τ).pos :=
    fun i hi => by rw [hrun i hi, stack_pos]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨fun i hi => ?_, h2⟩
    rw [hpos i hi]
    exact mvs_lt ht (Int.le_refl _) (by omega) _ (h1 i hi)
  · right
    refine ⟨fun i hi => ?_, h2⟩
    rw [hpos i hi]
    exact mvs_ge ht (by omega) (Int.le_refl _) _ (h1 i hi)
