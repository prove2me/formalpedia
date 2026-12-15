-- Prove2me | solution 1 for LangtonsAnt.Block.OkQ.all_ps
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:27.508745+00:00
-- url     : https://prove2.me/submissions/90f2a110-3833-40cd-bf72-d78b1fa46367

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList

section
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem solution {p : Cell → Bool} (h : b.ps.all p = true) : ∀ i, i < q → p (run i τ).pos = true := by
  intro i hi
  rw [List.all_eq_true] at h
  exact h _ (by rw [hb.ps]; exact mem_posList q τ i hi)

end
