-- Prove2me | solution 1 for LangtonsAnt.HighwayCert.agree
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:54.858003+00:00
-- url     : https://prove2.me/submissions/bd0d24b7-d0cd-476f-b354-56675e4dc230

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run

open LangtonsAnt in
theorem solution {Q : Nat} {w : Cell} {R : Cell → Prop} {τ τ' : State} (c : HighwayCert Q w R τ)
    (h : Agree R τ τ') : HighwayCert Q w R τ' := by
  have copy : ∀ n, n ≤ Q → Agree R (run n τ) (run n τ') :=
    fun n hn => h.run n (fun j hj => c.path j (by omega))
  have hQ' := copy Q (Nat.le_refl Q)
  refine ⟨c.closed, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [← (copy j (by omega)).pos]
    exact c.path j hj
  · rw [← hQ'.dir, c.dir, h.dir]
  · rw [← hQ'.pos, c.pos, h.pos]
  · intro z hz
    rw [← hQ'.col (z + w) (c.closed z hz), c.col z hz, h.col z hz]
