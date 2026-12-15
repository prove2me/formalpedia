-- Prove2me | solution 1 for LangtonsAnt.highway_seed
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:18.917034+00:00
-- url     : https://prove2.me/submissions/b9ee4d76-228b-4844-b1fe-89a3aee40807

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_33.hex_15.Thm_LangtonsAnt_highway_lemma

open LangtonsAnt in
theorem solution (s s' : State) (P : Nat) (v : Cell) (R : Cell → Prop)
    (hP : 0 < P)
    (hR : ∀ z, R z → R (z + v))
    (hpath : ∀ j, j < P → R (run j s).pos)
    (hdir : (run P s).dir = s.dir)
    (hpos : (run P s).pos = s.pos + v)
    (hcol : ∀ z, R z → (run P s).col (z + v) = s.col z)
    (h : Agree R s s') :
    ∀ n, (run (n + P) s').pos = (run n s').pos + v := by
  have copy : ∀ n, n ≤ P → Agree R (run n s) (run n s') :=
    fun n hn => h.run n (fun j hj => hpath j (by omega))
  have hP' := copy P (Nat.le_refl P)
  apply highway_lemma s' P v R hP hR
  · intro j hj
    rw [← (copy j (by omega)).pos]
    exact hpath j hj
  · rw [← hP'.dir, hdir, h.dir]
  · rw [← hP'.pos, hpos, h.pos]
  · intro z hz
    rw [← hP'.col (z + v) (hR z hz), hcol z hz, h.col z hz]
