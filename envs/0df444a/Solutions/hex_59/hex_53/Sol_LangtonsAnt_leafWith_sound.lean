-- Prove2me | solution 1 for LangtonsAnt.leafWith_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:21.646075+00:00
-- url     : https://prove2.me/submissions/c8f3b678-20a4-4a85-9baa-42d56dd867ce

import Definitions.hex_e8.hex_b9.Def_LangtonsAnt_ThreeCells
import Theorems.hex_9c.hex_66.Thm_LangtonsAnt_leafKids_sound

open LangtonsAnt in
theorem solution {r : Nat} {g : Box → Bool} (hg : BoxSound r g) {k : Nat} {B : Box} {l : Line}
    {us : List Use} (hfit : leafFits k B l us = true) (h : leafWith g k B l us = true) :
    ∀ ν t, FirstAt (boxAt B ν) t → Closed (r + 1) (boxAt B ν) (t + 1) := by
  unfold leafWith at h
  cases hk : leafKids k B l us with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some kids =>
    rw [hk] at h
    exact leafKids_sound hfit hk (fun K hK => hg K (List.all_eq_true.mp h K hK))
