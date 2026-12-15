-- Prove2me | solution 1 for LangtonsAnt.three_black_cells_t
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:39:34.028036+00:00
-- url     : https://prove2.me/submissions/5205b610-c312-49c7-a9e1-950767cce935

import Definitions.hex_4b.hex_51.Def_LangtonsAnt_ThreeCellsBig
import Theorems.hex_6c.hex_83.Thm_LangtonsAnt_B1W_sound
import Theorems.hex_c2.hex_c1.Thm_LangtonsAnt_B1_sound
import Theorems.hex_b0.hex_2b.Thm_LangtonsAnt_Big_fastNear_sound
import Theorems.hex_63.hex_01.Thm_LangtonsAnt_checkNear3W_sound
import Theorems.hex_44.hex_db.Thm_LangtonsAnt_checkNear3_sound
import Theorems.hex_44.hex_ce.Thm_LangtonsAnt_closeBox_sound
import Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
import Theorems.hex_ee.hex_17.Thm_LangtonsAnt_closed_blank_g
import Theorems.hex_67.hex_8d.Thm_LangtonsAnt_good_of_closed
import Theorems.hex_59.hex_53.Thm_LangtonsAnt_leafWith_sound
import Theorems.hex_05.hex_0c.Thm_LangtonsAnt_leaf_sound_of
import Theorems.hex_a3.hex_db.Thm_LangtonsAnt_lineSound_accSet
import Theorems.hex_d7.hex_a3.Thm_LangtonsAnt_lineSound_okQ
import Theorems.hex_cb.hex_cc.Thm_LangtonsAnt_onHighway_of_chains
import Theorems.hex_18.hex_5b.Thm_LangtonsAnt_scratch_sound
import Theorems.hex_3f.hex_af.Thm_LangtonsAnt_single3B_sound

/-
The checks behind the far first cells, with the window of 1024 by 1024 cells.

`B1s` (`LineSet.lean`) closes a box of states with two cells with the window of 512 by 512 cells
for the single states of its trees and for the walks along the runs of its states with two cells.
`B1t` is the same function with the search `single3B` for a single state of a tree of three
cells, which tries the larger window before it takes the way of the hash set, and with the walk
`Big.fastNear`, which has the larger window.

* `B0V single ok`, `S1V near single ok`, `B1V near single ok` are the functions `B0`, `S1`, `B1` of
  `ThreeCells.lean` with a search `single` for the single states of the trees of three cells, a
  walk `near` over the near third cells, and a check `ok` of lines; they are sound if these three
  are.
* `closed_blank_g` is `closed_blank` with what the checks establish in the place of the checks.
* `three_black_cells_t`: the theorem `three_black_cells`, with, for every box of states with two
  cells behind the far first cells, `true` from `B1`, from `B1q`, from `B1s (accSet L)` or from
  `B1t (accSet L)`.

The files of the functions `checkNear3`, `B1`, `B1q`, `B1s` are not changed: the values that a
compiled program has computed for them are values of the functions of this theorem.
-/

namespace LangtonsAnt

theorem singleSound_single3B : SingleSound single3B := fun _ _ h => single3B_sound h

/-! ### The levels -/

theorem B0V_sound {single : Nat → List Cell → Bool} {ok : Line → Bool} (hs : SingleSound single)
    (hok : LineSound ok) (oracle : Box → List Int) : BoxSound 0 (B0V single ok oracle) :=
  fun _ h ν _ _ => closeBox_sound (Q := Good) (fun f ζ h' => hs f ζ h')
    (fun _ _ _ _ hfit hl ν => leaf_sound_of hok hfit hl ν) h ν

theorem S1V_sound {near : List Cell → Nat → CSt → Std.HashSet Cell → Bool} {single : Nat → List Cell → Bool}
    {ok : Line → Bool} (hn : ∀ ζ, NearSound 0 ζ (near ζ)) (hs : SingleSound single) (hok : LineSound ok)
    (oracle : Box → List Int) : StateSound 1 (S1V near single ok oracle) :=
  closeStateW_sound hn (B0V_sound hs hok oracle)

theorem B1V_sound {near : List Cell → Nat → CSt → Std.HashSet Cell → Bool} {single : Nat → List Cell → Bool}
    {ok : Line → Bool} (hn : ∀ ζ, NearSound 0 ζ (near ζ)) (hs : SingleSound single) (hok : LineSound ok)
    (oracle : Box → List Int) : BoxSound 1 (B1V near single ok oracle) := by
  intro B h ν t hfirst
  exact closeBox_sound (Q := fun ζ => ∀ t, FirstAt ζ t → Closed 1 ζ (t + 1))
    (fun _ _ hs' => scratch_sound (S1V_sound hn hs hok oracle) hs')
    (fun _ _ _ _ hfit hl ν => leafWith_sound (B0V_sound hs hok oracle) hfit hl ν) h ν t hfirst

theorem B1t_sound (L : List Line) (oracle : Box → List Int) : BoxSound 1 (B1t (accSet L) oracle) :=
  B1V_sound Big.fastNear_sound singleSound_single3B (lineSound_accSet L) oracle

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ oracle, checkNear3 oracle t = true ∨ checkNear3q oracle t = true)
    (hF : ∀ j, j < P → farSeen j = true ∨ ∃ g kids, farKids j g = some kids ∧
      ∀ K, K ∈ kids → ∃ oracle, B1 oracle K = true ∨ B1q oracle K = true ∨
        (∃ L, B1s (accSet L) oracle K = true) ∨ ∃ L, B1t (accSet L) oracle K = true)
    (σ : State) (h : AtMostBlack 3 σ) : OnHighway σ := by
  refine onHighway_of_chains 3 (good_of_closed 3 (closed_blank_g hB (fun t ht hfirst => ?_) (fun j hj => ?_))) σ h
  · obtain ⟨oracle, h1 | h1⟩ := hN t ht
    · exact checkNear3_sound h1 hfirst
    · exact checkNear3W_sound lineSound_okQ h1 hfirst
  · rcases hF j hj with hs | ⟨g, kids, hk, hall⟩
    · exact Or.inl hs
    · refine Or.inr ⟨g, kids, hk, fun K hK => ?_⟩
      obtain ⟨oracle, h1 | h1 | ⟨L, h1⟩ | ⟨L, h1⟩⟩ := hall K hK
      · exact B1_sound oracle K h1
      · exact B1W_sound lineSound_okQ oracle K h1
      · exact B1W_sound (lineSound_accSet L) oracle K h1
      · exact B1t_sound L oracle K h1
