-- Prove2me | solution 1 for LangtonsAnt.B1W_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:44.127338+00:00
-- url     : https://prove2.me/submissions/26d42e07-aeb9-4a36-bec4-f8cac162d313

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
import Theorems.hex_44.hex_ce.Thm_LangtonsAnt_closeBox_sound
import Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
import Theorems.hex_5e.hex_74.Thm_LangtonsAnt_fastNear_sound
import Theorems.hex_59.hex_53.Thm_LangtonsAnt_leafWith_sound
import Theorems.hex_05.hex_0c.Thm_LangtonsAnt_leaf_sound_of
import Theorems.hex_18.hex_5b.Thm_LangtonsAnt_scratch_sound
import Theorems.hex_00.hex_07.Thm_LangtonsAnt_single3_sound

/-
A faster check of a line with timed rules, and the checks of `ThreeCells.lean` with any sound
check of a line.

`Line.ok` gives a line with timed rules (a line `CERTQ` or `CERTP`: a guard with a lane) to
`listFrom`, from the block 0 on. That function makes the lists of the cells of all blocks, and for
every block it makes the lists of the black cells of the state (`mkBlock`), whether the block has
a rule or not. For a line whose certificate is at the block 2,500 this takes a second, almost all
of it for these lists of black cells. In the runs of the checks of `three_black_cells` behind the
far first cells, one box of states with two cells can ask for fifty thousand such lines.

* `prefixQ` is `prefixT` with a block without a rule run by `crun`, as `loopL` runs it for the
  lines without timed rules; `prefixQ_eq`: the two functions are equal.
* `Line.okQ` gives a line with timed rules to `listFrom` from the block of its certificate on,
  with `prefixQ` for the blocks before it. `Line.soundQ`: what it accepts, `listFrom` accepts from
  that block on, and so every member of the family of the line reaches the highway.
* `B0W ok`, `S1W ok`, `B1W ok`, `S2W ok`, `checkNear3W ok` are the functions of `ThreeCells.lean`
  with the function `ok` in the place of `Line.ok`. The functions of that file are these with
  `Line.ok` (`B1_eq`, `checkNear3_eq`, by `rfl`), and `B1q`, `checkNear3q` are these with
  `Line.okQ`.
* `three_black_cells_w`: the theorem `three_black_cells` with, for every check, any function `ok`
  that is sound for lines. `three_black_cells_q`: for every time and every box, the check of
  `ThreeCells.lean` or the check with `Line.okQ` returns `true`.

`ThreeCells.lean` is not changed: the values of its functions that a compiled program has
computed are values of the functions of this theorem as well.
-/

namespace LangtonsAnt

/-! ### The blocks before the certificate, without the lists of black cells -/

/-! ### Lines -/

/-! ### The levels, with a check of lines -/

theorem B0W_sound {ok : Line → Bool} (hok : LineSound ok) (oracle : Box → List Int) :
    BoxSound 0 (B0W ok oracle) :=
  fun _ h ν _ _ => closeBox_sound (Q := Good) (fun _ _ hs => single3_sound hs)
    (fun _ _ _ _ hfit hl ν => leaf_sound_of hok hfit hl ν) h ν

theorem S1W_sound {ok : Line → Bool} (hok : LineSound ok) (oracle : Box → List Int) :
    StateSound 1 (S1W ok oracle) :=
  closeStateW_sound fastNear_sound (B0W_sound hok oracle)

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ok : Line → Bool} (hok : LineSound ok) (oracle : Box → List Int) :
    BoxSound 1 (B1W ok oracle) := by
  intro B h ν t hfirst
  exact closeBox_sound (Q := fun ζ => ∀ t, FirstAt ζ t → Closed 1 ζ (t + 1))
    (fun _ _ hs => scratch_sound (S1W_sound hok oracle) hs)
    (fun _ _ _ _ hfit hl ν => leafWith_sound (B0W_sound hok oracle) hfit hl ν) h ν t hfirst
