-- Prove2me | solution 1 for LangtonsAnt.checkNear3W_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:39:07.726562+00:00
-- url     : https://prove2.me/submissions/72f5358b-4322-4f48-8d6c-0ebff0968fa7

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
import Theorems.hex_6c.hex_83.Thm_LangtonsAnt_B1W_sound
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_44.hex_ce.Thm_LangtonsAnt_closeBox_sound
import Theorems.hex_a5.hex_50.Thm_LangtonsAnt_closeStateW_sound
import Theorems.hex_16.hex_25.Thm_LangtonsAnt_closeState_sound
import Theorems.hex_a8.hex_cf.Thm_LangtonsAnt_crunFast_blank_pos
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_5e.hex_74.Thm_LangtonsAnt_fastNear_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_05.hex_0c.Thm_LangtonsAnt_leaf_sound_of
import Theorems.hex_20.hex_8c.Thm_LangtonsAnt_nearSeen_first
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons
import Theorems.hex_00.hex_07.Thm_LangtonsAnt_single3_sound
import Theorems.hex_50.hex_cf.Thm_LangtonsAnt_snap_run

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

theorem S2W_sound {ok : Line → Bool} (hok : LineSound ok) (oracle : Box → List Int) :
    StateSound 2 (S2W ok oracle) :=
  closeState_sound (S1W_sound hok oracle) (B1W_sound hok oracle)

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ok : Line → Bool} (hok : LineSound ok) {oracle : Box → List Int} {t : Nat}
    (h : checkNear3W ok oracle t = true) (hfirst : ∀ s, s < t → bpos s ≠ bpos t) :
    Closed 2 [bpos t] (t + 1) := by
  unfold checkNear3W at h
  rw [nearSeen_first hfirst, Bool.false_or, crunFast_blank_pos] at h
  have hc : (crunFast t (initC [])).abs = run t (ofCells []) := by rw [abs_crunFast, initC_abs]
  refine S2W_sound hok oracle _ _ _ t h (snap_run hfirst hc) (fun x hx => ?_)
  rw [Std.HashSet.contains_ofList, crun_snd, initC_abs] at hx
  obtain ⟨j, hj, e⟩ := exists_of_mem_posList t _ x (List.contains_iff_mem.mp hx)
  exact ⟨j, hj, by rw [pos_cons hfirst j (by omega)]; exact e⟩
