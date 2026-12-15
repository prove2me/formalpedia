-- Prove2me | solution 1 for LangtonsAnt.threeBlackCells_of_tasks
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:39:08.212779+00:00
-- url     : https://prove2.me/submissions/efe1f24e-2e51-438f-9997-8577d4ae8ea3

import Definitions.hex_23.hex_50.Def_LangtonsAnt_Certificates
import Theorems.hex_ee.hex_17.Thm_LangtonsAnt_closed_blank_g
import Theorems.hex_67.hex_8d.Thm_LangtonsAnt_good_of_closed
import Theorems.hex_cb.hex_cc.Thm_LangtonsAnt_onHighway_of_chains

/-
The checks of the theorem for three black cells, as functions of a text.

`closed_blank_g` (`ThreeCellsBig.lean`) asks, for every time `t < 104 · 141` and for every residue
`j < 104`, for a statement that a check establishes with the help of an oracle (a tree for every
box that comes up) and of a list of lines. Here the oracle and the lines are read from a text, the
*certificate* of a task, so that the check of a task is a closed term of type `Bool`, which
`native_decide` evaluates.

* `Witness.read data`: the table of the trees and the set of the families of the accepted lines,
  read from the rows `BOX` and `LINE` of the text. The set carries the proof that it is `accSet L`
  for some list `L`; nothing else about the reading is proved, and nothing else is needed: the
  checks are sound for every table.
* `nearCheck big data t`: the check for the time `t`, `checkNear3V` with the set of the accepted
  lines, and with the window of 1024 by 1024 cells or the one of 512 by 512 for the walks.
  `nearCheck_sound`: if it is `true`, then `NearOK t`.
* `farCheck g data j lo hi`: the boxes number `lo ≤ i < hi` of `farKids j g`, each with `B1t`.
  `farCheck_sound`: if it is `true`, then `FarRange j g lo hi`.
* `FarRange.append`, `FarOK.of_range`, `near_of_rest`, `far_of_rest`: the statements of the tasks,
  put together.
* `threeBlackCells_of_tasks`: the statement `ThreeBlackCells` of `Statement.lean` holds if
  `blankCheck` is `true`, `NearOK t` holds for every `t < 104 · 141` and `FarOK j` for every
  `j < 104`.

The theorems of this file depend on the three standard axioms or on fewer. The modules of the
library `Checks` state the checks of the tasks, each with its certificate, and prove them by
`native_decide`; `ThreeBlackCells.lean` puts them into this theorem.
-/

namespace LangtonsAnt

/-! ### The near first cells, with a walk, a search for single states and a check of lines -/

/-! ### Reading a certificate -/

/-! A certificate can be packed (program `lzpack` of the scripts): a byte `!` and six bytes after it
stand for a run of bytes that the text has earlier, four bytes for the distance and two for the
length less 8, each byte 59 plus six bits. A text without `!` is its own packed form. -/

/-! ### The checks of the tasks -/

/-! ### Putting the tasks together -/

/-- **The blank grid is closed to the depth 3**, if the check of the blank grid succeeds and the
tasks give `NearOK` for every time below `104 · 141` and `FarOK` for every residue below 104. -/
theorem closed_of_tasks (hB : blankCheck = true) (hN : ∀ t, t < 104 * 141 → NearOK t)
    (hF : ∀ j, j < 104 → FarOK j) : Closed 3 [] 0 := by
  refine closed_blank_g hB (fun t ht hfirst => hN t (by rw [P_eq] at ht; exact ht) hfirst) (fun j hj => ?_)
  rw [P_eq] at hj
  exact hF j hj

end LangtonsAnt

open LangtonsAnt in
theorem solution (hB : blankCheck = true) (hN : ∀ t, t < 104 * 141 → NearOK t)
    (hF : ∀ j, j < 104 → FarOK j) : ThreeBlackCells :=
  fun σ h => onHighway_of_chains 3 (good_of_closed 3 (closed_of_tasks hB hN hF)) σ h
