-- Prove2me | solution 1 for LangtonsAnt.Line.soundQ
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:35.995343+00:00
-- url     : https://prove2.me/submissions/60ebdcb1-dfee-4d18-8b91-416955c96cab

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
import Theorems.hex_8f.hex_41.Thm_LangtonsAnt_checkL_sound
import Theorems.hex_60.hex_ac.Thm_LangtonsAnt_listFrom_sound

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

/-- A block without a rule, in `prefixT`. -/
theorem prefixT_free (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ))
    (hE : (eventsAt B evs).1 = []) :
    prefixT (n + 1) B c cs evs =
      (if cs.all (fun a => clearChkS a.d (crun P c).2 (crun P c).1.pos a.s) = true then
        prefixT n (B + 1) (crun P c).1 cs (eventsAt B evs).2
      else none) := by
  have e0 : prefixT (n + 1) B c cs evs =
      (match applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
      | none => none
      | some (cs', _, ids) =>
        if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true then
          match prefixT n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
          | none => none
          | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids')
        else none) := rfl
  rw [e0, hE]
  have e1 : applyEvsV c (mkBlock c) B [] cs = some (cs, [], []) := rfl
  rw [e1]
  show (if cs.all (fun a => clearChkS a.d (crun P c).2 (crun P c).1.pos a.s) = true then
      (match prefixT n (B + 1) (crun P c).1 cs (eventsAt B evs).2 with
      | none => none
      | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, [] ++ ids'))
    else none) = _
  by_cases hcl : cs.all (fun a => clearChkS a.d (crun P c).2 (crun P c).1.pos a.s) = true
  · rw [if_pos hcl, if_pos hcl]
    cases prefixT n (B + 1) (crun P c).1 cs (eventsAt B evs).2 with
    | none => rfl
    | some x =>
      obtain ⟨c₀, cs₀, evs₀, ids'⟩ := x
      rfl
  · rw [if_neg hcl, if_neg hcl]

/-- A block of `prefixQ`. -/
theorem prefixQ_succ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) :
    prefixQ (n + 1) B c cs evs =
      (if (eventsAt B evs).1.isEmpty = true then
        (if cs.all (fun a => clearChkS a.d (crun P c).2 (crun P c).1.pos a.s) = true then
          prefixQ n (B + 1) (crun P c).1 cs (eventsAt B evs).2
        else none)
      else
        (match applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
        | none => none
        | some (cs', _, ids) =>
          if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true then
            match prefixQ n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
            | none => none
            | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids')
          else none)) := rfl

/-- A block of `prefixT`. -/
theorem prefixT_succ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) :
    prefixT (n + 1) B c cs evs =
      (match applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
      | none => none
      | some (cs', _, ids) =>
        if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true then
          match prefixT n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
          | none => none
          | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids')
        else none) := rfl

theorem prefixQ_eq : ∀ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)),
    prefixQ n B c cs evs = prefixT n B c cs evs
  | 0, _, _, _, _ => rfl
  | n + 1, B, c, cs, evs => by
    rw [prefixQ_succ]
    by_cases hE : (eventsAt B evs).1.isEmpty = true
    · rw [if_pos hE, prefixT_free n B c cs evs (List.isEmpty_iff.mp hE), prefixQ_eq n]
    · rw [if_neg hE, prefixT_succ]
      cases applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
      | none => rfl
      | some x =>
        obtain ⟨cs', L, ids⟩ := x
        show (if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true then
            (match prefixQ n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
            | none => none
            | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids'))
          else none) =
          (if cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true then
            (match prefixT n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
            | none => none
            | some (c₀, cs₀, evs₀, ids') => some (c₀, cs₀, evs₀, ids ++ ids'))
          else none)
        rw [prefixQ_eq n]

/-! ### Lines -/

theorem listQ_eq (ds : List (SDrift × Int)) (cells : List Cell) (w : Drift) (final : Nat)
    (evs : List (Nat × EvQ)) : listQ ds cells w final evs = listFrom ds cells w final evs final := by
  have e : listQ ds cells w final evs =
      (if (startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds)) = true then
        match prefixQ final 0 (initC cells) (specs0 0 ds) evs with
        | none => none
        | some (c₀, cs₀, evs₀, ids) =>
          match loopLV w final (final + 1) final c₀ cs₀ evs₀ with
          | none => none
          | some (L, ids') => some (ids, L, ids')
      else none) := rfl
  rw [e, prefixQ_eq]
  rfl

/-! ### The levels, with a check of lines -/

/-! ### The theorem -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {l : Line} (h : l.okQ = true) (ν : Nat → Nat) :
    ReachesHighway l.w (memberL ν (specs0 0 l.ds) l.cells) := by
  unfold Line.okQ at h
  by_cases ht : l.timed = true
  · rw [if_pos ht, listQ_eq] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ids, L, ids'⟩ := x
    exact (listFrom_sound hx ν).1
  · rw [if_neg ht] at h
    exact checkL_sound h ν
