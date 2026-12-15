-- Prove2me | solution 1 for LangtonsAnt.coverList_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:34.249949+00:00
-- url     : https://prove2.me/submissions/9fcab90e-6a94-46ce-a6f4-655db84632a1

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_39.hex_ad.Thm_LangtonsAnt_cover1a_sound
import Theorems.hex_db.hex_de.Thm_LangtonsAnt_cover2_sound

/-
Single states and families of states with two black cells
(`proofs/langtons_ant/two_black_cells.md`, Sections 6.2 and 6.3).

* `findHighway` runs a state block after block until a certificate of the Highway Lemma
  appears, and returns the first block at which it holds. `findSparse` does the same with
  fewer tests; `single cells = true` implies that the state with these black cells reaches the
  highway (`single_sound`). No certificate from outside is needed.
* A `Fam` is a family of states with two black cells and two parameters `a, b ≥ 0`: each cell is
  moved by `a` periods of a first drift and by `b` periods of a second drift, or not, as four
  flags say. These are the families of Section 6.2.
* `cover1a`, `cover1b`, `cover2` cover a family as in Section 6.3: a base point at the distance
  `δ` above the lower bounds is settled by the checker of `Checker.lean` (`check1`, `check2`),
  which gives all points at or above the base point; the slabs below it are families with one
  parameter less, and a family without parameters is a single state. The numbers `δ` and the
  guards are read from a list of integers, which comes from outside and is not trusted:
  whatever the list is, if the function returns a value, every member of the family reaches
  the highway (`cover1a_sound`, `cover1b_sound`, `cover2_sound`, `coverList_sound`).
-/

namespace LangtonsAnt

/-! ### Lists -/

/-! ### Single states -/

/-! ### Moving a cell -/

/-! ### Families -/

/-! ### Reading a guard -/

/-! ### Covering a family -/

/-! ### A list of families -/

theorem coverRoot_sound {F : Fam} {two : Bool} {toks rest : List Int}
    (h : coverRoot F two toks = some rest) : Covered F two := by
  unfold coverRoot at h
  cases two
  · rw [if_neg (by decide)] at h
    exact fun a => cover1a_sound h a (Nat.zero_le a)
  · rw [if_pos rfl] at h
    exact fun a b => cover2_sound h a b (Nat.zero_le a) (Nat.zero_le b)

end LangtonsAnt

open LangtonsAnt in
theorem solution : ∀ (fams : List (Fam × Bool)) (toks rest : List Int),
    coverList fams toks = some rest → ∀ p, p ∈ fams → Covered p.1 p.2
| [], _, _, _, p, hp => by simp at hp
  | (F, two) :: fams, toks, rest, h, p, hp => by
    unfold coverList at h
    cases hc : coverRoot F two toks with
    | none => rw [hc] at h; exact absurd h (by simp)
    | some toks' =>
      rw [hc] at h
      rcases List.mem_cons.mp hp with e | hp'
      · rw [e]
        exact coverRoot_sound hc
      · exact solution fams toks' rest h p hp'
