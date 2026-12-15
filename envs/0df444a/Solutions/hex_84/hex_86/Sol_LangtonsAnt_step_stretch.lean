-- Prove2me | solution 1 for LangtonsAnt.step_stretch
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:25.0969+00:00
-- url     : https://prove2.me/submissions/2473158a-a4c4-41ca-8ea3-cdb79be5cf88

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch

/-
Stretching (`proofs/langtons_ant/two_black_cells.md`, Section 3).

A *leveling* is a vector `u` together with a level function on the cells that the translation
by `u` raises by 4; for a highway with drift `u = (2 e₁, 2 e₂)` the level is `e₁ x + e₂ y`.
`stretch L s σ` moves everything on the levels `≥ s` (the cells and, if it is there, the ant)
by `u` and fills the gap with a copy of the four levels below the seam `s`.
`stretchN L s n` does this `n` times.

Formalized here:

* `step_stretch`, `run_stretchN_low`, `run_stretchN_high` : the step of the ant commutes with
  stretching as long as the ant neither crosses the seam nor stands on the four levels below
  it (Lemma 3.2);
* `stretchN_seam` : the seam can be moved through levels on which the coloring is periodic
  (Lemma 3.3);
* `crossing_forward`, `crossing_backward` : a block of 104 steps that moves the ant by `±u` and
  carries the coloring with it absorbs the inserted periods (Lemma 3.4);
* `stretchN_pos_low`, …, `stretchN_col_gap` : what `stretchN` does to a state, in closed form
  (Definition 3.1);
* `crossing_forward_pos`, `crossing_backward_pos` : where the ant stands during the inserted
  periods (the last sentences of Lemma 3.4);
* `insertion`, `insertion_highway_low`, `insertion_highway_high` : the Insertion Theorem
  (Theorem 3.6, parts 1 and 3), for a guard given as a derivation (`Guarded`);
* `insertion_visited`, `insertion_complete_low`, `insertion_complete_high` : the Insertion Theorem
  with the cells on which the ant of the stretched run stands (all three parts of Theorem 3.6),
  for a guard that carries this set of cells (`GuardedV`);
* `insertion2` : the induction for two stretches, with hypotheses on the state that carries the
  inner stretch (`Guarded2`);
* `insertion_perp`, `insertion_perp_highway` : two perpendicular stretches (Theorem 3.8), with
  hypotheses on the base run only (`GuardedPerp`);
* `insertion_par`, `insertion_par_highway` : two stretches along the same leveling
  (Theorem 3.8), with hypotheses on the base run only (`GuardedPar`);
* `insertion_visited_from` : the cells of the ant from a later time on, for a guard cut in two;
* `stretchN_black_iff`, `stretch2_black_iff` (with `fill_white_perp`, `fill_white_par`,
  `moveCell_perp`, `moveCell_par`) : if the fill periods are white, the stretched states are the
  states in which the black cells above the seams are moved, the members of a family (Section 4).

Nothing here depends on the rule of the ant beyond the definition of `step`, and nothing
depends on the number 104, which is written `P` below.
-/

namespace LangtonsAnt

/-! ### Levelings -/

/-! ### Runs -/

/-! ### Stretching by one period -/

theorem stretch_pos_low {L : Leveling} {s : Int} {σ : State} (h : L.lev σ.pos < s) :
    (stretch L s σ).pos = σ.pos := by
  show (if L.lev σ.pos < s then σ.pos else σ.pos + L.u) = σ.pos
  rw [if_pos h]

theorem stretch_pos_high {L : Leveling} {s : Int} {σ : State} (h : s ≤ L.lev σ.pos) :
    (stretch L s σ).pos = σ.pos + L.u := by
  show (if L.lev σ.pos < s then σ.pos else σ.pos + L.u) = σ.pos + L.u
  rw [if_neg (by omega)]

/-! ### Stretching by `n` periods -/

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-! ### Crossing -/

/-! ### The Insertion Theorem -/

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-! ### The coloring of a stretched state, cell by cell -/

/-! ### Two perpendicular stretches -/

/-! ### Two stretches along the same leveling

The outer stretch is the lower one: its seam `a` stays at or below the seam `b` of the inner
stretch, so that the levels at and below `a` are not changed by the inner stretch. -/

/-! ### Theorem 3.8 with hypotheses on the base run only -/

/-! ### Certificates -/

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

end LangtonsAnt

open LangtonsAnt in
theorem solution (L : Leveling) (s : Int) (σ : State)
    (h : (L.lev σ.pos < s - 4 ∧ L.lev (step σ).pos < s) ∨
         (s ≤ L.lev σ.pos ∧ s ≤ L.lev (step σ).pos)) :
    step (stretch L s σ) = stretch L s (step σ) := by
  -- the ant of the stretched state stands on a cell of the same color
  have hc : (stretch L s σ).col (stretch L s σ).pos = σ.col σ.pos := by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hl : L.lev σ.pos < s := by omega
      rw [stretch_pos_low hl, stretch_col, if_pos hl]
    · have hl : ¬ L.lev (σ.pos + L.u) < s := by rw [L.lev_add]; omega
      rw [stretch_pos_high h1, stretch_col, if_neg hl, Cell.add_sub_cancel]
  have ht : turn (stretch L s σ) = turn σ := by
    show (if (stretch L s σ).col (stretch L s σ).pos then σ.dir.left else σ.dir.right) = turn σ
    rw [hc]
    rfl
  apply State.ext
  · -- the colorings
    funext y
    show (if y = (stretch L s σ).pos then !(stretch L s σ).col y else (stretch L s σ).col y)
        = (if L.lev y < s then (step σ).col y else (step σ).col (y - L.u))
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have hl : L.lev σ.pos < s := by omega
      rw [stretch_pos_low hl]
      by_cases hy : L.lev y < s
      · rw [if_pos hy, stretch_col, if_pos hy, step_col]
      · have hne : y ≠ σ.pos := by intro e; rw [e] at hy; exact hy hl
        have hne' : y - L.u ≠ σ.pos := by
          intro e
          have := L.lev_sub y
          rw [e] at this
          omega
        rw [if_neg hy, if_neg hne, stretch_col, if_neg hy, step_col, if_neg hne']
    · rw [stretch_pos_high h1]
      by_cases hy : L.lev y < s
      · have hne : y ≠ σ.pos + L.u := by
          intro e
          have := L.lev_add σ.pos
          rw [← e] at this
          omega
        have hne' : y ≠ σ.pos := by intro e; rw [e] at hy; omega
        rw [if_pos hy, if_neg hne, stretch_col, if_pos hy, step_col, if_neg hne']
      · rw [if_neg hy, stretch_col, if_neg hy, step_col]
        by_cases he : y = σ.pos + L.u
        · rw [if_pos he, if_pos ((Cell.eq_add_iff_sub_eq y σ.pos L.u).mp he)]
        · have he' : ¬ (y - L.u = σ.pos) := fun e => he ((Cell.eq_add_iff_sub_eq y σ.pos L.u).mpr e)
          rw [if_neg he, if_neg he']
  · -- the positions
    show (stretch L s σ).pos + (turn (stretch L s σ)).vec = (stretch L s (step σ)).pos
    rw [ht]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hl : L.lev σ.pos < s := by omega
      rw [stretch_pos_low hl, stretch_pos_low h2]
      rfl
    · rw [stretch_pos_high h1, stretch_pos_high h2]
      show σ.pos + L.u + (turn σ).vec = σ.pos + (turn σ).vec + L.u
      exact Cell.add_right_comm _ _ _
  · -- the headings
    show turn (stretch L s σ) = turn σ
    exact ht
