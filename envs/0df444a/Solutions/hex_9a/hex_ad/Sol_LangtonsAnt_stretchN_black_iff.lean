-- Prove2me | solution 1 for LangtonsAnt.stretchN_black_iff
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:32.184034+00:00
-- url     : https://prove2.me/submissions/b230c729-2d23-4fa4-bdea-b5872ab6e242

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

/-! ### Stretching by `n` periods -/

theorem stretchN_succ (L : Leveling) (s : Int) (n : Nat) (σ : State) :
    stretchN L s (n + 1) σ = stretchN L s n (stretch L s σ) := rfl

/-! ### What `stretchN` does, in closed form (Definition 3.1) -/

/-- Below the seam the coloring does not change. -/
theorem stretchN_col_low (L : Leveling) (s : Int) :
    ∀ (n : Nat) (σ : State) (y : Cell), L.lev y < s → (stretchN L s n σ).col y = σ.col y
  | 0, _, _, _ => rfl
  | n + 1, σ, y, h => by
    rw [stretchN_succ, stretchN_col_low L s n (stretch L s σ) y h, stretch_col, if_pos h]

/-- Above the gap the coloring is moved by `n u`. -/
theorem stretchN_col_high (L : Leveling) (s : Int) :
    ∀ (n : Nat) (σ : State) (z : Cell), s ≤ L.lev z → (stretchN L s n σ).col (z + Cell.nsmul n L.u) = σ.col z
  | 0, σ, z, _ => by
    have : z + Cell.nsmul 0 L.u = z := by apply Cell.ext <;> simp [Cell.nsmul]
    rw [this]; rfl
  | n + 1, σ, z, h => by
    have h1 : ¬ L.lev (z + L.u) < s := by rw [L.lev_add]; omega
    rw [stretchN_succ, Cell.nsmul_succ,
        stretchN_col_high L s n (stretch L s σ) (z + L.u) (by rw [L.lev_add]; omega),
        stretch_col, if_neg h1, Cell.add_sub_cancel]

/-- If the four levels below the seam are white, the gap is white. -/
theorem stretchN_col_gap (L : Leveling) (s : Int) :
    ∀ (n : Nat) (σ : State), (∀ z, s - 4 ≤ L.lev z → L.lev z < s → σ.col z = false) →
      ∀ y, s ≤ L.lev y → L.lev y < s + 4 * n → (stretchN L s n σ).col y = false
  | 0, _, _, y, h1, h2 => by omega
  | n + 1, σ, hw, y, h1, h2 => by
    rw [stretchN_succ]
    by_cases h3 : L.lev y < s + 4 * n
    · -- the lower copies are in the gap of the outer stretches, whose fill period is still white
      apply stretchN_col_gap L s n (stretch L s σ) _ y h1 h3
      intro z hz1 hz2
      rw [stretch_col, if_pos hz2]
      exact hw z hz1 hz2
    · -- the top copy is the first copy, moved by the outer stretches
      let z : Cell := ⟨y.x - n * L.u.x, y.y - n * L.u.y⟩
      have hy : y = z + Cell.nsmul n L.u := by apply Cell.ext <;> simp [Cell.nsmul, z]
      have hz : L.lev y = L.lev z + 4 * n := by rw [hy]; exact L.lev_add_nsmul n z
      have hz1 : s ≤ L.lev z := by omega
      rw [hy, stretchN_col_high L s n (stretch L s σ) z hz1, stretch_col, if_neg (by omega)]
      exact hw (z - L.u) (by rw [L.lev_sub]; omega) (by rw [L.lev_sub]; omega)

/-! ### Crossing -/

/-! ### The Insertion Theorem -/

/-! ### Two stretches (Theorem 3.8)

The state is stretched by `n₂` periods along `L₂` (the inner stretch) and then by `n₁` periods
along `L₁` (the outer stretch). `Guarded2` is a guard for both, as a derivation; its rules speak
about the base state `τ` and about `stretchN L₂ b n₂ τ`, the state with the inner stretch applied.
The lemmas after the theorem show how these hypotheses follow from hypotheses on the base run,
for perpendicular stretches and for two stretches along the same leveling. -/

/-! ### The coloring of a stretched state, cell by cell -/

theorem Leveling.lev_sub_nsmul (L : Leveling) (n : Nat) (z : Cell) :
    L.lev (z - Cell.nsmul n L.u) = L.lev z - 4 * n := by
  have h := L.lev_add_nsmul n (z - Cell.nsmul n L.u)
  rw [Cell.sub_add_cancel] at h
  omega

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

theorem stretchN_col_moveCell (L : Leveling) (s : Int) (n : Nat) (σ : State) (z : Cell) :
    (stretchN L s n σ).col (moveCell L s n z) = σ.col z := by
  unfold moveCell
  by_cases h : L.lev z < s
  · rw [if_pos h]
    exact stretchN_col_low L s n σ z h
  · rw [if_neg h]
    exact stretchN_col_high L s n σ z (by omega)

end LangtonsAnt

open LangtonsAnt in
theorem solution (L : Leveling) (s : Int) (n : Nat) (σ : State)
    (hw : ∀ z, s - 4 ≤ L.lev z → L.lev z < s → σ.col z = false) (y : Cell) :
    (stretchN L s n σ).col y = true ↔ ∃ z, σ.col z = true ∧ moveCell L s n z = y := by
  constructor
  · intro hy
    by_cases h1 : L.lev y < s
    · refine ⟨y, ?_, ?_⟩
      · rw [← stretchN_col_low L s n σ y h1]
        exact hy
      · unfold moveCell
        rw [if_pos h1]
    · by_cases h2 : L.lev y < s + 4 * n
      · rw [stretchN_col_gap L s n σ hw y (by omega) h2] at hy
        exact absurd hy (by decide)
      · have hz : L.lev (y - Cell.nsmul n L.u) = L.lev y - 4 * n := L.lev_sub_nsmul n y
        have e : y - Cell.nsmul n L.u + Cell.nsmul n L.u = y := Cell.sub_add_cancel y _
        refine ⟨y - Cell.nsmul n L.u, ?_, ?_⟩
        · rw [← stretchN_col_high L s n σ (y - Cell.nsmul n L.u) (by omega), e]
          exact hy
        · unfold moveCell
          rw [if_neg (by omega), e]
  · rintro ⟨z, hz, rfl⟩
    rw [stretchN_col_moveCell]
    exact hz
