-- Prove2me | solution 1 for LangtonsAnt.insertion_par_highway
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:50.520409+00:00
-- url     : https://prove2.me/submissions/fdeca8b0-7ad8-4b93-a168-81252902288f

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_96.hex_27.Thm_LangtonsAnt_GuardedPar_le
import Theorems.hex_69.hex_5f.Thm_LangtonsAnt_HighwayCert_agree
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_dd.hex_f3.Thm_LangtonsAnt_HighwayCert_shift
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_5d.hex_a6.Thm_LangtonsAnt_agree_stretchN_high
import Theorems.hex_78.hex_2b.Thm_LangtonsAnt_agree_stretchN_low
import Theorems.hex_2b.hex_5f.Thm_LangtonsAnt_crossing_backward_pos
import Theorems.hex_8b.hex_46.Thm_LangtonsAnt_crossing_forward_pos
import Theorems.hex_11.hex_4c.Thm_LangtonsAnt_inserted_index
import Theorems.hex_ae.hex_7a.Thm_LangtonsAnt_insertion2
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_11.hex_f5.Thm_LangtonsAnt_run_stretchN_safe
import Theorems.hex_5f.hex_59.Thm_LangtonsAnt_stretchN_dir
import Theorems.hex_08.hex_8e.Thm_LangtonsAnt_stretchN_pos
import Theorems.hex_10.hex_75.Thm_LangtonsAnt_stretchN_pos_low
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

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

/-- Steps that cross neither seam, parallel case. -/
theorem Safe.par {L : Leveling} {a b : Int} (hab : a ≤ b) {k : Nat} {τ : State} (n : Nat)
    (h₂ : Safe L b k τ) (h₁ : Safe L a k τ) : Safe L a k (stretchN L b n τ) := by
  have hrun : ∀ i, i ≤ k → (run i (stretchN L b n τ)).pos
      = if L.lev (run i τ).pos < b then (run i τ).pos else (run i τ).pos + Cell.nsmul n L.u :=
    fun i hi => by rw [run_stretchN_safe (h₂.mono hi) n, stretchN_pos]
  have hlow : ∀ i, i ≤ k → ∀ c, L.lev (run i τ).pos < c → c ≤ b →
      L.lev (run i (stretchN L b n τ)).pos < c := by
    intro i hi c h1 h2
    rw [hrun i hi, if_pos (by omega)]
    exact h1
  have hhigh : ∀ i, i ≤ k → a ≤ L.lev (run i τ).pos → a ≤ L.lev (run i (stretchN L b n τ)).pos := by
    intro i hi h1
    rw [hrun i hi]
    by_cases hb : L.lev (run i τ).pos < b
    · rw [if_pos hb]; exact h1
    · rw [if_neg hb, L.lev_add_nsmul]; omega
  rcases h₁ with ⟨h1, h2⟩ | h1
  · left
    exact ⟨fun i hi => hlow i (by omega) (a - 4) (h1 i hi) (by omega), hlow k (Nat.le_refl k) a h2 hab⟩
  · right
    exact fun i hi => hhigh i hi (h1 i hi)

/-- Periodicity on levels below the inner seam is not changed by the inner stretch. -/
theorem par_periodic {L : Leveling} {b : Int} (n : Nat) (τ : State) {lo hi : Int} (hb : hi ≤ b)
    (hper : ∀ z, lo ≤ L.lev z → L.lev z < hi → τ.col z = τ.col (z - L.u)) :
    ∀ z, lo ≤ L.lev z → L.lev z < hi → (stretchN L b n τ).col z = (stretchN L b n τ).col (z - L.u) := by
  intro z h1 h2
  rw [stretchN_col_low L b n τ z (by omega), stretchN_col_low L b n τ (z - L.u) (by rw [L.lev_sub]; omega)]
  exact hper z h1 h2

/-- The ant is off the levels through which the outer seam moves. -/
theorem par_ant {L : Leveling} {a a' b : Int} (n : Nat) (τ : State) (hab : a ≤ b)
    (h : L.lev τ.pos < a ∨ a' ≤ L.lev τ.pos) :
    L.lev (stretchN L b n τ).pos < a ∨ a' ≤ L.lev (stretchN L b n τ).pos := by
  rw [stretchN_pos]
  rcases h with h | h
  · left; rw [if_pos (by omega)]; exact h
  · right
    by_cases hb : L.lev τ.pos < b
    · rw [if_pos hb]; exact h
    · rw [if_neg hb, L.lev_add_nsmul]; omega

/-- A forward crossing of the lower stretch whose front seam is at or below the upper seam is
not changed by the upper stretch. -/
theorem CrossForward.par {L : Leveling} {P : Nat} (hP : 0 < P) {τ : State} {a' a b : Int} (n : Nat)
    (hc : CrossForward L P τ a' a) (hab : a ≤ b) : CrossForward L P (stretchN L b n τ) a' a := by
  have h0lo : a' + 4 ≤ L.lev τ.pos := hc.lo 0 hP
  have h0hi : L.lev τ.pos + 5 ≤ a := hc.hi 0 hP
  have hend : L.lev (run P τ).pos < b := by rw [hc.pos, L.lev_add]; omega
  have hs : Safe L b P τ := Or.inl ⟨fun i hi => by have := hc.hi i hi; omega, hend⟩
  have hrun : ∀ i, i ≤ P → run i (stretchN L b n τ) = stretchN L b n (run i τ) :=
    fun i hi => run_stretchN_safe (hs.mono hi) n
  have hposlow : ∀ i, i ≤ P → L.lev (run i τ).pos < b := by
    intro i hi
    by_cases e : i = P
    · rw [e]; exact hend
    · have := hc.hi i (by omega); omega
  have hpos : ∀ i, i ≤ P → (run i (stretchN L b n τ)).pos = (run i τ).pos :=
    fun i hi => by rw [hrun i hi, stretchN_pos_low L b n _ (hposlow i hi)]
  have hpos0 : (stretchN L b n τ).pos = τ.pos := hpos 0 (Nat.zero_le P)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos P (Nat.le_refl P), hc.pos, hpos0]
  · rw [hrun P (Nat.le_refl P), stretchN_dir, stretchN_dir]; exact hc.dir
  · intro i hi; rw [hpos i (by omega)]; exact hc.lo i hi
  · intro i hi; rw [hpos i (by omega)]; exact hc.hi i hi
  · intro z h1 h2
    rw [stretchN_col_low L b n τ z (by omega),
        stretchN_col_low L b n τ (z - L.u) (by rw [L.lev_sub]; omega)]
    exact hc.per z h1 h2
  · intro z h1 h2
    rw [hrun P (Nat.le_refl P), stretchN_col_low L b n _ (z + L.u) (by rw [L.lev_add]; omega),
        stretchN_col_low L b n τ z (by omega)]
    exact hc.cov z h1 h2

/-- A backward crossing of the lower stretch whose new seam is at or below the upper seam is
not changed by the upper stretch. -/
theorem CrossBackward.par {L : Leveling} {P : Nat} (hP : 0 < P) {τ : State} {a a' b : Int} (n : Nat)
    (hc : CrossBackward L P τ a a') (hab : a' ≤ b) : CrossBackward L P (stretchN L b n τ) a a' := by
  have h0lo : a + 4 ≤ L.lev τ.pos := hc.lo 0 hP
  have h0hi : L.lev τ.pos + 5 ≤ a' := hc.hi 0 hP
  have hend : L.lev (run P τ).pos < b := by rw [hc.pos, L.lev_sub]; omega
  have hs : Safe L b P τ := Or.inl ⟨fun i hi => by have := hc.hi i hi; omega, hend⟩
  have hrun : ∀ i, i ≤ P → run i (stretchN L b n τ) = stretchN L b n (run i τ) :=
    fun i hi => run_stretchN_safe (hs.mono hi) n
  have hposlow : ∀ i, i ≤ P → L.lev (run i τ).pos < b := by
    intro i hi
    by_cases e : i = P
    · rw [e]; exact hend
    · have := hc.hi i (by omega); omega
  have hpos : ∀ i, i ≤ P → (run i (stretchN L b n τ)).pos = (run i τ).pos :=
    fun i hi => by rw [hrun i hi, stretchN_pos_low L b n _ (hposlow i hi)]
  have hpos0 : (stretchN L b n τ).pos = τ.pos := hpos 0 (Nat.zero_le P)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpos P (Nat.le_refl P), hc.pos, hpos0]
  · rw [hrun P (Nat.le_refl P), stretchN_dir, stretchN_dir]; exact hc.dir
  · intro i hi; rw [hpos i (by omega)]; exact hc.lo i hi
  · intro i hi; rw [hpos i (by omega)]; exact hc.hi i hi
  · intro z h1 h2
    rw [stretchN_col_low L b n τ z (by omega),
        stretchN_col_low L b n τ (z - L.u) (by rw [L.lev_sub]; omega)]
    exact hc.per z h1 h2
  · intro z h1 h2
    rw [hrun P (Nat.le_refl P), stretchN_col_low L b n _ z (by omega),
        stretchN_col_low L b n τ (z + L.u) (by rw [L.lev_add]; omega)]
    exact hc.cov z h1 h2

/-- During the periods inserted by a forward crossing of the upper stretch the ant stays above
the lower seam, if that seam is at most the lowest level of the block. -/
theorem Safe.inserted_forward_par {L : Leveling} {P : Nat} (hP : 0 < P) {τ : State} {a b' b : Int}
    (n : Nat) (hc : CrossForward L P τ b' b) (hab : a ≤ b' + 4) :
    Safe L a (P * n) (stretchN L b n τ) := by
  have h0 : b' + 4 ≤ L.lev τ.pos := hc.lo 0 hP
  right
  intro k hk
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    show a ≤ L.lev τ.pos
    omega
  · obtain ⟨j, i, hj, hi, e⟩ := inserted_index hP (by omega) hk
    have hi' : b' + 4 ≤ L.lev (run i τ).pos := by
      by_cases e' : i = P
      · rw [e', hc.pos, L.lev_add]; omega
      · exact hc.lo i (by omega)
    rw [e, crossing_forward_pos hP n τ b' b hc j i hj hi, L.lev_add_nsmul]
    omega

/-- The same for a backward crossing of the upper stretch. -/
theorem Safe.inserted_backward_par {L : Leveling} {P : Nat} (hP : 0 < P) {τ : State} {a b b' : Int}
    (n : Nat) (hc : CrossBackward L P τ b b') (hab : a ≤ b) :
    Safe L a (P * n) (stretchN L b n τ) := by
  have h0 : b + 4 ≤ L.lev τ.pos := hc.lo 0 hP
  right
  intro k hk
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    show a ≤ L.lev τ.pos
    omega
  · obtain ⟨j, i, hj, hi, e⟩ := inserted_index hP (by omega) hk
    have hi' : b ≤ L.lev (run i τ).pos := by
      by_cases e' : i = P
      · rw [e', hc.pos, L.lev_sub]; omega
      · have := hc.lo i (by omega); omega
    rw [e, crossing_backward_pos hP n τ b b' hc j i hj hi, L.lev_add_nsmul]
    omega

/-! ### Theorem 3.8 with hypotheses on the base run only -/

theorem GuardedPar.guarded2 {L : Leveling} {P : Nat} (hP : 0 < P) (n₂ : Nat)
    {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂) : Guarded2 L L P n₂ σ s₁ s₂ τ a b m₁ m₂ := by
  induction h with
  | start _ => exact Guarded2.start
  | step hprev h₁ h₂ ih => exact Guarded2.step ih h₂ (Safe.par (hprev.le hP) n₂ h₂ h₁)
  | @seamUp₁ τ a a' b m₁ m₂ hprev ha hb hper hant ih =>
    exact Guarded2.seamOuterUp ih ha (par_periodic n₂ τ hb hper) (par_ant n₂ τ (hprev.le hP) hant)
  | @seamDown₁ τ a a' b m₁ m₂ hprev ha hper hant ih =>
    have hab := hprev.le hP
    exact Guarded2.seamOuterDown ih ha (par_periodic n₂ τ hab hper) (par_ant n₂ τ (by omega) hant)
  | @seamUp₂ τ a b b' m₁ m₂ _ hb hper hant ih =>
    exact Guarded2.seamInner ih (stretchN_seam L b b' hb n₂ τ hper hant)
  | @seamDown₂ τ a b b' m₁ m₂ _ hb _ hper hant ih =>
    exact Guarded2.seamInner ih (stretchN_seam L b' b hb n₂ τ hper hant).symm
  | forward₁ hprev hc ih => exact Guarded2.outerForward ih (hc.par hP n₂ (hprev.le hP))
  | backward₁ _ hc hb ih => exact Guarded2.outerBackward ih (hc.par hP n₂ hb)
  | forward₂ _ hc hb ih =>
    exact Guarded2.innerForward ih hc (Safe.inserted_forward_par hP n₂ hc (by omega))
  | backward₂ hprev hc ih =>
    exact Guarded2.innerBackward ih hc (Safe.inserted_backward_par hP n₂ hc (hprev.le hP))

/-! ### Certificates -/

/-- A certificate on a region below the seam is a certificate of the stretched state. -/
theorem HighwayCert.stretchN_low {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → L.lev z < s) :
    HighwayCert Q w R (stretchN L s n τ) :=
  c.agree (agree_stretchN_low n (c.path 0 hQ) hside)

/-- A certificate on a region at or above the seam gives a certificate of the stretched state on
the region moved by `n u`. -/
theorem HighwayCert.stretchN_high {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) (s : Int) (n : Nat) (hside : ∀ z, R z → s ≤ L.lev z) :
    HighwayCert Q w (fun z => R (z - Cell.nsmul n L.u)) (stretchN L s n τ) :=
  (c.shift (Cell.nsmul n L.u)).agree (agree_stretchN_high n (c.path 0 hQ) hside)

/-! ### The Insertion Theorem with the visited cells (Theorem 3.6, all three parts) -/

/-! ### Two stretches: the highway (Theorem 3.8 (2)) -/

/-- A certificate of the doubly stretched `τ` puts the doubly stretched run on the highway. -/
theorem insertion2_highway {L₁ L₂ : Leveling} {P : Nat} (hP : 0 < P) (n₁ : Nat) {n₂ : Nat} {σ : State}
    {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q)
    (c : HighwayCert Q w R (stretchN L₁ a n₁ (stretchN L₂ b n₂ τ))) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))).pos + w := by
  obtain ⟨k, _, e2⟩ := insertion2 hP n₁ h
  refine ⟨k + P * n₁ * m₁ + P * n₂ * m₂, fun j => ?_⟩
  have key := c.highway hQ j
  rw [← e2, ← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key

/-- Parallel stretches: the region lies below both seams, between them, or above both. -/
theorem HighwayCert.stretch2_par {L : Leveling} {Q : Nat} {w : Cell} {R : Cell → Prop} {τ : State}
    (c : HighwayCert Q w R τ) (hQ : 0 < Q) {a b : Int} (hab : a ≤ b) (n₁ n₂ : Nat)
    (h : (∀ z, R z → L.lev z < a) ∨ (∀ z, R z → a ≤ L.lev z ∧ L.lev z < b) ∨ (∀ z, R z → b ≤ L.lev z)) :
    ∃ R', HighwayCert Q w R' (stretchN L a n₁ (stretchN L b n₂ τ)) := by
  rcases h with h | h | h
  · have c₂ := c.stretchN_low (L := L) hQ b n₂ (fun z hz => by have := h z hz; omega)
    exact ⟨_, c₂.stretchN_low hQ a n₁ h⟩
  · have c₂ := c.stretchN_low (L := L) hQ b n₂ (fun z hz => (h z hz).2)
    exact ⟨_, c₂.stretchN_high hQ a n₁ (fun z hz => (h z hz).1)⟩
  · have c₂ := c.stretchN_high (L := L) hQ b n₂ h
    exact ⟨_, c₂.stretchN_high hQ a n₁ (fun z hz => by
      have h1 := h _ hz
      rw [L.lev_sub_nsmul] at h1
      omega)⟩

/-! ### The cells of the ant from a later time on -/

/-! ### The members of a family are the stretched states -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P)
    (n₁ n₂ : Nat) {σ : State} {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : GuardedPar L P σ s₁ s₂ τ a b m₁ m₂)
    {Q : Nat} {w : Cell} {R : Cell → Prop} (hQ : 0 < Q) (c : HighwayCert Q w R τ)
    (hside : (∀ z, R z → L.lev z < a) ∨ (∀ z, R z → a ≤ L.lev z ∧ L.lev z < b) ∨
      (∀ z, R z → b ≤ L.lev z)) :
    ∃ K, ∀ j, (run (K + j + Q) (stretchN L s₁ n₁ (stretchN L s₂ n₂ σ))).pos
        = (run (K + j) (stretchN L s₁ n₁ (stretchN L s₂ n₂ σ))).pos + w := by
  obtain ⟨R', c'⟩ := c.stretch2_par hQ (h.le hP) n₁ n₂ hside
  exact insertion2_highway hP n₁ (h.guarded2 hP n₂) hQ c'
