-- Prove2me | solution 1 for LangtonsAnt.applyEvsV_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:36:21.377766+00:00
-- url     : https://prove2.me/submissions/a82f0e4e-7f2e-4e22-a773-f09c8712b421

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_5e.hex_2a.Thm_LangtonsAnt_Stacked_left
import Theorems.hex_c4.hex_1a.Thm_LangtonsAnt_backward_stack
import Theorems.hex_8a.hex_2e.Thm_LangtonsAnt_crossBwdChkS_sound
import Theorems.hex_5d.hex_57.Thm_LangtonsAnt_crossFwdChkS_sound
import Theorems.hex_64.hex_1c.Thm_LangtonsAnt_forward_stack
import Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_3f.hex_a1.Thm_LangtonsAnt_mkBlockQ_ok
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_38.hex_a2.Thm_LangtonsAnt_mvs_ge
import Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers
import Theorems.hex_ce.hex_4f.Thm_LangtonsAnt_mvs_lt
import Theorems.hex_38.hex_10.Thm_LangtonsAnt_nsmul_keeps
import Theorems.hex_2c.hex_4d.Thm_LangtonsAnt_pick_eq
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_6b.hex_ea.Thm_LangtonsAnt_safeChk_soundQ
import Theorems.hex_c5.hex_cd.Thm_LangtonsAnt_seamChkS_down
import Theorems.hex_34.hex_3e.Thm_LangtonsAnt_seamChkS_up
import Theorems.hex_c5.hex_29.Thm_LangtonsAnt_seam_stack
import Theorems.hex_e5.hex_4c.Thm_LangtonsAnt_sideChk_soundQ
import Theorems.hex_df.hex_3b.Thm_LangtonsAnt_stackedChk_sound
import Theorems.hex_08.hex_67.Thm_LangtonsAnt_transpChk_sound

/-
Lists of the cells that the ant visits, for a family with any number of stretches.

For one stretch, `proofs/langtons_ant/two_black_cells.md` has formula (4.1): three kinds of lines that describe,
for all members of a family at once, the cells on which the ant stands from a given time on. This
file does the same for a stack of stretches, with the checker of `CheckerMany.lean`.

The function `listFrom` reads what `checkL` reads, and the number `B₀` of a block. If it accepts the
guard, it returns the names of the stretches that are crossed before the block `B₀`, and a list of
*entries*. An entry stands for the cells

    cell + (the vectors `ν i · v_i` of the stretches `i` of a first list) + j · dir
         + (the vectors of the stretches of a second list)

where `j` is 0, or runs through `0 ≤ j < ν i` or `1 ≤ j ≤ ν i` for one stretch `i` (the cells of a
block in which the seam of that stretch is crossed, forwards or backwards), or through all numbers
(the cells of a period of the final highway).

A stretch may move the cells by several periods of its drift at a time (an `SDrift`, see `Lanes.lean`);
`v_i` is then that multiple of the drift, and so is `dir` for the block of a crossing.

A rule of a guard is an `EvQ`: a crossing names the length `q` of its block, which need not be 104
(see `Lanes.lean`). The steps between the rules are made in blocks of 104 steps, as in the other
checkers; this is a choice of the checker and no restriction.

`listFrom_sound`: for every choice `ν` of the numbers of periods, the member of the family reaches
the highway; from the time `104 B₀ + Σ q ν i`, the sum over the crossings before the block `B₀`
(of the stretch `i`, in a block of `q` steps), its ant stands only on cells of the entries; and from
the time `104 final + Σ q ν i`, the sum over all crossings, it moves by the drift in every 104
steps. For `B₀ = 0` the entries contain every cell that the ant of any member ever visits.

The proof does not use guards as derivations. `Reached σ As₀ V k τ As K` is the conclusion of the
Insertion Theorem itself, with a clock: after `k` steps the base run is in `τ`, after `k + K` steps
the stretched run is in the stretched `τ`, and until then its ant has stood on cells of `V` only.
The rules of `GuardedLV` are lemmas about `Reached` (`Reached.step`, `Reached.seamUp`, …), with the
proofs of the cases of `insertionL_visited`.
-/

namespace LangtonsAnt

/-! ### The Insertion Theorem with a clock -/

section Rules

variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

/-- The rule "seam", upwards. -/
theorem Reached.seamUp {Bs Cs : List Layer} {A : Layer} (s' : Int)
    (h : Reached σ As₀ V k τ (Bs ++ A :: Cs) K) (hs : A.s ≤ s')
    (hper : ∀ z, A.s ≤ A.L.lev z → A.L.lev z < s' → τ.col z = τ.col (z - A.L.u))
    (hant : A.L.lev τ.pos < A.s ∨ s' ≤ A.L.lev τ.pos)
    (ht : All (Transp A.L (A.s - 4) s') Cs) (hst : Stacked (Bs ++ A.withSeam s' :: Cs)) :
    Reached σ As₀ V k τ (Bs ++ A.withSeam s' :: Cs) K := by
  refine ⟨hst, h.base, ?_, h.visited⟩
  rw [h.stretched, stack_append, stack_append]
  show stack Bs (stretchN A.L A.s A.n (stack Cs τ)) = stack Bs (stretchN A.L s' A.n (stack Cs τ))
  rw [seam_stack hs A.n ht hper hant]

/-- The rule "seam", downwards. -/
theorem Reached.seamDown {Bs Cs : List Layer} {A : Layer} (s' : Int)
    (h : Reached σ As₀ V k τ (Bs ++ A :: Cs) K) (hs : s' ≤ A.s)
    (hper : ∀ z, s' ≤ A.L.lev z → A.L.lev z < A.s → τ.col z = τ.col (z - A.L.u))
    (hant : A.L.lev τ.pos < s' ∨ A.s ≤ A.L.lev τ.pos)
    (ht : All (Transp A.L (s' - 4) A.s) Cs) (hst : Stacked (Bs ++ A.withSeam s' :: Cs)) :
    Reached σ As₀ V k τ (Bs ++ A.withSeam s' :: Cs) K := by
  refine ⟨hst, h.base, ?_, h.visited⟩
  rw [h.stretched, stack_append, stack_append]
  show stack Bs (stretchN A.L A.s A.n (stack Cs τ)) = stack Bs (stretchN A.L s' A.n (stack Cs τ))
  rw [seam_stack hs A.n ht hper hant]

/-- The rule "forward crossing". -/
theorem Reached.forward {P : Nat} (hP : 0 < P) {Bs Cs : List Layer} {A : Layer} (s' : Int)
    (h : Reached σ As₀ V k τ (Bs ++ A :: Cs) K)
    (hc : CrossForward A.L P τ s' A.s) (hsC : All (fun C => Safe C.L C.s P τ) Cs)
    (ht : All (Transp A.L (s' - 4) A.s) Cs) (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs)
    (hst : Stacked (Bs ++ A.withSeam s' :: Cs))
    (hV : ∀ i j, i < P → j < A.n → V (mvs Bs (mvs Cs (run i τ).pos + Cell.nsmul j A.L.u))) :
    Reached σ As₀ V k τ (Bs ++ A.withSeam s' :: Cs) (K + P * A.n) := by
  obtain ⟨f1, f2⟩ := forward_stack hP h.stacked hc hsC ht hside
  have e : k + (K + P * A.n) = (k + K) + P * A.n := by omega
  refine ⟨hst, h.base, by rw [e, run_add, h.stretched]; exact f1, fun t ht' => ?_⟩
  by_cases h1 : t < k + K
  · exact h.visited t h1
  · obtain ⟨i, j, hi, hj, ep⟩ := f2 (t - (k + K)) (by omega)
    have et : t = (k + K) + (t - (k + K)) := by omega
    rw [et, run_add, h.stretched, ep]
    exact hV i j hi hj

/-- The rule "backward crossing". -/
theorem Reached.backward {P : Nat} (hP : 0 < P) {Bs Cs : List Layer} {A : Layer} (s' : Int)
    (h : Reached σ As₀ V k τ (Bs ++ A :: Cs) K)
    (hc : CrossBackward A.L P τ A.s s') (hsC : All (fun C => Safe C.L C.s P τ) Cs)
    (ht : All (Transp A.L (A.s - 4) s') Cs) (hside : All (fun B => Side B.L B.s A.L.u P τ) Bs)
    (hst : Stacked (Bs ++ A.withSeam s' :: Cs))
    (hV : ∀ i j, i < P → j < A.n → V (mvs Bs (mvs Cs (run i τ).pos + Cell.nsmul (j + 1) A.L.u))) :
    Reached σ As₀ V k τ (Bs ++ A.withSeam s' :: Cs) (K + P * A.n) := by
  obtain ⟨f1, f2⟩ := backward_stack hP h.stacked hc hsC ht hside
  have e : k + (K + P * A.n) = (k + K) + P * A.n := by omega
  refine ⟨hst, h.base, by rw [e, run_add, h.stretched]; exact f1, fun t ht' => ?_⟩
  by_cases h1 : t < k + K
  · exact h.visited t h1
  · obtain ⟨i, j, hi, hj, ep⟩ := f2 (t - (k + K)) (by omega)
    have et : t = (k + K) + (t - (k + K)) := by omega
    rw [et, run_add, h.stretched, ep]
    exact hV i j hi hj

end Rules

/-! ### Entries -/

/-- Two cells on the same side of every seam are moved by the same stretches. -/
theorem movedOf_congr : ∀ (bs : List Spec) (x q : Cell),
    (∀ c, c ∈ bs → (c.d.lev x < c.s ↔ c.d.lev q < c.s)) → movedOf bs x = movedOf bs q
  | [], _, _, _ => rfl
  | c :: bs, x, q, h => by
    have hc := h c List.mem_cons_self
    have ih := movedOf_congr bs x q (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    show (if c.d.lev x < c.s then movedOf bs x else (c.id, c.d) :: movedOf bs x)
      = (if c.d.lev q < c.s then movedOf bs q else (c.id, c.d) :: movedOf bs q)
    by_cases hx : c.d.lev x < c.s
    · rw [if_pos hx, if_pos (hc.mp hx), ih]
    · rw [if_neg hx, if_neg (fun hq => hx (hc.mpr hq)), ih]

/-! ### The cells of the block of a crossing -/

/-- The stretches of the outer part of a stacked list see the inner part as transparent. -/
theorem stacked_outer (ν : Nat → Nat) : ∀ (bs : List Spec) {rest : List Layer},
    Stacked (layers ν bs ++ rest) → ∀ c, c ∈ bs → All (Transp c.d.lvl (c.s - 4) c.s) rest
  | [], _, _, c, hc => by simp at hc
  | b :: bs, rest, hst, c, hc => by
    have hst' : Stacked (b.layer ν :: (layers ν bs ++ rest)) := hst
    rcases List.mem_cons.mp hc with e | hc'
    · rw [e]
      exact All.right hst'.1
    · exact stacked_outer ν bs hst'.2 c hc'

/-- A cell of the block, moved by inner layers and by a multiple of `u`, is on the side of the seam
on which the block is. -/
theorem Side.levels {LB : Leveling} {b : Int} {u : Cell} {P : Nat} {τ : State} (h : Side LB b u P τ)
    {Cs : List Layer} (ht : All (Transp LB (b - 4) b) Cs) (i : Nat) (hi : i ≤ P) (j : Nat) :
    LB.lev (mvs Cs (run i τ).pos + Cell.nsmul j u) < b ↔ LB.lev (run i τ).pos < b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a1 := h1 i hi
    have a2 : LB.lev (mvs Cs (run i τ).pos) < b - 4 := mvs_lt ht (Int.le_refl _) (by omega) _ a1
    have a3 : LB.lev (mvs Cs (run i τ).pos + Cell.nsmul j u) < b - 4 :=
      nsmul_keeps (f := fun p => LB.lev p < b - 4) h2 j _ a2
    constructor <;> intro _ <;> omega
  · have a1 := h1 i hi
    have a2 : b ≤ LB.lev (mvs Cs (run i τ).pos) := mvs_ge ht (by omega) (Int.le_refl _) _ a1
    have a3 : b ≤ LB.lev (mvs Cs (run i τ).pos + Cell.nsmul j u) :=
      nsmul_keeps (f := fun p => b ≤ LB.lev p) h2 j _ a2
    constructor <;> intro _ <;> omega

/-- The cells of Theorem 3.12 (2) for a crossing in a block of `q` steps, in the form of an entry:
the stretches that move a cell of the inserted periods are those that move the cell of the block. -/
theorem cross_cell (ν : Nat → Nat) {q : Nat} {bs : List Spec} {a : Spec} {inner : List Spec} {τ : State}
    (hst : Stacked (layers ν (bs ++ a :: inner)))
    (hside : ∀ c, c ∈ bs → Side c.d.lvl c.s a.d.lvl.u q τ) (i : Nat) (hi : i ≤ q) (j : Nat) :
    mvs (layers ν bs) (mvs (layers ν inner) (run i τ).pos + Cell.nsmul j a.d.vec)
      = shiftBy ν (movedOf bs (run i τ).pos)
          (shiftBy ν (movedOf inner (run i τ).pos) (run i τ).pos + Cell.nsmul j a.d.vec) := by
  rw [layers_split] at hst
  have hin : Stacked (layers ν inner) := (Stacked.right hst).2
  have hout : Stacked (layers ν bs) := Stacked.left hst
  have e1 : mvs (layers ν inner) (run i τ).pos = shiftBy ν (movedOf inner (run i τ).pos) (run i τ).pos := by
    rw [mvs_layers ν hin, moveBy_eq]
  rw [mvs_layers ν hout, moveBy_eq, ← e1]
  congr 1
  apply movedOf_congr
  intro c hc
  have ht := stacked_outer ν bs hst c hc
  exact (hside c hc).levels ht.2 i hi j

/-! ### The rules of the checker, with entries -/

section RulesV

variable {b : Block} {τ : State} (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
  {V : Cell → Prop} {k K : Nat} {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

theorem seamOk_reached (hb : b.Ok τ) (h : seamOk b bs a inner t = true)
    (hg : Reached σ As₀ V k τ (layers ν (bs ++ a :: inner)) K) :
    Reached σ As₀ V k τ (layers ν (bs ++ a.withSeam t :: inner)) K := by
  unfold seamOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hst := stackedChk_sound ν h3
  rw [layers_split] at hg hst ⊢
  by_cases hs : a.s ≤ t
  · rw [if_pos hs] at h2
    obtain ⟨hper, hant⟩ := seamChkS_up hb.toQ hs h1
    exact Reached.seamUp (A := a.layer ν) t hg hs hper hant
      (all_layers ν (fun _ hc => transpChk_sound ν hc) h2) hst
  · rw [if_neg hs] at h2
    obtain ⟨hper, hant⟩ := seamChkS_down hb.toQ hs h1
    exact Reached.seamDown (A := a.layer ν) t hg (by show t ≤ a.s; omega) hper hant
      (all_layers ν (fun _ hc => transpChk_sound ν hc) h2) hst

/-- A forward crossing in a block of `q` steps. -/
theorem fwdOk_reached {q : Nat} (hq : 0 < q) (hb : b.OkQ q τ) {B : Nat} (h : fwdOk b bs a inner t = true)
    (hV : ∀ z, Listed ν (crossEntries B bs a inner (.below a.id) b.ps) z → V z)
    (hg : Reached σ As₀ V k τ (layers ν (bs ++ a :: inner)) K) :
    Reached σ As₀ V k τ (layers ν (bs ++ a.withSeam t :: inner)) (K + q * ν a.id) := by
  have hst0 := hg.stacked
  unfold fwdOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hst := stackedChk_sound ν h5
  have hsides : ∀ c, c ∈ bs → Side c.d.lvl c.s a.d.lvl.u q τ :=
    fun c hc => sideChk_soundQ hb (List.all_eq_true.mp h4 c hc)
  have hcells : ∀ i j, i < q → j < ν a.id →
      V (mvs (layers ν bs) (mvs (layers ν inner) (run i τ).pos + Cell.nsmul j a.d.vec)) := by
    intro i j hi hj
    rw [cross_cell ν hst0 hsides i (by omega) j]
    apply hV
    refine ⟨⟨(run i τ).pos, movedOf inner (run i τ).pos, a.d, .below a.id, movedOf bs (run i τ).pos, B⟩,
      ?_, j, hj, rfl⟩
    exact List.mem_map.mpr ⟨(run i τ).pos, by rw [hb.ps]; exact mem_posList q τ i hi, rfl⟩
  rw [layers_split] at hg hst ⊢
  exact Reached.forward hq (A := a.layer ν) t hg (crossFwdChkS_sound hb h1)
    (all_layers ν (fun _ hc => safeChk_soundQ hb hc) h2)
    (all_layers ν (fun _ hc => transpChk_sound ν hc) h3)
    (all_layers ν (fun _ hc => sideChk_soundQ hb hc) h4) hst hcells

/-- A backward crossing in a block of `q` steps. -/
theorem bwdOk_reached {q : Nat} (hq : 0 < q) (hb : b.OkQ q τ) {B : Nat} (h : bwdOk b bs a inner t = true)
    (hV : ∀ z, Listed ν (crossEntries B bs a inner (.upto a.id) b.ps) z → V z)
    (hg : Reached σ As₀ V k τ (layers ν (bs ++ a :: inner)) K) :
    Reached σ As₀ V k τ (layers ν (bs ++ a.withSeam t :: inner)) (K + q * ν a.id) := by
  have hst0 := hg.stacked
  unfold bwdOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hst := stackedChk_sound ν h5
  have hsides : ∀ c, c ∈ bs → Side c.d.lvl c.s a.d.lvl.u q τ :=
    fun c hc => sideChk_soundQ hb (List.all_eq_true.mp h4 c hc)
  have hcells : ∀ i j, i < q → j < ν a.id →
      V (mvs (layers ν bs) (mvs (layers ν inner) (run i τ).pos + Cell.nsmul (j + 1) a.d.vec)) := by
    intro i j hi hj
    rw [cross_cell ν hst0 hsides i (by omega) (j + 1)]
    apply hV
    refine ⟨⟨(run i τ).pos, movedOf inner (run i τ).pos, a.d, .upto a.id, movedOf bs (run i τ).pos, B⟩,
      ?_, j + 1, ⟨by omega, by omega⟩, rfl⟩
    exact List.mem_map.mpr ⟨(run i τ).pos, by rw [hb.ps]; exact mem_posList q τ i hi, rfl⟩
  rw [layers_split] at hg hst ⊢
  exact Reached.backward hq (A := a.layer ν) t hg (crossBwdChkS_sound hb h1)
    (all_layers ν (fun _ hc => safeChk_soundQ hb hc) h2)
    (all_layers ν (fun _ hc => transpChk_sound ν hc) h3)
    (all_layers ν (fun _ hc => sideChk_soundQ hb hc) h4) hst hcells

end RulesV

theorem applyEvV_sound {c : CSt} {b : Block} (hb : b.Ok c.abs) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {V : Cell → Prop} {k K B : Nat} {e : EvQ} {cs cs' : List Spec} {L : List Entry} {ids : List (Nat × Nat)}
    (h : applyEvV c b B cs e = some (cs', L, ids)) (hV : ∀ z, Listed ν L z → V z)
    (hg : Reached σ As₀ V k c.abs (layers ν cs) K) :
    Reached σ As₀ V k c.abs (layers ν cs') (K + ins ν ids) := by
  cases e with
  | seam n t =>
    cases hp : pick n cs with
    | none => simp [applyEvV, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq n cs hp] at hg
      by_cases hc : seamOk b bs a inner t = true
      · simp only [applyEvV, hp, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact seamOk_reached ν hb hc hg
      · simp [applyEvV, hp, hc] at h
  | fwd n t q =>
    cases hp : pick n cs with
    | none => simp [applyEvV, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq n cs hp] at hg
      by_cases hc : (decide (0 < q) && fwdOk (mkBlockQ q c) bs a inner t) = true
      · simp only [applyEvV, hp, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [Bool.and_eq_true] at hc
        exact fwdOk_reached ν (of_decide_eq_true hc.1) (mkBlockQ_ok q c) hc.2 hV hg
      · simp [applyEvV, hp, hc] at h
  | bwd n t q =>
    cases hp : pick n cs with
    | none => simp [applyEvV, hp] at h
    | some x =>
      obtain ⟨bs, a, inner⟩ := x
      rw [pick_eq n cs hp] at hg
      by_cases hc : (decide (0 < q) && bwdOk (mkBlockQ q c) bs a inner t) = true
      · simp only [applyEvV, hp, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [Bool.and_eq_true] at hc
        exact bwdOk_reached ν (of_decide_eq_true hc.1) (mkBlockQ_ok q c) hc.2 hV hg
      · simp [applyEvV, hp, hc] at h

/-! ### The loop -/

/-! ### Families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {c : CSt} {b : Block} (hb : b.Ok c.abs) (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
    {V : Cell → Prop} {k B : Nat} :
    ∀ (evs : List EvQ) (cs cs' : List Spec) (L : List Entry) (ids : List (Nat × Nat)) (K : Nat),
      applyEvsV c b B evs cs = some (cs', L, ids) → (∀ z, Listed ν L z → V z) →
      Reached σ As₀ V k c.abs (layers ν cs) K → Reached σ As₀ V k c.abs (layers ν cs') (K + ins ν ids)
| [], cs, cs', L, ids, K, h, _, hg => by
    simp only [applyEvsV, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hg
  | e :: rest, cs, cs', L, ids, K, h, hV, hg => by
    cases he : applyEvV c b B cs e with
    | none => simp [applyEvsV, he] at h
    | some x =>
      obtain ⟨cs₁, L₁, ids₁⟩ := x
      cases hr : applyEvsV c b B rest cs₁ with
      | none => simp [applyEvsV, he, hr] at h
      | some y =>
        obtain ⟨cs₂, L₂, ids₂⟩ := y
        simp only [applyEvsV, he, hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have g₁ := applyEvV_sound hb ν he (fun z hz => hV z hz.append_left) hg
        have g₂ := solution hb ν rest cs₁ cs₂ L₂ ids₂ _ hr (fun z hz => hV z hz.append_right) g₁
        rw [ins_append, ← Nat.add_assoc]
        exact g₂
