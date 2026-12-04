-- Prove2me | solution 1 for SuccinctArgOWF.Kilian.lemma_5_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:17:29.832783+00:00
-- url     : https://prove2.me/submissions/62c3bc6a-fc1f-42a6-a0ae-f037e4cee504
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fa.hex_87.Def_SuccinctArgOWF_Kilian_Recursive
import Theorems.hex_f9.hex_f8.Thm_SuccinctArgOWF_Kilian_proposition_5_5
import Theorems.hex_7e.hex_e2.Thm_SuccinctArgOWF_Kilian_proposition_5_6

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Mono

open SuccinctArgOWF.Kilian MetaSearch.Heyting

/-! ## Cells of a tape -/

def cell (t : Tape) (i : ℤ) : Sym :=
  if 0 ≤ i then (t.head :: t.right).getD i.toNat none else t.left.getD ((-i).toNat - 1) none

theorem cell_zero (t : Tape) : cell t 0 = t.head := by simp [cell]

def delta : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

theorem cell_write (s : Sym) (t : Tape) (i : ℤ) :
    cell (t.write s) i = if i = 0 then s else cell t i := by
  by_cases h : 0 ≤ i
  · by_cases h0 : i = 0
    · subst h0; simp [cell, Tape.write]
    · have : i.toNat ≠ 0 := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp [cell, Tape.write, h, h0, hn]
  · have h0 : i ≠ 0 := by omega
    simp [cell, Tape.write, h, h0]

theorem cell_pos (t : Tape) (n : ℕ) : cell t (n : ℤ) = (t.head :: t.right).getD n none := by
  simp [cell]

theorem cell_neg (t : Tape) (n : ℕ) : cell t (-(n : ℤ) - 1) = t.left.getD n none := by
  have h : ¬ (0 : ℤ) ≤ -(n : ℤ) - 1 := by omega
  have e : (-(-(n : ℤ) - 1)).toNat - 1 = n := by omega
  simp only [cell, if_neg h, e]

theorem int_cases' (i : ℤ) : (∃ n : ℕ, i = (n : ℤ)) ∨ (∃ n : ℕ, i = -(n : ℤ) - 1) := by
  by_cases h : 0 ≤ i
  · exact Or.inl ⟨i.toNat, by omega⟩
  · exact Or.inr ⟨(-i).toNat - 1, by omega⟩

theorem cell_move (d : Dir) (t : Tape) (i : ℤ) : cell (t.move d) i = cell t (i + delta d) := by
  obtain ⟨l, h, r⟩ := t
  cases d
  · -- left
    have key : ∀ (a : Sym) (l' : List Sym), (∀ n, l.getD n none = (a :: l').getD n none) →
        cell ⟨l', a, h :: r⟩ i = cell ⟨l, h, r⟩ (i + -1) := by
      intro a l' hl
      rcases int_cases' i with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · cases n with
        | zero =>
          have e : ((0 : ℕ) : ℤ) + -1 = -((0 : ℕ) : ℤ) - 1 := by omega
          rw [e, cell_neg, cell_pos]
          exact (hl 0).symm ▸ rfl
        | succ n =>
          have e : ((n + 1 : ℕ) : ℤ) + -1 = (n : ℤ) := by omega
          rw [e, cell_pos, cell_pos]
          rfl
      · have e : -(n : ℤ) - 1 + -1 = -((n + 1 : ℕ) : ℤ) - 1 := by omega
        rw [e, cell_neg, cell_neg]
        exact (hl (n + 1)).symm ▸ rfl
    cases l with
    | nil =>
      exact key none [] (fun n => by cases n <;> simp)
    | cons a l => exact key a l (fun n => rfl)
  · simp [Tape.move, delta]
  · -- right
    have key : ∀ (a : Sym) (r' : List Sym), (∀ n, r.getD n none = (a :: r').getD n none) →
        cell ⟨h :: l, a, r'⟩ i = cell ⟨l, h, r⟩ (i + 1) := by
      intro a r' hr
      rcases int_cases' i with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
        rw [e, cell_pos, cell_pos]
        exact (hr n).symm ▸ rfl
      · cases n with
        | zero =>
          have e : -((0 : ℕ) : ℤ) - 1 + 1 = ((0 : ℕ) : ℤ) := by omega
          rw [e, cell_neg, cell_pos]
          rfl
        | succ n =>
          have e : -((n + 1 : ℕ) : ℤ) - 1 + 1 = -(n : ℤ) - 1 := by omega
          rw [e, cell_neg, cell_neg]
          rfl
    cases r with
    | nil => exact key none [] (fun n => by cases n <;> simp)
    | cons a r => exact key a r (fun n => rfl)

theorem cell_ofString (x : Str) (i : ℤ) :
    cell (Tape.ofString x) i = if 0 ≤ i then (x.map some).getD i.toNat none else none := by
  cases x with
  | nil =>
    unfold cell Tape.ofString
    split
    · cases i.toNat <;> simp
    · simp
  | cons b x =>
    unfold cell Tape.ofString
    split <;> simp

/-! ## Outputs -/

theorem bub_congr : ∀ (l l' : List Sym), (∀ n, l.getD n none = l'.getD n none) →
    bitsUntilBlank l = bitsUntilBlank l' := by
  intro l
  induction l with
  | nil =>
    intro l' h
    have h0 := h 0
    cases l' with
    | nil => rfl
    | cons a l' =>
      simp at h0
      subst h0
      rfl
  | cons a l ih =>
    intro l' h
    have h0 := h 0
    cases l' with
    | nil =>
      simp at h0
      subst h0
      rfl
    | cons b l' =>
      simp at h0
      subst h0
      cases a with
      | none => rfl
      | some v =>
        simp only [bitsUntilBlank]
        rw [ih l' (fun n => by simpa using h (n + 1))]

theorem bub_window : ∀ (N : ℕ) (l l' : List Sym), (∀ n ≤ N, l.getD n none = l'.getD n none) →
    l.getD N none = none → bitsUntilBlank l = bitsUntilBlank l' := by
  intro N
  induction N with
  | zero =>
    intro l l' h h0
    have h' := h 0 (le_refl _)
    rw [h0] at h'
    cases l with
    | nil =>
      cases l' with
      | nil => rfl
      | cons b l' => simp at h'; subst h'; rfl
    | cons a l =>
      simp at h0; subst h0
      cases l' with
      | nil => rfl
      | cons b l' => simp at h'; subst h'; rfl
  | succ N ih =>
    intro l l' h h0
    have h' := h 0 (Nat.zero_le _)
    cases l with
    | nil =>
      cases l' with
      | nil => rfl
      | cons b l' => simp at h'; subst h'; rfl
    | cons a l =>
      cases l' with
      | nil => simp at h'; subst h'; rfl
      | cons b l' =>
        simp at h'; subst h'
        cases a with
        | none => rfl
        | some v =>
          simp only [bitsUntilBlank]
          rw [ih l l' (fun n hn => by simpa using h (n + 1) (by omega)) (by simpa using h0)]

theorem output_congr (t t' : Tape) (h : ∀ i, cell t i = cell t' i) : t.output = t'.output := by
  unfold Tape.output
  exact bub_congr _ _ (fun n => by simpa only [cell_pos] using h (n : ℤ))

theorem output_window (t t' : Tape) (W : ℕ) (h : ∀ i ≤ (W : ℤ), cell t i = cell t' i)
    (h0 : cell t W = none) : t.output = t'.output := by
  unfold Tape.output
  exact bub_window W _ _ (fun n hn => by
    simpa only [cell_pos] using h (n : ℤ) (by exact_mod_cast hn)) (by simpa only [cell_pos] using h0)

theorem output_head_none (t : Tape) (h : t.head = none) : t.output = [] := by
  unfold Tape.output; rw [h]; rfl

/-! ## Runs -/

theorem runFor_add (M : Machine) : ∀ (a b : ℕ) (c : Config), M.runFor (a + b) c = M.runFor b (M.runFor a c) := by
  intro a
  induction a with
  | zero => intro b c; simp [Machine.runFor]
  | succ a ih =>
    intro b c
    rw [Nat.add_right_comm]
    cases h : M.step c with
    | none =>
      simp only [Machine.runFor, h]
      cases b with
      | zero => rfl
      | succ b => simp only [Machine.runFor, h]
    | some c' =>
      simp only [Machine.runFor, h]
      exact ih b c'

theorem runFor_succ_of_step (M : Machine) (c c' : Config) (h : M.step c = some c') (k : ℕ) :
    M.runFor (k + 1) c = M.runFor k c' := by
  simp only [Machine.runFor, h]

theorem runFor_halted (M : Machine) (c : Config) (h : M.step c = none) (k : ℕ) : M.runFor k c = c := by
  cases k with
  | zero => rfl
  | succ k => simp only [Machine.runFor, h]

/-! ## Simulation relation -/

def tp (c : Config) (j : ℕ) : Tape := c.tapes.getD j Tape.blank

structure Sim (m K off : ℕ) (flag : Bool) (W : ℤ) (c c' : Config) : Prop where
  st : c'.state = c.state + off
  len : c.tapes.length = m + 1
  len' : c'.tapes.length = K + 1
  mK : m ≤ K
  eqv : ∀ j ≤ m, j ≠ 2 → ∀ i, cell (tp c j) i = cell (tp c' j) i
  win : 2 ≤ m → ∀ i ≤ W, cell (tp c 2) i = cell (tp c' 2) i
  blank : flag = true → 2 ≤ m → cell (tp c' 2) (W + 1) = none ∧ ∀ i ≥ W + 1, cell (tp c 2) i = none
  extra : ∀ j, m < j → j ≤ K → (tp c' j).head = none

theorem tp_head (c : Config) (j : ℕ) (hj : j < c.tapes.length) :
    (tp c j).head = (c.tapes[j]).head := by
  unfold tp; rw [List.getD_eq_getElem _ _ hj]

theorem Sim.heads {m K off : ℕ} {flag : Bool} {W : ℤ} {c c' : Config}
    (h : Sim m K off flag W c c') (hW : 0 ≤ W) :
    c'.tapes.map Tape.head = c.tapes.map Tape.head ++ List.replicate (K - m) none := by
  have hmK := h.mK
  apply List.ext_getElem
  · simp [h.len, h.len']; omega
  · intro j h1 h2
    simp [h.len'] at h1
    rw [List.getElem_map]
    have h1' : j < c'.tapes.length := by rw [h.len']; omega
    rw [← tp_head c' j h1']
    by_cases hj : j ≤ m
    · rw [List.getElem_append_left (by simp [h.len]; omega), List.getElem_map]
      rw [← tp_head c j (by rw [h.len]; omega), ← cell_zero, ← cell_zero]
      by_cases hj2 : j = 2
      · subst hj2
        exact (h.win hj 0 hW).symm
      · exact (h.eqv j hj hj2 0).symm
    · rw [List.getElem_append_right (by simp [h.len]; omega), List.getElem_replicate]
      exact h.extra j (by omega) (by omega)

/-- The effect of a rule on a tape list. -/
def act (r : Rule) (ts : List Tape) : List Tape :=
  ts.mapIdx fun i t => (t.write (r.write.getD i t.head)).move (r.move.getD i Dir.stay)

theorem step_eq (M : Machine) (c : Config) :
    M.step c = (M.findRule c).map fun r => ⟨r.q', act r c.tapes⟩ := rfl

theorem tp_act (r : Rule) (c : Config) (q : ℕ) (j : ℕ) (hj : j < c.tapes.length) :
    tp ⟨q, act r c.tapes⟩ j =
      ((tp c j).write (r.write.getD j (tp c j).head)).move (r.move.getD j Dir.stay) := by
  unfold tp act
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
    List.getElem_mapIdx]

theorem cell_act (r : Rule) (c : Config) (q : ℕ) (j : ℕ) (hj : j < c.tapes.length) (i : ℤ) :
    cell (tp ⟨q, act r c.tapes⟩ j) i =
      if i + delta (r.move.getD j Dir.stay) = 0 then r.write.getD j (tp c j).head
      else cell (tp c j) (i + delta (r.move.getD j Dir.stay)) := by
  rw [tp_act r c q j hj, cell_move, cell_write]

/-- A rule `r` of `M` and a rule `r'` of the simulating machine acting alike. -/
structure RuleSim (m K off : ℕ) (r r' : Rule) : Prop where
  q' : r'.q' = r.q' + off
  wr : ∀ j ≤ m, ∀ d, r'.write.getD j d = r.write.getD j d
  mv : ∀ j ≤ m, r'.move.getD j Dir.stay = r.move.getD j Dir.stay
  wr_extra : ∀ j, m < j → j ≤ K → ∀ d, r'.write.getD j d = d
  mv_extra : ∀ j, m < j → j ≤ K → r'.move.getD j Dir.stay = Dir.stay

theorem delta_le (d : Dir) : delta d ≤ 1 ∧ -1 ≤ delta d := by cases d <;> decide

theorem Sim.act_sim {m K off : ℕ} {flag : Bool} {W : ℤ} {c c' : Config} {r r' : Rule}
    (h : Sim m K off flag W c c') (hr : RuleSim m K off r r') (hW : 0 ≤ W) :
    Sim m K off flag (W - delta (r.move.getD 2 Dir.stay)) ⟨r.q', act r c.tapes⟩
      ⟨r'.q', act r' c'.tapes⟩ := by
  have hmK := h.mK
  have hd := delta_le (r.move.getD 2 Dir.stay)
  have hlt : ∀ j ≤ m, j < c.tapes.length := fun j hj => by rw [h.len]; omega
  have hlt' : ∀ j ≤ K, j < c'.tapes.length := fun j hj => by rw [h.len']; omega
  refine ⟨hr.q', by simp [act, h.len], by simp [act, h.len'], h.mK, ?_, ?_, ?_, ?_⟩
  · intro j hj hj2 i
    rw [cell_act r c _ j (hlt j hj), cell_act r' c' _ j (hlt' j (le_trans hj hmK)), hr.mv j hj,
      hr.wr j hj]
    have e : (tp c' j).head = (tp c j).head := by
      rw [← cell_zero, ← cell_zero]; exact (h.eqv j hj hj2 0).symm
    rw [e, h.eqv j hj hj2]
  · intro hm i hi
    rw [cell_act r c _ 2 (hlt 2 hm), cell_act r' c' _ 2 (hlt' 2 (le_trans hm hmK)), hr.mv 2 hm,
      hr.wr 2 hm]
    have e : (tp c' 2).head = (tp c 2).head := by
      rw [← cell_zero, ← cell_zero]; exact (h.win hm 0 hW).symm
    rw [e, h.win hm _ (by omega)]
  · intro hf hm
    obtain ⟨hb1, hb2⟩ := h.blank hf hm
    constructor
    · rw [cell_act r' c' _ 2 (hlt' 2 (le_trans hm hmK)), hr.mv 2 hm]
      have e : W - delta (r.move.getD 2 Dir.stay) + 1 + delta (r.move.getD 2 Dir.stay) = W + 1 := by
        ring
      rw [e, if_neg (by omega), hb1]
    · intro i hi
      rw [cell_act r c _ 2 (hlt 2 hm), if_neg (by omega), hb2 _ (by omega)]
  · intro j hj hjK
    have hj' : j < c'.tapes.length := hlt' j hjK
    rw [tp_act r' c' _ j hj', hr.mv_extra j hj hjK, hr.wr_extra j hj hjK]
    simpa [Tape.move, Tape.write] using h.extra j hj hjK

/-- `M'` simulates `M` rule for rule on related configurations. -/
def Simulates (M M' : Machine) (m K off : ℕ) : Prop :=
  ∀ (flag : Bool) (W : ℤ) (c c' : Config), Sim m K off flag W c c' → 0 ≤ W →
    (M.findRule c = none ∧ M'.findRule c' = none) ∨
      ∃ r r', M.findRule c = some r ∧ M'.findRule c' = some r' ∧ RuleSim m K off r r'

theorem sim_run {M M' : Machine} {m K off : ℕ} (hs : Simulates M M' m K off) (flag : Bool) :
    ∀ (k : ℕ) (W : ℤ) (c c' : Config), Sim m K off flag W c c' → (k : ℤ) ≤ W + 1 →
      ∃ W', W - k ≤ W' ∧ Sim m K off flag W' (M.runFor k c) (M'.runFor k c') := by
  intro k
  induction k with
  | zero =>
    intro W c c' h _
    exact ⟨W, by simp, h⟩
  | succ k ih =>
    intro W c c' h hk
    have hW : 0 ≤ W := by push_cast at hk; omega
    rcases hs flag W c c' h hW with ⟨h1, h2⟩ | ⟨r, r', h1, h2, hr⟩
    · rw [runFor_halted M c (by rw [step_eq, h1]; rfl), runFor_halted M' c' (by rw [step_eq, h2]; rfl)]
      exact ⟨W, by omega, h⟩
    · have e1 : M.step c = some ⟨r.q', act r c.tapes⟩ := by rw [step_eq, h1]; rfl
      have e2 : M'.step c' = some ⟨r'.q', act r' c'.tapes⟩ := by rw [step_eq, h2]; rfl
      rw [runFor_succ_of_step M _ _ e1, runFor_succ_of_step M' _ _ e2]
      have hd := delta_le (r.move.getD 2 Dir.stay)
      obtain ⟨W', hW', hsim⟩ := ih _ _ _ (h.act_sim hr hW) (by push_cast at hk ⊢; omega)
      refine ⟨W', ?_, hsim⟩
      push_cast at hk ⊢
      omega

end SuccinctArgOWF.Kilian.Dev.Mono
end

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Mono

open SuccinctArgOWF.Kilian MetaSearch.Heyting

/-! ## The truncating machine -/

def syms : List Sym := [none, some false, some true]

theorem mem_syms (s : Sym) : s ∈ syms := by
  rcases s with _ | b
  · simp [syms]
  · cases b <;> simp [syms]

/-- (state, heads of tapes 0..3) -/
abbrev Key := ℕ × Sym × Sym × Sym × Sym

def keys : List Key :=
  [0, 1, 2, 3].flatMap fun q => syms.flatMap fun x0 => syms.flatMap fun x1 =>
    syms.flatMap fun x2 => syms.map fun x3 => (q, x0, x1, x2, x3)

theorem mem_keys (q : ℕ) (hq : q < 4) (x0 x1 x2 x3 : Sym) : (q, x0, x1, x2, x3) ∈ keys := by
  unfold keys
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  refine ⟨q, ?_, x0, mem_syms _, x1, mem_syms _, x2, mem_syms _, x3, mem_syms _, rfl, rfl, rfl, rfl, rfl⟩
  simp; omega

def parkDir (m i : ℕ) : Dir := if m < i then Dir.left else Dir.stay

/-- (new state, writes on tapes 2, 3, moves on tapes 0..3) -/
def actKey (m : ℕ) : Key → Option (ℕ × Sym × Sym × List Dir)
  | (0, _, _, x2, some true) => some (0, x2, none, [.stay, .stay, .right, .right])
  | (0, _, _, x2, some false) => some (1, x2, none, [.stay, .stay, .stay, .right])
  | (1, _, _, _, x3) => some (2, none, x3, [.stay, .stay, .left, .stay])
  | (2, _, _, some b, x3) => some (2, some b, x3, [.stay, .stay, .left, .stay])
  | (2, _, _, none, x3) => some (3, none, x3, [.stay, .stay, .right, .stay])
  | (3, _, _, x2, x3) => some (4, x2, x3, [.stay, parkDir m 1, parkDir m 2, parkDir m 3])
  | _ => none

def mkRule (m K : ℕ) (k : Key) : Option Rule :=
  (actKey m k).map fun a =>
    { q := k.1
      read := [k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2] ++ List.replicate (K - 3) none
      q' := a.1
      write := [k.2.1, k.2.2.1, a.2.1, a.2.2.1]
      move := a.2.2.2 }

def prepRules (m K : ℕ) : List Rule := keys.filterMap (mkRule m K)

def liftRule (m K : ℕ) (r : Rule) : Rule :=
  { q := r.q + 4
    read := r.read ++ List.replicate (K - m) none
    q' := r.q' + 4
    write := r.write.take (m + 1)
    move := r.move.take (m + 1) }

def liftRules (m K : ℕ) (rs : List Rule) : List Rule :=
  (rs.filter fun r => decide (r.read.length = m + 1)).map (liftRule m K)

def trunc (M : Machine) : Machine :=
  { numTapes := max M.numTapes 3
    rules := prepRules M.numTapes (max M.numTapes 3) ++
      liftRules M.numTapes (max M.numTapes 3) M.rules }

/-! ### Rule lookup -/

theorem find_prep_aux (m K : ℕ) (c : Config) (k0 : Key)
    (h : ∀ (k : Key) (r : Rule), mkRule m K k = some r →
      (r.q = c.state ∧ r.read = c.tapes.map Tape.head ↔ k = k0)) :
    ∀ L : List Key, k0 ∈ L →
      (L.filterMap (mkRule m K)).find? (fun r => decide (r.q = c.state ∧ r.read = c.tapes.map Tape.head))
        = mkRule m K k0 ∨ mkRule m K k0 = none := by
  intro L
  induction L with
  | nil => simp
  | cons k L ih =>
    intro hk
    by_cases e : k = k0
    · subst e
      cases hr : mkRule m K k with
      | none => exact Or.inr rfl
      | some r =>
        refine Or.inl ?_
        rw [List.filterMap_cons_some hr, List.find?_cons_of_pos]
        simpa using (h k r hr).2 rfl
    · have hk' : k0 ∈ L := by
        rcases List.mem_cons.1 hk with h' | h'
        · exact absurd h'.symm e
        · exact h'
      rcases ih hk' with h1 | h1
      · refine Or.inl ?_
        cases hr : mkRule m K k with
        | none => rw [List.filterMap_cons_none hr]; exact h1
        | some r =>
          rw [List.filterMap_cons_some hr, List.find?_cons_of_neg]
          · exact h1
          · simp only [decide_eq_true_eq]
            intro hh
            exact e ((h k r hr).1 hh)
      · exact Or.inr h1

/-- A configuration of the truncating machine with tapes 0..3 explicit. -/
def pc (K q : ℕ) (T0 T1 T2 T3 : Tape) : Config :=
  ⟨q, [T0, T1, T2, T3] ++ List.replicate (K - 3) Tape.blank⟩

theorem prep_step (M : Machine) (q : ℕ) (hq : q < 4) (T0 T1 T2 T3 : Tape)
    (a : ℕ × Sym × Sym × List Dir)
    (ha : actKey M.numTapes (q, T0.head, T1.head, T2.head, T3.head) = some a)
    (hlen : a.2.2.2.length = 4) :
    (trunc M).step (pc (max M.numTapes 3) q T0 T1 T2 T3) =
      some (pc (max M.numTapes 3) a.1 (T0.move (a.2.2.2.getD 0 .stay)) (T1.move (a.2.2.2.getD 1 .stay))
        ((T2.write a.2.1).move (a.2.2.2.getD 2 .stay))
        ((T3.write a.2.2.1).move (a.2.2.2.getD 3 .stay))) := by
  set m := M.numTapes with hm
  set K := max m 3 with hK
  set k0 : Key := (q, T0.head, T1.head, T2.head, T3.head) with hk0
  have hmk : mkRule m K k0 = some
      { q := q
        read := [T0.head, T1.head, T2.head, T3.head] ++ List.replicate (K - 3) none
        q' := a.1
        write := [T0.head, T1.head, a.2.1, a.2.2.1]
        move := a.2.2.2 } := by
    unfold mkRule
    rw [ha]
    rfl
  have hfind : (trunc M).findRule (pc K q T0 T1 T2 T3) = mkRule m K k0 := by
    unfold Machine.findRule trunc
    simp only [← hm, ← hK]
    rw [List.find?_append]
    have := find_prep_aux m K (pc K q T0 T1 T2 T3) k0 (fun k r hr => by
      unfold mkRule at hr
      obtain ⟨a', _, rfl⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨q1, y0, y1, y2, y3⟩ := k
      simp [pc, hk0, Tape.blank]) keys (mem_keys q hq _ _ _ _)
    rcases this with h1 | h1
    · unfold prepRules
      rw [h1, hmk]
      rfl
    · rw [hmk] at h1; exact absurd h1 (by simp)
  rw [step_eq, hfind, hmk]
  simp only [Option.map_some, Option.some.injEq]
  unfold pc act
  simp only [Config.mk.injEq, true_and]
  obtain ⟨d0, d1, d2, d3, hd⟩ : ∃ d0 d1 d2 d3, a.2.2.2 = [d0, d1, d2, d3] := by
    match a.2.2.2, hlen with
    | [d0, d1, d2, d3], _ => exact ⟨d0, d1, d2, d3, rfl⟩
  rw [hd]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_mapIdx]
    have hw : ∀ (t : Tape), t.write t.head = t := fun t => by cases t; rfl
    match i with
    | 0 => simp [hw]
    | 1 => simp [hw]
    | 2 => simp
    | 3 => simp
    | n + 4 =>
      simp [Tape.move, hw]

/-! ### The preparation run -/

/-- The loop erasing the `1^t` prefix of the advice while walking right on tape 2. -/
theorem loop (M : Machine) (T0 T1 : Tape) (α : Str) :
    ∀ (n : ℕ) (T2 T3 : Tape),
      (∀ i : ℤ, 0 ≤ i → cell T3 i = ((List.replicate n true ++ false :: α).map some).getD i.toNat none) →
      (∀ i : ℤ, i < 0 → cell T3 i = none) →
      ∃ T2' T3' : Tape,
        (trunc M).runFor (n + 1) (pc (max M.numTapes 3) 0 T0 T1 T2 T3) =
          pc (max M.numTapes 3) 1 T0 T1 T2' T3' ∧
        (∀ i, cell T2' i = cell T2 (i + n)) ∧
        (∀ i : ℤ, 0 ≤ i → cell T3' i = (α.map some).getD i.toNat none) ∧
        (∀ i : ℤ, i < 0 → cell T3' i = none) := by
  intro n
  induction n with
  | zero =>
    intro T2 T3 hpos hneg
    have h3 : T3.head = some false := by
      have := hpos 0 (le_refl _)
      rw [cell_zero] at this
      simpa using this
    have hstep := prep_step M 0 (by omega) T0 T1 T2 T3
      (1, T2.head, none, [.stay, .stay, .stay, .right])
      (by rw [h3]; rfl) rfl
    have hw : T2.write T2.head = T2 := by cases T2; rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, Tape.move, hw] at hstep
    refine ⟨T2, (T3.write none).move .right, ?_, by simp, ?_, ?_⟩
    · rw [runFor_succ_of_step _ _ _ hstep]; rfl
    · intro i hi
      rw [cell_move, cell_write, if_neg (by simp [delta]; omega), hpos _ (by simp [delta]; omega)]
      have e : (i + delta .right).toNat = i.toNat + 1 := by simp [delta]; omega
      rw [e]; simp
    · intro i hi
      rw [cell_move, cell_write]
      split
      · rfl
      · rename_i h
        simp [delta] at h ⊢
        exact hneg _ (by omega)
  | succ n ih =>
    intro T2 T3 hpos hneg
    have h3 : T3.head = some true := by
      have := hpos 0 (le_refl _)
      rw [cell_zero] at this
      simpa [List.replicate_succ] using this
    have hstep := prep_step M 0 (by omega) T0 T1 T2 T3
      (0, T2.head, none, [.stay, .stay, .right, .right])
      (by rw [h3]; rfl) rfl
    have hw : T2.write T2.head = T2 := by cases T2; rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, hw] at hstep
    have e0 : T0.move .stay = T0 := rfl
    have e1 : T1.move .stay = T1 := rfl
    rw [e0, e1] at hstep
    obtain ⟨T2', T3', hrun, h2, hp, hn⟩ := ih (T2.move .right) ((T3.write none).move .right)
      (fun i hi => by
        rw [cell_move, cell_write, if_neg (by simp [delta]; omega), hpos _ (by simp [delta]; omega)]
        have e : (i + delta .right).toNat = i.toNat + 1 := by simp [delta]; omega
        rw [e]; simp [List.replicate_succ])
      (fun i hi => by
        rw [cell_move, cell_write]
        split
        · rfl
        · rename_i h
          simp [delta] at h ⊢
          exact hneg _ (by omega))
    refine ⟨T2', T3', ?_, ?_, hp, hn⟩
    · rw [runFor_succ_of_step _ _ _ hstep]; exact hrun
    · intro i
      rw [h2, cell_move]
      congr 1
      simp [delta]; omega

/-- The walk back to the left end of tape 2. -/
theorem walk (M : Machine) (T0 T1 T3 : Tape) :
    ∀ (n : ℕ) (T2 : Tape),
      (∀ i : ℤ, -(n : ℤ) < i → i ≤ 0 → cell T2 i ≠ none) → cell T2 (-(n : ℤ)) = none →
      ∃ T2' : Tape,
        (trunc M).runFor (n + 1) (pc (max M.numTapes 3) 2 T0 T1 T2 T3) =
          pc (max M.numTapes 3) 3 T0 T1 T2' T3 ∧
        (∀ i, cell T2' i = cell T2 (i - n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro T2 _ h0
    have h2 : T2.head = none := by rw [← cell_zero]; simpa using h0
    have hstep := prep_step M 2 (by omega) T0 T1 T2 T3
      (3, none, T3.head, [.stay, .stay, .right, .stay])
      (by rw [h2]; rfl) rfl
    have hw : T3.write T3.head = T3 := by cases T3; rfl
    have hw2 : T2.write none = T2 := by rw [← h2]; cases T2; rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, hw, hw2] at hstep
    refine ⟨T2.move .right, ?_, ?_⟩
    · rw [runFor_succ_of_step _ _ _ hstep]; rfl
    · intro i
      rw [cell_move]
      congr 1
      simp [delta]
  | succ n ih =>
    intro T2 hne h0
    obtain ⟨b, h2⟩ : ∃ b, T2.head = some b := by
      have := hne 0 (by omega) (le_refl _)
      rw [cell_zero] at this
      exact Option.ne_none_iff_exists'.1 this
    have hstep := prep_step M 2 (by omega) T0 T1 T2 T3
      (2, some b, T3.head, [.stay, .stay, .left, .stay])
      (by rw [h2]; rfl) rfl
    have hw : T3.write T3.head = T3 := by cases T3; rfl
    have hw2 : T2.write (some b) = T2 := by rw [← h2]; cases T2; rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ, hw, hw2] at hstep
    have e0 : T0.move .stay = T0 := rfl
    have e1 : T1.move .stay = T1 := rfl
    have e3 : T3.move .stay = T3 := rfl
    rw [e0, e1, e3] at hstep
    obtain ⟨T2', hrun, hc⟩ := ih (T2.move .left)
      (fun i h1 h1' => by
        rw [cell_move]
        simp only [delta]
        exact hne _ (by push_cast; omega) (by omega))
      (by
        rw [cell_move]
        simp only [delta]
        have e : -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e]; exact h0)
    refine ⟨T2', ?_, ?_⟩
    · rw [runFor_succ_of_step _ _ _ hstep]; exact hrun
    · intro i
      rw [hc, cell_move]
      congr 1
      simp [delta]; omega

end SuccinctArgOWF.Kilian.Dev.Mono
end

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Mono

open SuccinctArgOWF.Kilian MetaSearch.Heyting

theorem simulates_self (M : Machine) : Simulates M M M.numTapes M.numTapes 0 := by
  intro flag W c c' h hW
  have hh := h.heads hW
  simp at hh
  have e : M.findRule c' = M.findRule c := by
    unfold Machine.findRule
    rw [h.st, hh]; simp
  rw [e]
  cases M.findRule c with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some r =>
    exact Or.inr ⟨r, r, rfl, rfl, ⟨by simp, fun _ _ _ => rfl, fun _ _ => rfl,
      fun j h1 h2 => by omega, fun j h1 h2 => by omega⟩⟩

theorem find_lift (m K : ℕ) (c c' : Config) (hst : c'.state = c.state + 4)
    (hheads : c'.tapes.map Tape.head = c.tapes.map Tape.head ++ List.replicate (K - m) none)
    (hlen : (c.tapes.map Tape.head).length = m + 1) (rs : List Rule) :
    (liftRules m K rs).find? (fun r => decide (r.q = c'.state ∧ r.read = c'.tapes.map Tape.head)) =
      (rs.find? (fun r => decide (r.q = c.state ∧ r.read = c.tapes.map Tape.head))).map (liftRule m K) := by
  have key : ∀ r : Rule, (liftRule m K r).q = c'.state ∧ (liftRule m K r).read = c'.tapes.map Tape.head ↔
      r.q = c.state ∧ r.read = c.tapes.map Tape.head := by
    intro r
    unfold liftRule
    rw [hst, hheads]
    simp [List.append_left_inj]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold liftRules at ih ⊢
    by_cases hl : r.read.length = m + 1
    · rw [List.filter_cons_of_pos (by simpa using hl), List.map_cons]
      by_cases hm : r.q = c.state ∧ r.read = c.tapes.map Tape.head
      · rw [List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using (key r).2 hm),
          List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using hm)]
        rfl
      · rw [List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using fun h => hm ((key r).1 h)),
          List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using hm)]
        exact ih
    · rw [List.filter_cons_of_neg (by simpa using hl), List.find?_cons_of_neg (a := r) (p := fun r : Rule =>
          decide (r.q = c.state ∧ r.read = c.tapes.map Tape.head))]
      · exact ih
      · simp only [decide_eq_true_eq, not_and]
        intro _ h
        exact hl (by rw [h]; exact hlen)

theorem simulates_trunc (M : Machine) :
    Simulates M (trunc M) M.numTapes (max M.numTapes 3) 4 := by
  intro flag W c c' h hW
  have hh := h.heads hW
  have hprep : (prepRules M.numTapes (max M.numTapes 3)).find?
      (fun r => decide (r.q = c'.state ∧ r.read = c'.tapes.map Tape.head)) = none := by
    rw [List.find?_eq_none]
    intro r hr
    unfold prepRules at hr
    obtain ⟨k, hk, he⟩ := List.mem_filterMap.1 hr
    unfold mkRule at he
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.1 he
    have : k.1 < 4 := by
      unfold keys at hk
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨q, hq, _, _, _, _, _, _, _, _, rfl⟩ := hk
      simp at hq ⊢; omega
    simp only [decide_eq_true_eq, not_and]
    intro hq
    rw [h.st] at hq; omega
  have e : (trunc M).findRule c' = (M.findRule c).map (liftRule M.numTapes (max M.numTapes 3)) := by
    unfold Machine.findRule trunc
    simp only
    rw [List.find?_append, hprep, Option.none_or]
    exact find_lift _ _ c c' h.st hh (by simp [h.len]) _
  rw [e]
  cases M.findRule c with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some r =>
    refine Or.inr ⟨r, _, rfl, rfl, ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj d
      simp [liftRule, List.getD_eq_getElem?_getD, show j < M.numTapes + 1 by omega]
    · intro j hj
      simp [liftRule, List.getD_eq_getElem?_getD, show j < M.numTapes + 1 by omega]
    · intro j hj _ d
      simp [liftRule, List.getD_eq_getElem?_getD, show ¬ j < M.numTapes + 1 by omega]
    · intro j hj _
      simp [liftRule, List.getD_eq_getElem?_getD, show ¬ j < M.numTapes + 1 by omega]

/-! ## Start configurations -/

theorem startOn_tp (M : Machine) (ins : List Str) (j : ℕ) (hj : j ≤ M.numTapes) :
    tp (startOn M ins) j = Tape.ofString (ins.getD j []) := by
  unfold tp startOn
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem startOn_trunc (M : Machine) (a b c d : Str) :
    startOn (trunc M) [a, b, c, d] =
      pc (max M.numTapes 3) 0 (Tape.ofString a) (Tape.ofString b) (Tape.ofString c) (Tape.ofString d) := by
  unfold startOn pc trunc
  simp only [Config.mk.injEq]
  refine ⟨trivial, ?_⟩
  apply List.ext_getElem
  · simp <;> omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 => simp [Tape.ofString, Tape.blank]

theorem pc_tp (K q : ℕ) (T0 T1 T2 T3 : Tape) :
    tp (pc K q T0 T1 T2 T3) 0 = T0 ∧ tp (pc K q T0 T1 T2 T3) 1 = T1 ∧
    tp (pc K q T0 T1 T2 T3) 2 = T2 ∧ tp (pc K q T0 T1 T2 T3) 3 = T3 ∧
    ∀ j, 4 ≤ j → tp (pc K q T0 T1 T2 T3) j = Tape.blank := by
  refine ⟨rfl, rfl, rfl, rfl, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 4 := ⟨j - 4, by omega⟩
  unfold tp pc
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem ofString_neg (x : Str) (i : ℤ) (hi : i < 0) : cell (Tape.ofString x) i = none := by
  rw [cell_ofString, if_neg (by omega)]

theorem ofString_big (x : Str) (i : ℤ) (hi : (x.length : ℤ) ≤ i) : cell (Tape.ofString x) i = none := by
  rw [cell_ofString, if_pos (by omega)]
  rw [List.getD_eq_default]
  simp; omega

theorem ofString_take (x : Str) (t : ℕ) (i : ℤ) (hi : i < t) :
    cell (Tape.ofString (x.take t)) i = cell (Tape.ofString x) i := by
  rw [cell_ofString, cell_ofString]
  split
  · rename_i h
    have : i.toNat < t := by omega
    simp [List.getD_eq_getElem?_getD, this]
  · rfl

/-! ## The preparation run -/

theorem prep_run (M : Machine) (st msg ω' α : Str) (t : ℕ) (ht : 1 ≤ t) (hω : t < ω'.length) :
    ∃ (n : ℕ) (c' : Config), n ≤ 2 * t + 10 ∧
      (trunc M).runFor n (startOn (trunc M) [st, msg, ω', List.replicate t true ++ false :: α]) = c' ∧
      Sim M.numTapes (max M.numTapes 3) 4 true ((t : ℤ) - 1) (startOn M [st, msg, ω'.take t, α]) c' := by
  set m := M.numTapes with hm
  set K := max m 3 with hK
  set α' := List.replicate t true ++ false :: α with hα
  rw [startOn_trunc]
  obtain ⟨T2, T3, hloop, h2, h3p, h3n⟩ := loop M (Tape.ofString st) (Tape.ofString msg) α t
    (Tape.ofString ω') (Tape.ofString α')
    (fun i hi => by rw [cell_ofString, if_pos hi])
    (fun i hi => ofString_neg _ _ hi)
  rw [← hm, ← hK] at hloop
  have hw3 : T3.write T3.head = T3 := by cases T3; rfl
  have hstep1 := prep_step M 1 (by omega) (Tape.ofString st) (Tape.ofString msg) T2 T3
    (2, none, T3.head, [.stay, .stay, .left, .stay]) (by rfl) rfl
  rw [← hm, ← hK] at hstep1
  simp only [List.getD_cons_zero, List.getD_cons_succ, hw3] at hstep1
  have e0 : ∀ T : Tape, T.move .stay = T := fun _ => rfl
  rw [e0, e0, e0] at hstep1
  set T2a := (T2.write none).move .left with hT2a
  have h2a : ∀ i : ℤ, cell T2a i = if i = 1 then none else cell (Tape.ofString ω') (i - 1 + t) := by
    intro i
    rw [hT2a, cell_move, cell_write]
    simp only [delta]
    by_cases h : i = 1
    · subst h; simp
    · have h' : ¬ i + -1 = 0 := by omega
      simp only [h', h, if_false]
      rw [h2]
      congr 1
  obtain ⟨T2b, hwalk, h2b⟩ := walk M (Tape.ofString st) (Tape.ofString msg) T3 t T2a
    (fun i h1 h1' => by
      rw [h2a, if_neg (by omega), cell_ofString, if_pos (by omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp)
    (by
      rw [h2a, if_neg (by omega)]
      exact ofString_neg _ _ (by omega))
  rw [← hm, ← hK] at hwalk
  have h2c : ∀ i : ℤ, cell T2b i = if i = t then none else cell (Tape.ofString ω') i := by
    intro i
    rw [h2b, h2a]
    by_cases h : i = (t : ℤ)
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
      congr 1; ring
  have hstep3 := prep_step M 3 (by omega) (Tape.ofString st) (Tape.ofString msg) T2b T3
    (4, T2b.head, T3.head, [.stay, parkDir m 1, parkDir m 2, parkDir m 3]) (by rfl) rfl
  rw [← hm, ← hK] at hstep3
  have hw2 : T2b.write T2b.head = T2b := by cases T2b; rfl
  simp only [List.getD_cons_zero, List.getD_cons_succ, hw3, hw2] at hstep3
  rw [e0] at hstep3
  refine ⟨(t + 1) + (1 + ((t + 1) + 1)), _, by omega, rfl, ?_⟩
  have hrun : (trunc M).runFor ((t + 1) + (1 + ((t + 1) + 1)))
      (pc K 0 (Tape.ofString st) (Tape.ofString msg) (Tape.ofString ω') (Tape.ofString α')) =
      pc K 4 (Tape.ofString st) ((Tape.ofString msg).move (parkDir m 1)) (T2b.move (parkDir m 2))
        (T3.move (parkDir m 3)) := by
    have h1 : (trunc M).runFor 1 (pc K 1 (Tape.ofString st) (Tape.ofString msg) T2 T3) =
        pc K 2 (Tape.ofString st) (Tape.ofString msg) T2a T3 := by
      rw [runFor_succ_of_step _ _ _ hstep1]; rfl
    have h3 : (trunc M).runFor 1 (pc K 3 (Tape.ofString st) (Tape.ofString msg) T2b T3) =
        pc K 4 (Tape.ofString st) ((Tape.ofString msg).move (parkDir m 1)) (T2b.move (parkDir m 2))
          (T3.move (parkDir m 3)) := by
      rw [runFor_succ_of_step _ _ _ hstep3]; rfl
    rw [runFor_add, hloop, runFor_add, h1, runFor_add (trunc M) (t + 1) 1, hwalk, h3]
  rw [hrun]
  have hpark : ∀ (T : Tape) (i : ℕ), i ≤ m → T.move (parkDir m i) = T := by
    intro T i hi
    unfold parkDir
    rw [if_neg (by omega)]
    rfl
  have hparked : ∀ (T : Tape) (i : ℕ), m < i → cell T (-1) = none → (T.move (parkDir m i)).head = none := by
    intro T i hi h
    unfold parkDir
    rw [if_pos hi, ← cell_zero, cell_move]
    simpa [delta] using h
  obtain ⟨p0, p1, p2, p3, p4⟩ := pc_tp K 4 (Tape.ofString st) ((Tape.ofString msg).move (parkDir m 1))
    (T2b.move (parkDir m 2)) (T3.move (parkDir m 3))
  refine ⟨rfl, by simp [startOn, ← hm], by simp [pc]; omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj hj2 i
    rw [startOn_tp M _ j (hm ▸ hj)]
    match j, hj, hj2 with
    | 0, _, _ => rw [p0]; rfl
    | 1, hj, _ => rw [p1, hpark _ _ hj]; rfl
    | 3, hj, _ =>
      rw [p3, hpark _ _ hj]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [cell_ofString]
      split
      · rename_i h; rw [h3p i h]
      · rw [h3n i (by omega)]
    | n + 4, _, _ => rw [p4 _ (by omega)]; simp [Tape.ofString, Tape.blank]
  · intro h2m i hi
    rw [startOn_tp M _ 2 (hm ▸ h2m), p2, hpark _ _ h2m]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [h2c, if_neg (by omega), ofString_take _ _ _ (by omega)]
  · intro _ h2m
    rw [startOn_tp M _ 2 (hm ▸ h2m), p2, hpark _ _ h2m]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    constructor
    · rw [h2c, if_pos (by omega)]
    · intro i hi
      exact ofString_big _ _ (by simp; omega)
  · intro j hj hjK
    match j, hj with
    | 1, hj => rw [p1]; exact hparked _ _ hj (ofString_neg _ _ (by omega))
    | 2, hj =>
      rw [p2]
      refine hparked _ _ hj ?_
      rw [h2c, if_neg (by omega)]
      exact ofString_neg _ _ (by omega)
    | 3, hj => rw [p3]; exact hparked _ _ hj (h3n _ (by omega))
    | n + 4, _ => rw [p4 _ (by omega)]; rfl

end SuccinctArgOWF.Kilian.Dev.Mono
end

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Mono

open SuccinctArgOWF.Kilian MetaSearch.Heyting

/-! ## Halting and time -/

theorem halts_spec (M : Machine) (ins : List Str) (h : Halts M ins) :
    HaltsAt M ins (time M ins) := by
  classical
  unfold time
  rw [dif_pos h]
  exact Nat.find_spec h

theorem time_le_of_haltsAt (M : Machine) (ins : List Str) (s : ℕ) (h : HaltsAt M ins s) :
    time M ins ≤ s := by
  classical
  unfold time
  rw [dif_pos ⟨s, h⟩]
  exact Nat.find_min' _ h

theorem runFor_stable (M : Machine) (c : Config) (a b : ℕ) (h : M.step (M.runFor a c) = none)
    (hab : a ≤ b) : M.runFor b c = M.runFor a c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [runFor_add, runFor_halted _ _ h]

/-- Output component `j` after a run, in terms of halted configurations. -/
theorem out_of_haltsAt (M : Machine) (ins : List Str) (s j : ℕ) (h : HaltsAt M ins s) :
    out M ins j = ((M.runFor s (startOn M ins)).tapes.getD j Tape.blank).output := by
  unfold out outAt
  have ht := halts_spec M ins ⟨s, h⟩
  have hle := time_le_of_haltsAt M ins s h
  unfold HaltsAt at ht h
  rw [runFor_stable M _ _ s ht hle]

/-- Outputs agree on a component when the simulation relation holds with `W' ≥ -1`. -/
theorem sim_output {m K off : ℕ} {flag : Bool} {W : ℤ} {c c' : Config}
    (h : Sim m K off flag W c c') (j : ℕ) (hj : j ≠ 2 ∨ (flag = true ∧ -1 ≤ W)) :
    (c.tapes.getD j Tape.blank).output = (c'.tapes.getD j Tape.blank).output := by
  change (tp c j).output = (tp c' j).output
  by_cases hjm : j ≤ m
  · by_cases hj2 : j = 2
    · subst hj2
      obtain ⟨hf, hW⟩ := hj.resolve_left (by simp)
      obtain ⟨hb1, hb2⟩ := h.blank hf hjm
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = W + 1 := ⟨(W + 1).toNat, by omega⟩
      refine output_window _ _ N (fun i hi => ?_) ?_
      · by_cases hiW : i ≤ W
        · exact h.win hjm i hiW
        · have : i = W + 1 := by omega
          rw [this, hb1, hb2 _ (le_refl _)]
      · rw [hN, hb2 _ (le_refl _)]
    · exact output_congr _ _ (h.eqv j hjm hj2)
  · have e1 : tp c j = Tape.blank := by
      unfold tp
      rw [List.getD_eq_default]
      rw [h.len]; omega
    rw [e1]
    have : (tp c' j).head = none := by
      by_cases hjK : j ≤ K
      · exact h.extra j (by omega) hjK
      · unfold tp
        rw [List.getD_eq_default]
        · rfl
        · rw [h.len']; omega
    rw [output_head_none _ this]
    rfl

/-- Main transfer: if `M` halts on `ins` in `τ` steps and `M'` reaches, after `p` steps, a
configuration related to the start of `M` on `ins` with `τ ≤ W + 1`, then `M'` halts within
`p + τ` steps with the same outputs. -/
theorem transfer (M M' : Machine) (K off : ℕ) (hs : Simulates M M' M.numTapes K off) (flag : Bool)
    (ins ins' : List Str) (p : ℕ) (W : ℤ) (hrel : Sim M.numTapes K off flag W (startOn M ins)
      (M'.runFor p (startOn M' ins'))) (hh : Halts M ins) (hτ : (time M ins : ℤ) ≤ W) :
    Halts M' ins' ∧ time M' ins' ≤ p + time M ins ∧
      ∀ j, (j ≠ 2 ∨ flag = true) → out M ins j = out M' ins' j := by
  set τ := time M ins with hτdef
  have hat := halts_spec M ins hh
  rw [← hτdef] at hat
  obtain ⟨W', hW', hsim⟩ := sim_run hs flag τ W _ _ hrel (by omega)
  have hW0 : 0 ≤ W' := by omega
  have hstop : M'.step (M'.runFor τ (M'.runFor p (startOn M' ins'))) = none := by
    unfold HaltsAt at hat
    rcases hs flag W' _ _ hsim hW0 with ⟨_, h2⟩ | ⟨r, r', h1, _, _⟩
    · rw [step_eq, h2]; rfl
    · rw [step_eq, h1] at hat
      simp at hat
  have hat' : HaltsAt M' ins' (p + τ) := by
    unfold HaltsAt
    rw [runFor_add]
    exact hstop
  refine ⟨⟨_, hat'⟩, time_le_of_haltsAt _ _ _ hat', fun j hj => ?_⟩
  rw [out_of_haltsAt M' ins' (p + τ) j hat', runFor_add]
  unfold out outAt
  rw [← hτdef]
  exact sim_output hsim j (hj.imp id (fun hf => ⟨hf, by omega⟩))

/-- A round invocation: same machine and advice, longer random tape. -/
theorem round_inv (M : Machine) (st msg ω' α : Str) (t : ℕ) (ht : 1 ≤ t) (hω : t ≤ ω'.length)
    (hh : Halts M [st, msg, ω'.take t, α]) (hτ : time M [st, msg, ω'.take t, α] + 1 ≤ t) :
    Halts M [st, msg, ω', α] ∧ time M [st, msg, ω', α] ≤ time M [st, msg, ω'.take t, α] ∧
      out M [st, msg, ω'.take t, α] 0 = out M [st, msg, ω', α] 0 ∧
      out M [st, msg, ω'.take t, α] 1 = out M [st, msg, ω', α] 1 := by
  have hrel : Sim M.numTapes M.numTapes 0 false ((t : ℤ) - 1) (startOn M [st, msg, ω'.take t, α])
      (M.runFor 0 (startOn M [st, msg, ω', α])) := by
    change Sim _ _ _ _ _ _ (startOn M [st, msg, ω', α])
    refine ⟨rfl, by simp [startOn], by simp [startOn], le_refl _, ?_, ?_, ?_, ?_⟩
    · intro j hj hj2 i
      rw [startOn_tp M _ j hj, startOn_tp M _ j hj]
      match j, hj2 with
      | 0, _ => rfl
      | 1, _ => rfl
      | 3, _ => rfl
      | n + 4, _ => rfl
    · intro h2 i hi
      rw [startOn_tp M _ 2 h2, startOn_tp M _ 2 h2]
      exact ofString_take _ _ _ (by omega)
    · intro h; exact absurd h (by simp)
    · intro j h1 h2; omega
  obtain ⟨h1, h2, h3⟩ := transfer M M M.numTapes 0 (simulates_self M) false _ _ 0 _ hrel hh
    (by omega)
  exact ⟨h1, by omega, h3 0 (Or.inl (by omega)), h3 1 (Or.inl (by omega))⟩

/-- The phase-0 / final invocation: truncating machine with the length prefixed to the advice. -/
theorem trunc_inv (M : Machine) (st msg ω' α : Str) (t : ℕ) (ht : 1 ≤ t) (hω : t < ω'.length)
    (hh : Halts M [st, msg, ω'.take t, α]) (hτ : time M [st, msg, ω'.take t, α] + 1 ≤ t) :
    Halts (trunc M) [st, msg, ω', List.replicate t true ++ false :: α] ∧
      time (trunc M) [st, msg, ω', List.replicate t true ++ false :: α] ≤
        (2 * t + 10) + time M [st, msg, ω'.take t, α] ∧
      ∀ j, out M [st, msg, ω'.take t, α] j =
        out (trunc M) [st, msg, ω', List.replicate t true ++ false :: α] j := by
  obtain ⟨n, c', hn, hrun, hsim⟩ := prep_run M st msg ω' α t ht hω
  rw [← hrun] at hsim
  obtain ⟨h1, h2, h3⟩ := transfer M (trunc M) _ 4 (simulates_trunc M) true _ _ n _ hsim hh
    (by omega)
  exact ⟨h1, by omega, fun j => h3 j (Or.inr rfl)⟩

/-! ## Code length -/

def cost (l : List ℕ) : ℕ := (l.map (· + 1)).sum

theorem length_natsToBits (l : List ℕ) : (natsToBits l).length = cost l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [natsToBits, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_singleton, cost, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem cost_append (a b : List ℕ) : cost (a ++ b) = cost a + cost b := by
  simp [cost]

theorem cost_syms_ge (l : List Sym) : l.length ≤ cost (l.map symToNat) := by
  induction l with
  | nil => simp [cost]
  | cons a l ih => simp [cost] at ih ⊢; omega

theorem cost_syms_le (l : List Sym) : cost (l.map symToNat) ≤ 3 * l.length := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have : symToNat a ≤ 2 := by
      rcases a with _ | b
      · simp [symToNat]
      · cases b <;> simp [symToNat]
    simp [cost] at ih ⊢; omega

theorem cost_dirs_le (l : List Dir) : cost (l.map dirToNat) ≤ 3 * l.length := by
  induction l with
  | nil => simp [cost]
  | cons a l ih =>
    have : dirToNat a ≤ 2 := by cases a <;> simp [dirToNat]
    simp [cost] at ih ⊢; omega

theorem cost_take (n : ℕ) (l : List ℕ) : cost (l.take n) ≤ cost l := by
  conv_rhs => rw [← List.take_append_drop n l]
  rw [cost_append]; omega

def rcost (r : Rule) : ℕ := cost r.toNats

theorem rcost_eq (r : Rule) : rcost r =
    (r.q + 1) + (r.q' + 1) + (r.read.length + 1) + cost (r.read.map symToNat) +
      (r.write.length + 1) + cost (r.write.map symToNat) + (r.move.length + 1) +
      cost (r.move.map dirToNat) := by
  unfold rcost Rule.toNats
  simp only [cost_append]
  simp [cost]
  omega

theorem rcost_lift (m K : ℕ) (hK : K ≤ m + 3) (hmK : m ≤ K) (r : Rule) (hr : r.read.length = m + 1) :
    rcost (liftRule m K r) ≤ 4 * rcost r := by
  have h1 := cost_syms_ge r.read
  have h2 : cost ((liftRule m K r).read.map symToNat) = cost (r.read.map symToNat) + (K - m) := by
    simp [liftRule, cost_append]
    simp [cost, symToNat]
  have h3 : cost ((liftRule m K r).write.map symToNat) ≤ cost (r.write.map symToNat) := by
    simp only [liftRule, List.map_take]; exact cost_take _ _
  have h4 : cost ((liftRule m K r).move.map dirToNat) ≤ cost (r.move.map dirToNat) := by
    simp only [liftRule, List.map_take]; exact cost_take _ _
  have h5 : (liftRule m K r).write.length ≤ r.write.length := by simp [liftRule]
  have h6 : (liftRule m K r).move.length ≤ r.move.length := by simp [liftRule]
  have h7 : (liftRule m K r).read.length = r.read.length + (K - m) := by simp [liftRule]
  rw [rcost_eq, rcost_eq, h2, h7]
  have h8 : (liftRule m K r).q = r.q + 4 := rfl
  have h9 : (liftRule m K r).q' = r.q' + 4 := rfl
  rw [h8, h9]
  omega

theorem rcost_prep (m K : ℕ) (r : Rule) (hK : 3 ≤ K) (hr : r ∈ prepRules m K) : rcost r ≤ 4 * K + 60 := by
  unfold prepRules at hr
  obtain ⟨k, hk, he⟩ := List.mem_filterMap.1 hr
  unfold mkRule at he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
  have hq : k.1 ≤ 3 := by
    unfold keys at hk
    simp only [List.mem_flatMap, List.mem_map] at hk
    obtain ⟨q, hq, _, _, _, _, _, _, _, _, rfl⟩ := hk
    simp at hq ⊢; omega
  have ha' : a.1 ≤ 4 ∧ a.2.2.2.length = 4 := by
    obtain ⟨q, x0, x1, x2, x3⟩ := k
    unfold actKey at ha
    split at ha <;> simp at ha <;> subst ha <;> simp
  rw [rcost_eq]
  simp only
  have h1 := cost_syms_le ([k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2] ++ List.replicate (K - 3) none)
  have h1' : cost (([k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2] ++ List.replicate (K - 3) none).map symToNat)
      ≤ 12 + (K - 3) := by
    rw [List.map_append, cost_append]
    have := cost_syms_le [k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2]
    have e : cost ((List.replicate (K - 3) (none : Sym)).map symToNat) = K - 3 := by
      simp [cost, symToNat]
    simp only [List.length_cons, List.length_nil] at this
    omega
  have h2 := cost_syms_le [k.2.1, k.2.2.1, a.2.1, a.2.2.1]
  have h3 := cost_dirs_le a.2.2.2
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at h2 ⊢
  rw [ha'.2] at h3 ⊢
  omega

theorem cost_flatMap (rs : List Rule) : cost (rs.flatMap Rule.toNats) = (rs.map rcost).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [cost_append, ih, rcost]

theorem encode_length (M : Machine) :
    M.encode.length = (M.numTapes + 1) + (M.rules.length + 1) + (M.rules.map rcost).sum := by
  unfold Machine.encode Machine.toNats
  rw [length_natsToBits, cost_append, cost_flatMap]
  simp [cost]

set_option maxRecDepth 20000 in
theorem keys_length : keys.length = 324 := rfl

theorem encode_trunc (M : Machine) :
    (trunc M).encode.length ≤ 30000 * M.encode.length := by
  set m := M.numTapes with hm
  set K := max m 3 with hK
  have hK1 : K ≤ m + 3 := by omega
  have hmK : m ≤ K := by omega
  rw [encode_length, encode_length]
  have hrules : (trunc M).rules = prepRules m K ++ liftRules m K M.rules := rfl
  have hnum : (trunc M).numTapes = K := rfl
  rw [hrules, hnum, ← hm]
  have hp1 : (prepRules m K).length ≤ 324 := by
    unfold prepRules
    exact le_trans (List.length_filterMap_le _ _) (le_of_eq keys_length)
  have hp2 : ((prepRules m K).map rcost).sum ≤ 324 * (4 * K + 60) := by
    refine le_trans (List.sum_le_card_nsmul _ (4 * K + 60) ?_) ?_
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact rcost_prep m K r (by omega) hr
    · rw [smul_eq_mul, List.length_map]
      exact Nat.mul_le_mul_right _ hp1
  have hl1 : (liftRules m K M.rules).length ≤ M.rules.length := by
    unfold liftRules
    simp only [List.length_map]
    exact List.length_filter_le _ _
  have hl2 : ((liftRules m K M.rules).map rcost).sum ≤ 4 * (M.rules.map rcost).sum := by
    unfold liftRules
    generalize M.rules = rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      by_cases h : r.read.length = m + 1
      · rw [List.filter_cons_of_pos (by simpa using h)]
        have := rcost_lift m K hK1 hmK r h
        simp only [List.map_cons, List.sum_cons]
        omega
      · rw [List.filter_cons_of_neg (by simpa using h)]
        simp only [List.map_cons, List.sum_cons]
        omega
  rw [List.length_append, List.map_append, List.sum_append]
  have : 4 * K + 60 ≤ 4 * m + 72 := by omega
  have := Nat.mul_le_mul_left 324 this
  omega

end SuccinctArgOWF.Kilian.Dev.Mono
end

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian.Dev.Mono

open SuccinctArgOWF.Kilian MetaSearch.Heyting

def adv' (A : Adv) (p0 p2 : Machine × Str) (t : ℕ) : Adv :=
  ⟨[(trunc p0.1, List.replicate t true ++ false :: p0.2), (A.phases[1]?).getD p0,
    (trunc p2.1, List.replicate t true ++ false :: p2.2)]⟩

theorem run_cons (A : Adv) (ω : Str) (ex : List Str) (p : ℕ) (msg : Str) (rest : List (ℕ × Str))
    (st : Str) (s : ℕ) (os : List (ℕ → Str)) (h : A.run ω ex ((p, msg) :: rest) st = some (s, os)) :
    ∃ (M : Machine) (α : Str) (s1 : ℕ) (os1 : List (ℕ → Str)),
      A.phases[p]? = some (M, α) ∧ Halts M ([st, msg, ω, α] ++ ex) ∧
      A.run ω ex rest (out M ([st, msg, ω, α] ++ ex) 0) = some (s1, os1) ∧
      s = time M ([st, msg, ω, α] ++ ex) + s1 ∧ os = out M ([st, msg, ω, α] ++ ex) :: os1 := by
  classical
  unfold Adv.run at h
  split at h
  · exact absurd h (by simp)
  · rename_i M α hp
    split at h
    · rename_i hh
      split at h
      · exact absurd h (by simp)
      · rename_i s1 os1 hr
        simp at h
        exact ⟨M, α, s1, os1, hp, hh, hr, h.1.symm, h.2.symm⟩
    · exact absurd h (by simp)

theorem run_cons_intro (A : Adv) (ω : Str) (ex : List Str) (p : ℕ) (msg : Str)
    (rest : List (ℕ × Str)) (st : Str) (M : Machine) (α : Str) (s1 : ℕ) (os1 : List (ℕ → Str))
    (hp : A.phases[p]? = some (M, α)) (hh : Halts M ([st, msg, ω, α] ++ ex))
    (hr : A.run ω ex rest (out M ([st, msg, ω, α] ++ ex) 0) = some (s1, os1)) :
    A.run ω ex ((p, msg) :: rest) st =
      some (time M ([st, msg, ω, α] ++ ex) + s1, out M ([st, msg, ω, α] ++ ex) :: os1) := by
  classical
  rw [Adv.run]
  simp only [hp, if_pos hh, hr]

theorem run_sim (A : Adv) (p0 p2 : Machine × Str) (h0 : A.phases[0]? = some p0)
    (h2 : A.phases[2]? = some p2) (ω' : Str) (t : ℕ) (ht : 1 ≤ t) (hω : t < ω'.length) :
    ∀ (sch : List (ℕ × Str)) (st : Str) (s : ℕ) (os : List (ℕ → Str)),
      (∀ x ∈ sch, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) →
      A.run (ω'.take t) [] sch st = some (s, os) → s + 1 ≤ t →
      ∃ s' os', (adv' A p0 p2 t).run ω' [] sch st = some (s', os') ∧
        s' ≤ s + sch.countP (fun x => decide (x.1 ≠ 1)) * (2 * t + 10) ∧
        os.length = sch.length ∧ os'.length = sch.length ∧
        ∀ i j, ((sch.map Prod.fst).getD i 1 ≠ 1 ∨ j ≤ 1) → outC os i j = outC os' i j := by
  intro sch
  induction sch with
  | nil =>
    intro st s os _ h _
    simp [Adv.run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, [], by simp [Adv.run], by simp, rfl, rfl, fun _ _ _ => rfl⟩
  | cons x rest ih =>
    intro st s os hx h hs
    obtain ⟨p, msg⟩ := x
    obtain ⟨M, α, s1, os1, hp, hh, hr, rfl, rfl⟩ := run_cons _ _ _ _ _ _ _ _ _ h
    simp only [List.append_nil] at hh hr hs ⊢
    have hτ : time M [st, msg, ω'.take t, α] + 1 ≤ t := by omega
    have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := hx (p, msg) (by simp)
    have hrest : ∀ x ∈ rest, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := fun x h => hx x (List.mem_cons_of_mem _ h)
    -- the single invocation
    have main : ∃ (M' : Machine) (α' : Str), (adv' A p0 p2 t).phases[p]? = some (M', α') ∧
        Halts M' [st, msg, ω', α'] ∧
        time M' [st, msg, ω', α'] ≤ time M [st, msg, ω'.take t, α] +
          (if p ≠ 1 then 2 * t + 10 else 0) ∧
        ∀ j, (p ≠ 1 ∨ j ≤ 1) → out M [st, msg, ω'.take t, α] j = out M' [st, msg, ω', α'] j := by
      rcases hp3 with rfl | rfl | rfl
      · rw [h0] at hp
        have e : p0 = (M, α) := Option.some.inj hp
        subst e
        obtain ⟨a, b, c⟩ := trunc_inv M st msg ω' α t ht hω hh hτ
        exact ⟨_, _, rfl, a, by rw [if_pos (by decide), Nat.add_comm]; exact b, fun j _ => c j⟩
      · have e : (A.phases[1]?).getD p0 = (M, α) := by rw [hp]; rfl
        obtain ⟨a, b, c, d⟩ := round_inv M st msg ω' α t ht (by omega) hh hτ
        refine ⟨M, α, by simp [adv', e], a, by simpa using b, fun j hj => ?_⟩
        have hj : j ≤ 1 := hj.resolve_left (by simp)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        · exact c
        · exact d
      · rw [h2] at hp
        have e : p2 = (M, α) := Option.some.inj hp
        subst e
        obtain ⟨a, b, c⟩ := trunc_inv M st msg ω' α t ht hω hh hτ
        exact ⟨_, _, rfl, a, by rw [if_pos (by decide), Nat.add_comm]; exact b, fun j _ => c j⟩
    obtain ⟨M', α', hp', hh', ht', hout⟩ := main
    have hst : out M [st, msg, ω'.take t, α] 0 = out M' [st, msg, ω', α'] 0 :=
      hout 0 (Or.inr (by omega))
    obtain ⟨s2, os2, hr2, hs2, hl1, hl2, ho⟩ := ih _ _ _ hrest hr (by omega)
    rw [hst] at hr2
    have := run_cons_intro (adv' A p0 p2 t) ω' [] p msg rest st M' α' s2 os2 hp' (by simpa using hh')
      (by simpa using hr2)
    simp only [List.append_nil] at this
    refine ⟨_, _, this, ?_, by simp [hl1], by simp [hl2], ?_⟩
    · rw [List.countP_cons]
      by_cases hp1 : p = 1
      · rw [if_neg (not_not.2 hp1)] at ht'
        rw [if_neg (show ¬ decide ((p, msg).1 ≠ 1) = true by simp [hp1]), Nat.add_zero]
        exact (Nat.add_le_add ht' hs2).trans (le_of_eq (by ring))
      · rw [if_pos hp1] at ht'
        rw [if_pos (show decide ((p, msg).1 ≠ 1) = true by simpa using hp1)]
        exact (Nat.add_le_add ht' hs2).trans (le_of_eq (by ring))
    · intro i j hij
      cases i with
      | zero => exact hout j (by simpa [outC] using hij)
      | succ i => exact ho i j (by simpa using hij)

theorem sum_dedup_le {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ) :
    (l.dedup.map f).sum ≤ (l.map f).sum :=
  List.Sublist.sum_le_sum ((List.dedup_sublist l).map f) (fun _ _ => Nat.zero_le _)

theorem le_descCost (A : Adv) (p : Machine × Str) (h : p ∈ A.phases) :
    p.1.encode.length + p.2.length ≤ A.descCost := by
  classical
  unfold Adv.descCost
  exact List.le_sum_of_mem (List.mem_map.2 ⟨p, List.mem_dedup.2 h, rfl⟩)

theorem encode_ge (M : Machine) : 2 ≤ M.encode.length := by
  rw [encode_length]; omega

theorem countP_selSched (C : ICommit) (ρ : C.Coins) :
    (C.selSched ρ).countP (fun x => decide (x.1 ≠ 1)) = 2 := by
  unfold ICommit.selSched
  rw [List.countP_append, List.countP_append]
  have : (List.ofFn fun j : Fin C.ℓ => ((1 : ℕ), (ρ j).1)).countP (fun x => decide (x.1 ≠ 1)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    simp
  rw [this]
  rfl

theorem phases_selSched (C : ICommit) (ρ : C.Coins) :
    ∀ x ∈ C.selSched ρ, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
  intro x hx
  unfold ICommit.selSched at hx
  simp only [List.mem_append, List.mem_singleton, List.mem_ofFn] at hx
  rcases hx with (rfl | ⟨j, rfl⟩) | rfl <;> simp

theorem selSched_length (C : ICommit) (ρ : C.Coins) : (C.selSched ρ).length = C.ℓ + 2 := by
  simp [ICommit.selSched]

theorem selSched_fst (C : ICommit) (ρ : C.Coins) :
    (C.selSched ρ).map Prod.fst = 0 :: (List.replicate C.ℓ 1 ++ [2]) := by
  have : (List.ofFn fun j : Fin C.ℓ => ((1 : ℕ), (ρ j).1)).map Prod.fst = List.replicate C.ℓ 1 := by
    rw [List.map_ofFn]
    exact List.ofFn_const _ _
  simp [ICommit.selSched, this]

theorem prob_prefix {C : Type} [Fintype C] (t u : ℕ) (E : (Fin t → Bool) × C → Prop) :
    prob (fun p : (Fin (t + u) → Bool) × C => E (fun i => p.1 (Fin.castAdd u i), p.2)) = prob E := by
  classical
  let e : ((Fin t → Bool) × C) × (Fin u → Bool) ≃ (Fin (t + u) → Bool) × C :=
    { toFun := fun q => (Fin.append q.1.1 q.2, q.1.2)
      invFun := fun p => ((fun i => p.1 (Fin.castAdd u i), p.2), fun i => p.1 (Fin.natAdd t i))
      left_inv := fun q => by
        obtain ⟨⟨a, c⟩, b⟩ := q
        simp
      right_inv := fun p => by
        obtain ⟨f, c⟩ := p
        simp only [Prod.mk.injEq, and_true]
        funext i
        refine Fin.addCases (fun i => by simp) (fun i => by simp) i }
  have hcard : (Finset.univ.filter (fun p : (Fin (t + u) → Bool) × C =>
        E (fun i => p.1 (Fin.castAdd u i), p.2))).card =
      (Finset.univ.filter E).card * 2 ^ u := by
    have : (Finset.univ.filter (fun p : (Fin (t + u) → Bool) × C =>
        E (fun i => p.1 (Fin.castAdd u i), p.2))) =
        ((Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Fin u → Bool))).map e.toEmbedding := by
      ext p
      rw [Finset.mem_map_equiv]
      simp [e]
    rw [this, Finset.card_map, Finset.card_product]
    simp
  have htot : Fintype.card ((Fin (t + u) → Bool) × C) =
      Fintype.card ((Fin t → Bool) × C) * 2 ^ u := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_prod]
  unfold prob
  rw [hcard, htot]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

theorem prob_le_one {X : Type} [Fintype X] (E : X → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)

theorem prob_nonneg {X : Type} [Fintype X] (E : X → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem bindInt_nonneg (C : ICommit) (t : ℕ) : 0 ≤ C.bindInt t := by
  unfold ICommit.bindInt
  refine Real.sSup_nonneg ?_
  rintro x ⟨A, _, rfl⟩
  exact prob_nonneg _

theorem bindInt_mono (Com : ICommit) (t T : ℕ) (hT : 100000 * t ≤ T) :
    Com.bindInt t ≤ Com.bindInt T := by
  unfold ICommit.bindInt
  refine Real.sSup_le ?_ (bindInt_nonneg Com T)
  rintro x ⟨A, hA, rfl⟩
  have hne : Nonempty Com.Coins :=
    ⟨fun j => ⟨(Com.R_ne j).choose, (Com.R_ne j).choose_spec⟩⟩
  obtain ⟨ρ0⟩ := hne
  have hrun0 := hA (List.replicate t false) (by simp) _ ⟨ρ0, rfl⟩
  obtain ⟨s0, os0, hr0, hd0⟩ := hrun0
  -- the phases used
  have hsplit : Com.selSched ρ0 = (0, []) ::
      (List.ofFn (fun j : Fin Com.ℓ => ((1 : ℕ), (ρ0 j).1)) ++ [(2, [])]) := by
    simp [ICommit.selSched]
  have hph2 : ∀ (l : List (ℕ × Str)) (st : Str) (s : ℕ) (os : List (ℕ → Str)),
      A.run (List.replicate t false) [] (l ++ [(2, [])]) st = some (s, os) →
        ∃ p2, A.phases[2]? = some p2 := by
    intro l
    induction l with
    | nil =>
      intro st s os h
      obtain ⟨M, α, _, _, hp, _⟩ := run_cons _ _ _ _ _ _ _ _ _ h
      exact ⟨_, hp⟩
    | cons x l ih =>
      intro st s os h
      obtain ⟨M, α, s1, os1, _, _, hr, _⟩ := run_cons _ _ _ _ _ _ _ _ _ h
      exact ih _ _ _ hr
  rw [hsplit] at hr0
  obtain ⟨M0, α0, s1, os1, hp0, _, hr1, _⟩ := run_cons _ _ _ _ _ _ _ _ _ hr0
  obtain ⟨p2, hp2⟩ := hph2 _ _ _ _ hr1
  set p0 : Machine × Str := (M0, α0) with hp0def
  have hD0 : p0.1.encode.length + p0.2.length ≤ A.descCost :=
    le_descCost A p0 (List.mem_of_getElem? hp0)
  have hD2 : p2.1.encode.length + p2.2.length ≤ A.descCost :=
    le_descCost A p2 (List.mem_of_getElem? hp2)
  have hD1 : ((A.phases[1]?).getD p0).1.encode.length + ((A.phases[1]?).getD p0).2.length ≤
      A.descCost := by
    cases h : A.phases[1]? with
    | none => exact hD0
    | some q => exact le_descCost A q (List.mem_of_getElem? h)
  have hDt : A.descCost ≤ t := by omega
  have ht : 1 ≤ t := by
    have := encode_ge p0.1
    omega
  have hTt : t < T := by omega
  set A' := adv' A p0 p2 t with hA'
  have hdesc : A'.descCost ≤ 90010 * t := by
    classical
    unfold Adv.descCost
    refine le_trans (sum_dedup_le _ _) ?_
    have e0 := encode_trunc p0.1
    have e2 := encode_trunc p2.1
    simp only [hA', adv', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_append, List.length_replicate, List.length_cons]
    omega
  have key : ∀ ω' : Str, ω'.length = T → ∀ ρ : Com.Coins,
      ∃ s os s' os', A.run (ω'.take t) [] (Com.selSched ρ) [] = some (s, os) ∧
        A'.run ω' [] (Com.selSched ρ) [] = some (s', os') ∧ A'.descCost + s' ≤ T ∧
        os.length = Com.ℓ + 2 ∧ os'.length = Com.ℓ + 2 ∧
        ∀ i j, (((Com.selSched ρ).map Prod.fst).getD i 1 ≠ 1 ∨ j ≤ 1) → outC os i j = outC os' i j := by
    intro ω' hω' ρ
    obtain ⟨s, os, hr, hd⟩ := hA (ω'.take t) (by simp; omega) _ ⟨ρ, rfl⟩
    have hs : s + 1 ≤ t := by
      have := encode_ge p0.1
      omega
    obtain ⟨s', os', hr', hs', hl1, hl2, ho⟩ := run_sim A p0 p2 hp0 hp2 ω' t ht (by omega)
      _ _ _ _ (phases_selSched Com ρ) hr hs
    rw [countP_selSched] at hs'
    rw [selSched_length] at hl1 hl2
    exact ⟨s, os, s', os', hr, hr', by omega, hl1, hl2, ho⟩
  have hA'T : A'.RunsWithin T [] (Set.range Com.selSched) := by
    intro ω' hω' sch ⟨ρ, hρ⟩
    subst hρ
    obtain ⟨_, _, s', os', _, hr', hd, _⟩ := key ω' hω' ρ
    exact ⟨s', os', hr', hd⟩
  obtain ⟨u, rfl⟩ : ∃ u, T = t + u := ⟨T - t, by omega⟩
  have hprob : Com.selProb false A t = Com.selProb false A' (t + u) := by
    unfold ICommit.selProb
    rw [← prob_prefix t u (fun p : (Fin t → Bool) × Com.Coins => Com.selWin false A t p.1 p.2)]
    congr 1
    funext p
    obtain ⟨ω', ρ⟩ := p
    have htake : (List.ofFn ω').take t = List.ofFn (fun i => ω' (Fin.castAdd u i)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [Fin.castAdd, Fin.castLE]
    obtain ⟨s, os, s', os', hr, hr', _, hl1, hl2, ho⟩ := key (List.ofFn ω') (by simp) ρ
    rw [htake] at hr
    have e1 : A.outs (List.ofFn (fun i => ω' (Fin.castAdd u i))) [] (Com.selSched ρ) = os := by
      unfold Adv.outs; rw [hr]
    have e2 : A'.outs (List.ofFn ω') [] (Com.selSched ρ) = os' := by
      unfold Adv.outs; rw [hr']
    have c0 : ∀ j, outC os 0 j = outC os' 0 j := fun j =>
      ho 0 j (Or.inl (by rw [selSched_fst]; simp))
    have cr : ∀ i : Fin Com.ℓ, outC os (i.1 + 1) 1 = outC os' (i.1 + 1) 1 := fun i =>
      ho _ _ (Or.inr (le_refl _))
    have cf : ∀ j, outC os (Com.ℓ + 1) j = outC os' (Com.ℓ + 1) j := fun j =>
      ho _ j (Or.inl (by
        rw [selSched_fst]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]))
    apply propext
    unfold ICommit.selWin
    simp only [e1, e2, hl1, hl2, c0, cr, cf]
  rw [hprob]
  refine le_csSup ⟨1, ?_⟩ ⟨A', hA'T, rfl⟩
  rintro y ⟨B, _, rfl⟩
  exact prob_le_one _

end SuccinctArgOWF.Kilian.Dev.Mono
end

section
set_option autoImplicit false

namespace SuccinctArgOWF.Kilian

open Dev.Mono

theorem chk_lemma_5_4 :
    ∃ C : ℕ, ∀ (Ci Co : ICommit) (J : ℕ → ℕ → ℕ × ℕ) (d : ℕ),
      1 ≤ Ci.ℓ → 1 ≤ Co.ℓ → Co.N = d → Ci.LocalVer d J →
      ∀ t V : ℕ, IsOverheadBound Ci Co J t V → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (constr53 Ci Co J).bindInt t ≤
          Ci.bindInt (tEps C Ci.ℓ t V d ε) + 2 * (Ci.ℓ : ℝ) * Co.bindInt (tEps C Ci.ℓ t V d ε) + ε := by
  obtain ⟨C1, h5⟩ := proposition_5_5
  obtain ⟨C2, h6⟩ := proposition_5_6
  refine ⟨100000 * (C1 + C2), ?_⟩
  intro Ci Co J d hci hco hN hloc t V hV ε hε hε1
  set T := tEps (100000 * (C1 + C2)) Ci.ℓ t V d ε with hT
  have hmono : ∀ C' : ℕ, C' ≤ C1 + C2 → 100000 * tEps C' Ci.ℓ t V d ε ≤ T := by
    intro C' hC'
    rw [hT]
    unfold tEps
    refine Nat.le_floor ?_
    have hX : 0 ≤ (Ci.ℓ : ℝ) ^ 2 * ((t : ℝ) + V + d) / ε := by positivity
    have h1 : (⌊(C' : ℝ) * (Ci.ℓ : ℝ) ^ 2 * ((t : ℝ) + V + d) / ε⌋₊ : ℝ) ≤
        (C' : ℝ) * ((Ci.ℓ : ℝ) ^ 2 * ((t : ℝ) + V + d) / ε) := by
      refine (Nat.floor_le (by positivity)).trans (le_of_eq (by ring))
    have h2 : (C' : ℝ) ≤ ((C1 + C2 : ℕ) : ℝ) := by exact_mod_cast hC'
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 hX)
    have e : ((100000 * (C1 + C2) : ℕ) : ℝ) * (Ci.ℓ : ℝ) ^ 2 * ((t : ℝ) + V + d) / ε =
        100000 * (((C1 + C2 : ℕ) : ℝ) * ((Ci.ℓ : ℝ) ^ 2 * ((t : ℝ) + V + d) / ε)) := by
      push_cast; ring
    rw [e]
    push_cast at h3 ⊢
    linarith
  have hc : (0:ℝ) ≤ (Ci.ℓ : ℝ) := by positivity
  have hRHS : 0 ≤ Ci.bindInt T + 2 * (Ci.ℓ : ℝ) * Co.bindInt T + ε := by
    have := bindInt_nonneg Ci T
    have := bindInt_nonneg Co T
    positivity
  refine Real.sSup_le ?_ hRHS
  rintro x ⟨A, hA, rfl⟩
  have e0 : (constr53 Ci Co J).selProb false A t = hybProb Ci Co J 0 A t := by
    unfold ICommit.selProb hybProb hybWin
    congr 1
    funext p
    simp
  have a := h5 Ci Co J d hci hco hN hloc t V hV ε hε hε1 A hA
  have b := h6 Ci Co J d hci hco hN hloc t V hV ε hε hε1 A hA
  have m1 := bindInt_mono Co _ T (hmono C1 (by omega))
  have m2 := bindInt_mono Co _ T (hmono C2 (by omega))
  have m3 := bindInt_mono Ci _ T (hmono C2 (by omega))
  have n1 := mul_le_mul_of_nonneg_left m1 hc
  have n2 := mul_le_mul_of_nonneg_left m2 hc
  rw [e0]
  linarith

end SuccinctArgOWF.Kilian
end

theorem solution : type_of% @SuccinctArgOWF.Kilian.chk_lemma_5_4 := @SuccinctArgOWF.Kilian.chk_lemma_5_4
