-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.balance_wildcards
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:41.389683+00:00
-- url     : https://prove2.me/submissions/edc5d183-ec18-49ed-9824-8565e2901174

import Mathlib
import Definitions.hex_49.hex_12.Def_SubsetSumPartialMatch_SubsetSum_Circuit

namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

/-- State of the stack procedure: the stack (top first), the output list (blocks concatenated in
order of removal), and the number of removed blocks. -/
structure St where
  stack : List ℕ
  out : List ℕ
  nb : ℕ

def init : St := ⟨[], [], 0⟩

/-- Push position `i`; if `b`, remove the top `k` entries as the next block. -/
def pushStep (k : ℕ) (s : St) (i : ℕ) (b : Bool) : St :=
  if b then ⟨(i :: s.stack).drop k, s.out ++ (i :: s.stack).take k, s.nb + 1⟩
  else ⟨i :: s.stack, s.out, s.nb⟩

/-- The stack procedure driven by a removal predicate `R` (the left side's view). -/
def runWith (k : ℕ) (R : ℕ → Bool) : ℕ → St
  | 0 => init
  | i + 1 => pushStep k (runWith k R i) i (R i)

/-- The top `k` stack entries contain exactly `k/2` wildcards. -/
def topBal (k : ℕ) (w : ℕ → Bool) (st : List ℕ) : Bool :=
  decide (k ≤ st.length) && decide ((st.take k).countP w = k / 2)

/-- The stack procedure driven by a query's wildcard predicate `w` (the right side's view). -/
def runQ (k : ℕ) (w : ℕ → Bool) : ℕ → St
  | 0 => init
  | i + 1 => pushStep k (runQ k w i) i (topBal k w (i :: (runQ k w i).stack))

/-- The removal positions chosen by the query-driven procedure. -/
def removals (k : ℕ) (w : ℕ → Bool) (i : ℕ) : Bool := topBal k w (i :: (runQ k w i).stack)

theorem runQ_eq_runWith (k : ℕ) (w : ℕ → Bool) : ∀ i, runQ k w i = runWith k (removals k w) i
  | 0 => rfl
  | i + 1 => by
    show pushStep k (runQ k w i) i (removals k w i) =
      pushStep k (runWith k (removals k w) i) i (removals k w i)
    rw [runQ_eq_runWith k w i]

theorem runWith_congr (k : ℕ) (R R' : ℕ → Bool) :
    ∀ i, (∀ j < i, R j = R' j) → runWith k R i = runWith k R' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [runWith]
    rw [runWith_congr k R R' i (fun j hj => h j (by omega)), h i (by omega)]

theorem runQ_nb (k : ℕ) (w : ℕ → Bool) :
    ∀ i, (runQ k w i).nb = ∑ j ∈ Finset.range i, if removals k w j then 1 else 0
  | 0 => rfl
  | i + 1 => by
    rw [Finset.sum_range_succ, ← runQ_nb k w i]
    show (pushStep k (runQ k w i) i (removals k w i)).nb = _
    unfold pushStep; split_ifs with h <;> simp

/-- Prefix count of wildcards in the top `t` stack entries. -/
def pc (w : ℕ → Bool) (l : List ℕ) (t : ℕ) : ℕ := (l.take t).countP w

theorem pc_zero (w : ℕ → Bool) (l : List ℕ) : pc w l 0 = 0 := by simp [pc]

theorem pc_add (w : ℕ → Bool) (l : List ℕ) (a t : ℕ) :
    pc w l (a + t) = pc w l a + pc w (l.drop a) t := by
  simp [pc, List.take_add, List.countP_append]

theorem pc_succ (w : ℕ → Bool) (l : List ℕ) (t : ℕ) :
    pc w l t ≤ pc w l (t + 1) ∧ pc w l (t + 1) ≤ pc w l t + 1 := by
  have := pc_add w l t 1
  have h1 : pc w (l.drop t) 1 ≤ 1 := by
    unfold pc
    exact (List.countP_le_length).trans (by simp)
  omega

theorem pc_cons_succ (w : ℕ → Bool) (i : ℕ) (l : List ℕ) (t : ℕ) :
    pc w (i :: l) (t + 1) = pc w l t + (if w i then 1 else 0) := by
  simp [pc, List.countP_cons]

theorem pc_length (w : ℕ → Bool) (l : List ℕ) : pc w l l.length = l.countP w := by
  simp [pc]

/-- Invariant of the query-driven procedure after `i` steps. -/
def Inv (k : ℕ) (w : ℕ → Bool) (i : ℕ) (s : St) : Prop :=
  (s.stack ++ s.out).Perm (List.range i) ∧
  s.out.length = k * s.nb ∧
  s.out.countP w = k / 2 * s.nb ∧
  (∀ j < s.nb, ((s.out.drop (k * j)).take k).countP w = k / 2) ∧
  (∀ j, j + k ≤ s.stack.length → pc w s.stack (j + k) ≠ pc w s.stack j + k / 2)

theorem inv_runQ (k : ℕ) (hk : 1 ≤ k) (w : ℕ → Bool) : ∀ i, Inv k w i (runQ k w i)
  | 0 => by
    refine ⟨by simp [runQ, init], by simp [runQ, init], by simp [runQ, init],
      by simp [runQ, init], ?_⟩
    intro j hj; simp [runQ, init] at hj; omega
  | i + 1 => by
    obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ k hk w i
    set s := runQ k w i with hs
    show Inv k w (i + 1) (pushStep k s i (topBal k w (i :: s.stack)))
    set st := i :: s.stack with hst
    -- windows of `st` at positions ≥ 1 are old windows
    have W1 : ∀ j, 1 ≤ j → j + k ≤ st.length → pc w st (j + k) ≠ pc w st j + k / 2 := by
      intro j hj1 hjk
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e1 : pc w st (j' + 1 + k) = pc w s.stack (j' + k) + (if w i then 1 else 0) := by
        rw [show j' + 1 + k = (j' + k) + 1 by omega, hst, pc_cons_succ]
      have e2 : pc w st (j' + 1) = pc w s.stack j' + (if w i then 1 else 0) := by
        rw [hst, pc_cons_succ]
      have := hW j' (by simp [hst] at hjk; omega)
      rw [e1, e2]; omega
    have hperm0 : (st ++ s.out).Perm (List.range (i + 1)) := by
      rw [List.range_succ, hst, List.cons_append]
      exact (List.Perm.cons i hP).trans (List.perm_append_singleton i (List.range i)).symm
    unfold pushStep
    rw [← hst]
    split_ifs with hb
    · -- removal
      simp only [topBal, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hkl, hcnt⟩ := hb
      have hlt : (st.take k).length = k := by simp [List.length_take]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have : (st.drop k ++ (s.out ++ st.take k)).Perm (st ++ s.out) := by
          rw [← List.append_assoc]
          refine (List.perm_append_comm).trans ?_
          rw [← List.append_assoc, List.take_append_drop]
        exact this.trans hperm0
      · simp only [List.length_append, hlt, hL]; ring
      · simp only [List.countP_append, hC, hcnt]; ring
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · have h1 : k * j ≤ s.out.length := by rw [hL]; exact Nat.mul_le_mul_left k hj.le
          rw [List.drop_append_of_le_length h1, List.take_append_of_le_length]
          · exact hB j hj
          · simp [hL]
            have : k * (j + 1) ≤ k * s.nb := Nat.mul_le_mul_left k hj
            rw [Nat.mul_succ] at this; omega
        · subst hj
          rw [List.drop_append_of_le_length (by rw [hL])]
          rw [show k * s.nb = s.out.length by rw [hL], List.drop_length, List.nil_append]
          rw [List.take_take, min_self, hcnt]
      · intro j hj
        simp only [List.length_drop] at hj
        intro heq
        have a1 := pc_add w st k (j + k)
        have a2 := pc_add w st k j
        have := W1 (k + j) (by omega) (by omega)
        apply this
        rw [show k + j + k = k + (j + k) by omega, a1, a2, heq]; ring
    · refine ⟨hperm0, hL, hC, hB, ?_⟩
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [topBal, Bool.and_eq_true, decide_eq_true_eq, not_and] at hb
        rw [pc_zero, zero_add, zero_add]
        exact hb (by simpa using hj)
      · exact W1 j hj0 hj

/-- Discrete intermediate value argument: a list of length `k m` (`m ≥ 1`, `k = 2c`) with exactly
`c m` wildcards has a window of `k` consecutive entries with exactly `c` wildcards. -/
theorem window_exists (w : ℕ → Bool) (l : List ℕ) (c m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (hlen : l.length = 2 * c * m) (hcnt : l.countP w = c * m) :
    ∃ j, j + 2 * c ≤ l.length ∧ pc w l (j + 2 * c) = pc w l j + 2 * c / 2 := by
  by_contra hne
  push Not at hne
  set k := 2 * c with hk
  have hk2 : k / 2 = c := by omega
  let g : ℕ → ℤ := fun j => (pc w l (j + k) : ℤ) - pc w l j - c
  have gne : ∀ j, j + k ≤ l.length → g j ≠ 0 := by
    intro j hj h0; apply hne j hj; simp only [g] at h0; rw [hk2]; omega
  have gstep : ∀ j, g (j + 1) ≤ g j + 1 ∧ g j ≤ g (j + 1) + 1 := by
    intro j
    have a := pc_succ w l j
    have b := pc_succ w l (j + k)
    simp only [g, show j + 1 + k = j + k + 1 by omega]
    omega
  have neg : g 0 < 0 → ∀ j, j + k ≤ l.length → g j < 0 := by
    intro h0 j
    induction j with
    | zero => intro; exact h0
    | succ j ih =>
      intro hj
      have := ih (by omega); have := (gstep j).1; have := gne (j + 1) hj
      omega
  have pos : 0 < g 0 → ∀ j, j + k ≤ l.length → 0 < g j := by
    intro h0 j
    induction j with
    | zero => intro; exact h0
    | succ j ih =>
      intro hj
      have := ih (by omega); have := (gstep j).2; have := gne (j + 1) hj
      omega
  -- telescoping over the blocks
  have tele : ∑ i ∈ Finset.range m, g (k * i) = 0 := by
    have : ∀ i, g (k * i) = ((pc w l (k * (i + 1)) : ℤ) - pc w l (k * i)) - c := by
      intro i; simp only [g]; rw [show k * (i + 1) = k * i + k by ring]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (pc w l (k * i) : ℤ))]
    rw [show k * m = l.length by rw [hlen]]
    simp [pc_length, pc_zero, hcnt]; ring
  have blk : ∀ i ∈ Finset.range m, k * i + k ≤ l.length := by
    intro i hi; simp at hi
    rw [hlen]
    have : k * (i + 1) ≤ k * m := Nat.mul_le_mul_left k hi
    linarith [show k * (i + 1) = k * i + k by ring]
  rcases lt_trichotomy (g 0) 0 with h | h | h
  · have : ∑ i ∈ Finset.range m, g (k * i) < 0 := by
      apply Finset.sum_neg (fun i hi => neg h _ (blk i hi))
      exact ⟨0, by simp; omega⟩
    omega
  · exact gne 0 (by rw [hlen]; nlinarith) h
  · have : 0 < ∑ i ∈ Finset.range m, g (k * i) := by
      apply Finset.sum_pos (fun i hi => pos h _ (blk i hi))
      exact ⟨0, by simp; omega⟩
    omega

/-- The query-driven procedure empties its stack after `2 c d` steps, removing exactly `d` blocks,
when exactly `c d` of the positions `0, …, 2cd - 1` are wildcards. -/
theorem runQ_final (w : ℕ → Bool) (c d : ℕ) (hc : 1 ≤ c)
    (hcnt : (List.range (2 * c * d)).countP w = c * d) :
    (runQ (2 * c) w (2 * c * d)).stack = [] ∧ (runQ (2 * c) w (2 * c * d)).nb = d := by
  obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ (2 * c) (by omega) w (2 * c * d)
  set s := runQ (2 * c) w (2 * c * d)
  have hlen := hP.length_eq
  have hcp := hP.countP_eq w
  simp only [List.length_append, List.length_range, List.countP_append] at hlen hcp
  rw [hcnt] at hcp
  have hk2 : 2 * c / 2 = c := by omega
  rw [hk2] at hC hW
  have hnb : s.nb ≤ d := by
    by_contra h; push Not at h
    have : 2 * c * (d + 1) ≤ 2 * c * s.nb := Nat.mul_le_mul_left _ h
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, d = s.nb + m := ⟨d - s.nb, by omega⟩
  have hsl : s.stack.length = 2 * c * m := by
    rw [hm] at hlen; rw [hL] at hlen; nlinarith
  have hsc : s.stack.countP w = c * m := by
    rw [hm] at hcp; rw [hC] at hcp; nlinarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨List.length_eq_zero_iff.mp (by simpa using hsl), by omega⟩
  · exfalso
    obtain ⟨j, hj, heq⟩ := window_exists w s.stack c m hc hm0 hsl hsc
    rw [hk2] at heq
    exact hW j hj heq

end SubsetSumPartialMatch.SubsetSum.BalanceStack

namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem countP_range_eq_sum (p : ℕ → Bool) :
    ∀ N, (List.range N).countP p = ∑ i ∈ Finset.range N, if p i then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, Finset.sum_range_succ, countP_range_eq_sum p N]
    cases h : p N <;> simp [h]

theorem countP_eq_card (p : ℕ → Bool) :
    ∀ G : List ℕ, G.countP p = (Finset.univ.filter fun t : Fin G.length => p G[t] = true).card
  | [] => by simp
  | a :: G => by
    rw [List.countP_cons, countP_eq_card p G, Finset.card_filter, Finset.card_filter]
    have := Fin.sum_univ_succ (n := G.length) (fun i => if p (a :: G)[i.1] = true then 1 else 0)
    erw [this]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [add_comm]; rfl

/-- Key properties of the query-driven procedure on a pattern with `c d` wildcards among
`0, …, 2cd - 1`: its output lists every position once, in `d` blocks of `2c` positions, each block
containing exactly `c` wildcards. -/
theorem key (c d : ℕ) (hc : 1 ≤ c) (w : ℕ → Bool)
    (hw : (List.range (2 * c * d)).countP w = c * d) :
    (runQ (2 * c) w (2 * c * d)).out.length = 2 * c * d ∧
    (runQ (2 * c) w (2 * c * d)).out.Nodup ∧
    (∀ x ∈ (runQ (2 * c) w (2 * c * d)).out, x < 2 * c * d) ∧
    (∀ j < d, (((runQ (2 * c) w (2 * c * d)).out.drop (2 * c * j)).take (2 * c)).countP w = c) ∧
    (runQ (2 * c) w (2 * c * d)).nb = d := by
  obtain ⟨hP, hL, hC, hB, hW⟩ := inv_runQ (2 * c) (by omega) w (2 * c * d)
  obtain ⟨hs, hnb⟩ := runQ_final w c d hc hw
  rw [hs, List.nil_append] at hP
  have hk2 : 2 * c / 2 = c := by omega
  refine ⟨by simpa using hP.length_eq, hP.nodup_iff.mpr List.nodup_range,
    fun x hx => by simpa using hP.mem_iff.mp hx, fun j hj => ?_, hnb⟩
  have := hB j (by omega); rwa [hk2] at this

/-- The output of the procedure driven by a removal set `S` (the left side's view). -/
def outOf (k N : ℕ) (S : Finset (Fin N)) : List ℕ :=
  (runWith k (fun i => if hi : i < N then decide ((⟨i, hi⟩ : Fin N) ∈ S) else false) N).out

/-- The coordinate permutation named by the removal set `S`: position `p` of the permuted string
is position `(outOf S)[p]` of the original (identity where `S` is not a valid removal set). -/
def sigma (k N : ℕ) (S : Finset (Fin N)) (p : Fin N) : Fin N :=
  if h : p.1 < (outOf k N S).length then
    if h2 : (outOf k N S)[p.1] < N then ⟨_, h2⟩ else p
  else p

/-- The removal set chosen by a query with wildcard pattern `w`. -/
def remSet (k N : ℕ) (w : ℕ → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun p => removals k w p.1 = true

theorem outOf_remSet (k N : ℕ) (w : ℕ → Bool) :
    outOf k N (remSet k N w) = (runQ k w N).out := by
  unfold outOf
  rw [runQ_eq_runWith]
  congr 1
  apply runWith_congr
  intro j hj
  simp [remSet, hj]

theorem card_remSet (k N : ℕ) (w : ℕ → Bool) : (remSet k N w).card = (runQ k w N).nb := by
  rw [runQ_nb, remSet, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if removals k w i = true then 1 else 0) N

/-- Padding of a binary string by zeros. -/
def padX {n : ℕ} (x : BinStr n) (i : ℕ) : Bool := if h : i < n then x ⟨i, h⟩ else false

/-- Padding of a query by `h` zeros followed by wildcards. -/
def padY {n : ℕ} (y : QueryStr n) (h i : ℕ) : Option Bool :=
  if hi : i < n then y ⟨i, hi⟩ else if i < n + h then some false else none

/-- Wildcard pattern of the padded query. -/
def wild {n : ℕ} (y : QueryStr n) (h i : ℕ) : Bool := (padY y h i).isNone

theorem floor_half (m : ℕ) : ⌊(1 / 2 : ℝ) * m⌋₊ = m / 2 := by
  rw [show (1 / 2 : ℝ) * m = ((m : ℕ) : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_div_eq_div m 2

theorem wild_count (a c d h : ℕ) (hN : 2 * c * d = 2 * a + 2 * h) (y : QueryStr (2 * a))
    (hy : (specified y).card = a) :
    (List.range (2 * c * d)).countP (wild y h) = c * d := by
  rw [countP_range_eq_sum, hN, show 2 * a + 2 * h = 2 * a + h + h by ring,
    Finset.sum_range_add, Finset.sum_range_add]
  have e2 : ∑ x ∈ Finset.range h, (if wild y h (2 * a + x) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx; simp at hx; simp [wild, padY, hx]
  have e3 : ∑ x ∈ Finset.range h, (if wild y h (2 * a + h + x) then 1 else 0) = h := by
    rw [Finset.sum_eq_card_nsmul (b := 1)]; · simp
    intro x hx
    have h1 : ¬ (2 * a + h + x < 2 * a) := by omega
    have h2 : ¬ (2 * a + h + x < 2 * a + h) := by omega
    simp [wild, padY, h1, h2]
  have e1 : ∑ x ∈ Finset.range (2 * a), (if wild y h x then 1 else 0) = a := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => if wild y h x then 1 else 0)]
    have : ∀ i : Fin (2 * a), wild y h i = (y i).isNone := by
      intro i; simp [wild, padY, i.2]
    simp only [this]
    rw [← Finset.card_filter]
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * a)))) (fun i => y i ≠ none)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have : (Finset.univ.filter fun i => (y i).isNone = true) =
        Finset.univ.filter fun i => ¬ y i ≠ none := by
      ext i; simp [Option.isNone_iff_eq_none]
    rw [this]; unfold specified at hy; omega
  rw [e1, e2, e3]
  have : c * d = a + h := by nlinarith
  omega

/-- Block indexing `(j, t) ↦ 2cj + t`. -/
def idx (c d : ℕ) (j : Fin d) (t : Fin (2 * c)) : Fin (2 * c * d) :=
  ⟨t + 2 * c * j, by
    have := j.2; have := t.2
    calc t.1 + 2 * c * j.1 < 2 * c + 2 * c * j.1 := by omega
      _ = 2 * c * (j.1 + 1) := by ring
      _ ≤ 2 * c * d := Nat.mul_le_mul_left _ (by omega)⟩

theorem prod_idx {c d : ℕ} (f : Fin (2 * c * d) → ℤ) :
    ∏ j : Fin d, ∏ t : Fin (2 * c), f (idx c d j t) = ∏ p, f p := by
  let e : Fin d × Fin (2 * c) ≃ Fin (2 * c * d) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm d (2 * c)))
  have he : ∀ j t, idx c d j t = e (j, t) := by
    intro j t; ext; simp [e, idx, finProdFinEquiv]
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp only [he]

end SubsetSumPartialMatch.SubsetSum.BalanceStack

namespace SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem countP_eq_sum_getD (p : ℕ → Bool) :
    ∀ G : List ℕ, G.countP p = ∑ t ∈ Finset.range G.length, if p (G.getD t 0) then 1 else 0
  | [] => by simp
  | a :: G => by
    rw [List.countP_cons, countP_eq_sum_getD p G, List.length_cons, Finset.sum_range_succ']
    simp

/-- The permuted padded binary string, cut into `d` blocks of length `2c`. -/
def blkX (c d : ℕ) {n : ℕ} (x : BinStr n) (S : Finset (Fin (2 * c * d))) :
    Fin d → BinStr (2 * c) :=
  fun j t => padX x (sigma (2 * c) (2 * c * d) S (idx c d j t)).1

/-- The padded query permuted by its own balancing permutation, cut into `d` blocks. -/
def qY (c d h : ℕ) {n : ℕ} (y : QueryStr n) : Fin d → QueryStr (2 * c) :=
  fun j t => padY y h
    (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y h)) (idx c d j t)).1

theorem sigma_rem (c d : ℕ) (w : ℕ → Bool) (hlen : (runQ (2 * c) w (2 * c * d)).out.length = 2 * c * d)
    (hlt : ∀ x ∈ (runQ (2 * c) w (2 * c * d)).out, x < 2 * c * d) (p : Fin (2 * c * d)) :
    (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) w) p).1 =
      (runQ (2 * c) w (2 * c * d)).out.getD p.1 0 := by
  have hp : p.1 < (runQ (2 * c) w (2 * c * d)).out.length := by rw [hlen]; exact p.2
  have hl := hlt _ (List.getElem_mem hp)
  unfold sigma
  simp only [outOf_remSet]
  rw [dif_pos hp, dif_pos hl]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

end SubsetSumPartialMatch.SubsetSum.BalanceStack

open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.BalanceStack

theorem solution {k n d : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hke : Even k) (hne : Even n)
    (hd : d = ⌈(n : ℝ) / k⌉₊)
    (E : LinCircuit (Fin d → BinStr k) (Fin d → PMCol k (1 / 2)))
    (hE : E.Computes (tensorPow (pm k (1 / 2)) d)) :
    ∃ C : LinCircuit (BinStr n) (PMCol n (1 / 2)), C.Computes (pm n (1 / 2)) ∧
      C.degL ≤ (k * d).choose d * E.degL ∧ C.degR ≤ E.degR := by
  obtain ⟨c, rfl⟩ : ∃ c, k = 2 * c := ⟨k / 2, by obtain ⟨r, hr⟩ := hke; omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, n = 2 * a := ⟨n / 2, by obtain ⟨r, hr⟩ := hne; omega⟩
  have hc : 1 ≤ c := by omega
  have hnN : 2 * a ≤ 2 * c * d := by
    have h1 := Nat.le_ceil (((2 * a : ℕ) : ℝ) / ((2 * c : ℕ) : ℝ))
    rw [← hd] at h1
    have h2 : (0 : ℝ) < ((2 * c : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2] at h1
    have : ((2 * a : ℕ) : ℝ) ≤ ((2 * c * d : ℕ) : ℝ) := by push_cast at h1 ⊢; nlinarith
    exact_mod_cast this
  obtain ⟨h, hh⟩ : ∃ h, 2 * c * d = 2 * a + 2 * h := by
    refine ⟨c * d - a, ?_⟩
    have e : 2 * c * d = 2 * (c * d) := by ring
    rw [e] at hnN ⊢
    omega
  -- the query-side data
  have hwc : ∀ y : PMCol (2 * a) (1 / 2),
      (List.range (2 * c * d)).countP (wild y.1 h) = c * d := fun y =>
    wild_count a c d h hh y.1 (by rw [y.2, floor_half]; omega)
  have hkey := fun y : PMCol (2 * a) (1 / 2) => key c d hc (wild y.1 h) (hwc y)
  set T : Finset (Finset (Fin (2 * c * d))) := Finset.powersetCard d Finset.univ with hT
  have hS0 : ∀ y : PMCol (2 * a) (1 / 2), remSet (2 * c) (2 * c * d) (wild y.1 h) ∈ T := by
    intro y
    rw [hT, Finset.mem_powersetCard, card_remSet]
    exact ⟨Finset.subset_univ _, (hkey y).2.2.2.2⟩
  have hsig := fun y : PMCol (2 * a) (1 / 2) =>
    sigma_rem c d (wild y.1 h) (hkey y).1 (hkey y).2.2.1
  -- each block of the permuted query has exactly `c` specified positions
  have hblk : ∀ (y : PMCol (2 * a) (1 / 2)) (j : Fin d),
      (specified (qY c d h y.1 j)).card = ⌊(1 / 2 : ℝ) * ((2 * c : ℕ) : ℝ)⌋₊ := by
    intro y j
    rw [floor_half (2 * c)]
    set F := (runQ (2 * c) (wild y.1 h) (2 * c * d)).out with hF
    set G := (F.drop (2 * c * j)).take (2 * c) with hG
    have hjd : 2 * c * j.1 + 2 * c ≤ 2 * c * d := by
      have := Nat.mul_le_mul_left (2 * c) (Nat.succ_le_of_lt j.2); linarith [Nat.mul_succ (2 * c) j.1]
    have hFl : F.length = 2 * c * d := (hkey y).1
    have hGl : G.length = 2 * c := by
      rw [hG, List.length_take, List.length_drop, hFl]
      exact min_eq_left (Nat.le_sub_of_add_le' hjd)
    have hGc : G.countP (wild y.1 h) = c := (hkey y).2.2.2.1 j j.2
    rw [countP_eq_sum_getD, hGl] at hGc
    have hGd : ∀ t < 2 * c, G.getD t 0 = F.getD (t + 2 * c * j) 0 := by
      intro t ht
      simp only [hG, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos ht,
        List.getElem?_drop]
      rw [add_comm]
    have hnone : (Finset.univ.filter fun t : Fin (2 * c) => ¬ qY c d h y.1 j t ≠ none).card = c := by
      rw [Finset.card_filter]
      refine Eq.trans ?_ hGc
      rw [← Fin.sum_univ_eq_sum_range (fun t => if wild y.1 h (G.getD t 0) then 1 else 0)]
      apply Finset.sum_congr rfl
      intro t _
      simp only [qY, hsig y, idx, ← hF, hGd t t.2, wild, not_not, Option.isNone_iff_eq_none]
    have hs := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * c)))) (fun t => qY c d h y.1 j t ≠ none)
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    unfold specified
    omega
  let bY : PMCol (2 * a) (1 / 2) → Fin d → PMCol (2 * c) (1 / 2) :=
    fun y j => ⟨qY c d h y.1 j, hblk y j⟩
  -- bijectivity of the balancing permutation
  have hbij : ∀ y : PMCol (2 * a) (1 / 2),
      Function.Bijective (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y.1 h))) := by
    intro y
    rw [← Finite.injective_iff_bijective]
    intro p q hpq
    have e := congrArg Fin.val hpq
    rw [hsig y, hsig y] at e
    have hl := (hkey y).1
    have hp : p.1 < (runQ (2 * c) (wild y.1 h) (2 * c * d)).out.length := by rw [hl]; exact p.2
    have hq : q.1 < (runQ (2 * c) (wild y.1 h) (2 * c * d)).out.length := by rw [hl]; exact q.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem hq, Option.getD_some] at e
    exact Fin.ext (((hkey y).2.1.getElem_inj_iff).mp e)
  refine ⟨{ Mid := E.Mid × T
            midFintype := inferInstance
            L := fun x m => E.L (blkX c d x m.2.1) m.1
            R := fun m y => if m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h)
              then E.R m.1 (bY y) else 0 }, ?_, ?_, ?_⟩
  · -- computes
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have inner : ∀ e : E.Mid, ∑ S : T, E.L (blkX c d x S.1) e *
        (if S.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) then E.R e (bY y) else 0) =
        E.L (blkX c d x (remSet (2 * c) (2 * c * d) (wild y.1 h))) e * E.R e (bY y) := by
      intro e
      rw [Finset.sum_eq_single ⟨_, hS0 y⟩]
      · simp
      · intro S _ hS
        rw [if_neg, mul_zero]
        intro h'; exact hS (Subtype.ext h')
      · simp
    simp only [inner]
    have hEx := congrFun (congrFun hE (blkX c d x (remSet (2 * c) (2 * c * d) (wild y.1 h)))) (bY y)
    rw [Matrix.mul_apply] at hEx
    rw [hEx]
    simp only [tensorPow, pm, pmEntry, bY, qY, blkX]
    rw [prod_idx (fun p => P1 (padX x (sigma (2 * c) (2 * c * d)
      (remSet (2 * c) (2 * c * d) (wild y.1 h)) p).1)
      (padY y.1 h (sigma (2 * c) (2 * c * d) (remSet (2 * c) (2 * c * d) (wild y.1 h)) p).1))]
    have hpc := (Equiv.ofBijective _ (hbij y)).prod_comp
      (fun p : Fin (2 * c * d) => P1 (padX x p.1) (padY y.1 h p.1))
    simp only [Equiv.ofBijective_apply] at hpc
    rw [hpc]
    rw [Fin.prod_univ_eq_prod_range (fun i => P1 (padX x i) (padY y.1 h i)), hh,
      Finset.prod_range_add]
    have hone : ∏ i ∈ Finset.range (2 * h), P1 (padX x (2 * a + i)) (padY y.1 h (2 * a + i)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      have h1 : ¬ (2 * a + i < 2 * a) := by omega
      simp only [padX, padY, dif_neg h1]
      split_ifs <;> simp [P1]
    rw [hone, mul_one, ← Fin.prod_univ_eq_prod_range (fun i => P1 (padX x i) (padY y.1 h i))]
    apply Finset.prod_congr rfl
    intro i _
    simp [padX, padY, i.2]
  · -- left degree
    apply Finset.sup_le
    intro x _
    unfold LinCircuit.degLAt
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ S : T, ∑ e : E.Mid, (if E.L (blkX c d x S.1) e ≠ 0 then 1 else 0)
        = ∑ S : T, E.degLAt (blkX c d x S.1) := by
          apply Finset.sum_congr rfl; intro S _
          rw [LinCircuit.degLAt, Finset.card_filter]
      _ ≤ ∑ _S : T, E.degL := Finset.sum_le_sum (fun S _ => Finset.le_sup (Finset.mem_univ _))
      _ = (2 * c * d).choose d * E.degL := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hT,
            Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · -- right degree
    apply Finset.sup_le
    intro y _
    unfold LinCircuit.degRAt
    calc (Finset.univ.filter fun m : E.Mid × T =>
            (if m.2.1 = remSet (2 * c) (2 * c * d) (wild y.1 h) then E.R m.1 (bY y) else 0) ≠ 0).card
        ≤ (Finset.univ.filter fun e : E.Mid => E.R e (bY y) ≠ 0).card := by
          apply Finset.card_le_card_of_injOn Prod.fst
          · intro m hm
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm ⊢
            split_ifs at hm
            · exact hm
            · exact absurd rfl hm
          · intro m hm m' hm' he
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm hm'
            split_ifs at hm hm' with h1 h2
            · exact Prod.ext he (Subtype.ext (h1.trans h2.symm))
            all_goals simp_all
      _ ≤ E.degR := Finset.le_sup (f := E.degRAt) (Finset.mem_univ _)
