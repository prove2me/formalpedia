-- Prove2me | solution 1 for GroupOrderMinimaxSubsetDP.group_order_minimax_subset_dp
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T23:46:18.77216+00:00
-- url     : https://prove2.me/submissions/57ce5470-c986-42a0-a6f2-b6f01387d1b5

import Definitions.hex_db.hex_ca.Def_Def_GroupOrderMinimaxSubsetDP


open Classical

namespace GroupOrderMinimaxSubsetDP

noncomputable section

theorem fillMask_count_le {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) : (fillMask C mask table).2 ≤ g := by
  classical
  let step := fun (state : Option (Nat × Fin g) × Nat) (j : Nat) =>
    if hj : j < g then
      if mask.testBit j then
        let i : Fin g := ⟨j, hj⟩
        let previous := mask - 2 ^ j
        let candidate := max ((table[previous]?).getD (emptyCell g)).peak
          (stepCost C (maskSet g previous) i)
        let best' := match state.1 with
          | none => some (candidate, i)
          | some (p, old) => if candidate < p then some (candidate, i) else some (p, old)
        (best', state.2 + 1)
      else state
    else state
  have hstep : ∀ (s : Option (Nat × Fin g) × Nat) j,
      (step s j).2 ≤ s.2 + 1 := by
    intro s j
    by_cases hj : j < g
    · by_cases ht : mask.testBit j
      · simp [step, hj, ht]
      · simp [step, hj, ht]
    · simp [step, hj]
  have hfold : ∀ (xs : List Nat) (s : Option (Nat × Fin g) × Nat),
      (xs.foldl step s).2 ≤ s.2 + xs.length := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons x xs ih =>
      intro s
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (step s x)
      have hs := hstep s x
      omega
  have h := hfold (List.range g) (none, 0)
  unfold fillMask
  cases hs : (List.range g).foldl step (none, 0) with
  | mk best count =>
    cases best <;> simp_all [step]

theorem runDP_count_le (g : Nat) (C : Costs g) :
    (runDP C).2 ≤ g * 2 ^ g := by
  classical
  let step := fun (state : Array (Cell g) × Nat) (k : Nat) =>
    let mask := k + 1
    let (cell, count) := fillMask C mask state.1
    (state.1.set! mask cell, state.2 + count)
  have hstep : ∀ state k, (step state k).2 ≤ state.2 + g := by
    intro state k
    have hc := fillMask_count_le C (k + 1) state.1
    dsimp [step]
    omega
  have hfold : ∀ (xs : List Nat) (state : Array (Cell g) × Nat),
      (xs.foldl step state).2 ≤ state.2 + g * xs.length := by
    intro xs
    induction xs with
    | nil => intro state; simp
    | cons k xs ih =>
      intro state
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (step state k)
      have hs := hstep state k
      rw [Nat.mul_add]
      omega
  have h := hfold (List.range (2 ^ g - 1))
    (Array.replicate (2 ^ g) (emptyCell g), 0)
  have hlen : (List.range (2 ^ g - 1)).length = 2 ^ g - 1 := by simp
  rw [runDP]
  change ((List.range (2 ^ g - 1)).foldl step
    (Array.replicate (2 ^ g) (emptyCell g), 0)).2 ≤ g * 2 ^ g
  rw [hlen] at h
  have hpow : 2 ^ g - 1 ≤ 2 ^ g := Nat.sub_le _ _
  have hbase : ((List.range (2 ^ g - 1)).foldl step
      (Array.replicate (2 ^ g) (emptyCell g), 0)).2 ≤ g * (2 ^ g - 1) := by
    simpa using h
  exact hbase.trans (Nat.mul_le_mul_left g hpow)

end
end GroupOrderMinimaxSubsetDP



open Classical

namespace GroupOrderMinimaxSubsetDP

noncomputable section

/-- Every call to the actual fuel-bounded backtracker returns at most one
entry per unit of fuel, irrespective of the contents of the table. -/
theorem reconstruct_length_le {g : Nat} (table : Array (Cell g)) :
    ∀ fuel mask, (reconstruct table fuel mask).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro mask; simp [reconstruct]
  | succ fuel ih =>
      intro mask
      cases h : ((table[mask]?).getD (emptyCell g)).last with
      | none => simp [reconstruct, h]
      | some i =>
          simp only [reconstruct, h, List.length_append, List.length_singleton]
          have hrec := ih (mask - 2 ^ i.val)
          omega

/-- A selected bit contributes its whole power of two to the mask. -/
theorem two_pow_le_of_testBit {mask j : Nat} (h : mask.testBit j = true) :
    2 ^ j ≤ mask := by
  have hland := Nat.and_two_pow mask j
  rw [h] at hland
  simp at hland
  have hle : 2 ^ j ≤ mask &&& 2 ^ j := by
    rw [hland]
  exact hle.trans (Nat.and_le_left)

/-- Removing a set bit strictly decreases its mask. -/
theorem predecessor_lt_of_testBit {mask j : Nat}
    (h : mask.testBit j = true) : mask - 2 ^ j < mask := by
  have hpow : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hle := two_pow_le_of_testBit h
  omega

/-- A backtracking edge from a group belonging to the current mask strictly
decreases the numeric mask. -/
theorem maskSet_predecessor_lt {g : Nat} {mask : Nat} {i : Fin g}
    (hi : i ∈ maskSet g mask) : mask - 2 ^ i.val < mask := by
  have hbit : mask.testBit i.val = true := by
    simpa [maskSet] using hi
  exact predecessor_lt_of_testBit hbit

/-- Subtracting a selected bit and adding it back recovers exactly the mask. -/
theorem predecessor_add_back_of_testBit {mask j : Nat}
    (h : mask.testBit j = true) : mask - 2 ^ j + 2 ^ j = mask := by
  exact Nat.sub_add_cancel (two_pow_le_of_testBit h)

/-- Subtracting the power of a present bit clears that bit. -/
theorem testBit_sub_two_pow_self {mask i : Nat}
    (h : mask.testBit i = true) :
    (mask - 2 ^ i).testBit i = false := by
  induction i generalizing mask with
  | zero =>
      let q := mask >>> 1
      have hn : Nat.bit true q = mask := by
        simpa [h, q] using Nat.bit_testBit_zero_shiftRight_one mask
      have hsub : mask - 1 = Nat.bit false q := by
        rw [← hn]
        simp [Nat.bit_val]
      rw [show 2 ^ 0 = 1 by simp, hsub]
      simp
  | succ i ih =>
      let q := mask >>> 1
      let b := mask.testBit 0
      have hn : Nat.bit b q = mask := by
        simp [b, q]
      have hq : q.testBit i = true := by
        calc
          q.testBit i = (Nat.bit b q).testBit (i + 1) :=
            (Nat.testBit_bit_succ i b q).symm
          _ = mask.testBit (i + 1) := by rw [hn]
          _ = true := h
      have hpow := two_pow_le_of_testBit hq
      have hsub : mask - 2 ^ (i + 1) = Nat.bit b (q - 2 ^ i) := by
        rw [← hn, Nat.bit_val, Nat.bit_val, Nat.pow_succ]
        omega
      rw [hsub]
      change (Nat.bit b (q - 2 ^ i)).testBit (i + 1) = false
      rw [Nat.testBit_bit_succ]
      exact ih hq


/-- All bits other than the selected one are unchanged by subtracting its
power of two. -/
theorem testBit_sub_two_pow_other {mask i k : Nat}
    (h : mask.testBit i = true) (hk : k ≠ i) :
    (mask - 2 ^ i).testBit k = mask.testBit k := by
  induction i generalizing mask k with
  | zero =>
      let q := mask >>> 1
      have hn : Nat.bit true q = mask := by
        simpa [h, q] using Nat.bit_testBit_zero_shiftRight_one mask
      have hsub : mask - 1 = Nat.bit false q := by
        rw [← hn]
        simp [Nat.bit_val]
      cases k with
      | zero => exact (hk rfl).elim
      | succ k =>
          rw [show 2 ^ 0 = 1 by simp, hsub, Nat.testBit_bit_succ]
          calc
            q.testBit k = (Nat.bit true q).testBit (k + 1) :=
              (Nat.testBit_bit_succ k true q).symm
            _ = mask.testBit (k + 1) := by rw [hn]
  | succ i ih =>
      let q := mask >>> 1
      let b := mask.testBit 0
      have hn : Nat.bit b q = mask := by
        simp [b, q]
      have hq : q.testBit i = true := by
        calc
          q.testBit i = (Nat.bit b q).testBit (i + 1) :=
            (Nat.testBit_bit_succ i b q).symm
          _ = mask.testBit (i + 1) := by rw [hn]
          _ = true := h
      have hpow := two_pow_le_of_testBit hq
      have hsub : mask - 2 ^ (i + 1) = Nat.bit b (q - 2 ^ i) := by
        rw [← hn, Nat.bit_val, Nat.bit_val, Nat.pow_succ]
        omega
      cases k with
      | zero =>
          rw [hsub, Nat.testBit_bit_zero, ← hn, Nat.testBit_bit_zero]
      | succ k =>
          have hk' : k ≠ i := by
            intro heq
            apply hk
            simp [heq]
          rw [hsub, Nat.testBit_bit_succ, ← hn, Nat.testBit_bit_succ]
          exact ih hq hk'

/-- The predecessor mask is exactly the current subset with its chosen group
erased. -/
theorem maskSet_predecessor_erase {g mask : Nat} {i : Fin g}
    (h : mask.testBit i.val = true) :
    maskSet g (mask - 2 ^ i.val) = (maskSet g mask).erase i := by
  ext j
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · intro hbit
    have hneq : j ≠ i := by
      intro heq
      subst j
      have hfalse := testBit_sub_two_pow_self h
      simp [hfalse] at hbit
    have hsame := testBit_sub_two_pow_other h (by
      intro hv
      exact hneq (Fin.ext hv))
    exact ⟨hneq, hsame.symm.trans hbit⟩
  · rintro ⟨hneq, hbit⟩
    have hsame := testBit_sub_two_pow_other h (by
      intro hv
      exact hneq (Fin.ext hv))
    exact hsame.trans hbit
/-- The final predecessor chosen by `fillMask` comes from a set bit. -/
theorem fillMask_last_bit {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g)
    (h : (fillMask C mask table).1.last = some i) :
    mask.testBit i.val = true := by
  classical
  let step := fun (state : Option (Nat × Fin g) × Nat) (j : Nat) =>
    if hj : j < g then
      if mask.testBit j then
        let i : Fin g := ⟨j, hj⟩
        let previous := mask - 2 ^ j
        let candidate := max ((table[previous]?).getD (emptyCell g)).peak
          (stepCost C (maskSet g previous) i)
        let best' := match state.1 with
          | none => some (candidate, i)
          | some (p, old) => if candidate < p then some (candidate, i) else some (p, old)
        (best', state.2 + 1)
      else state
    else state
  let good := fun (s : Option (Nat × Fin g) × Nat) =>
    s.1 = none ∨ ∃ p j, s.1 = some (p, j) ∧ mask.testBit j.val = true
  have hstep : ∀ s, good s → ∀ j, good (step s j) := by
    intro s hs j
    rcases s with ⟨best, count⟩
    cases best with
    | none =>
        by_cases hj : j < g
        · by_cases ht : mask.testBit j
          · simp [step, good, hj, ht]
          · simp [step, good, hj, ht]
        · simp [step, good, hj]
    | some old =>
        rcases old with ⟨p, oldi⟩
        have hold : mask.testBit oldi.val = true := by
          rcases hs with hn | ⟨p', i', hbest, hbit⟩
          · simp at hn
          · have heq : (p, oldi) = (p', i') := Option.some.inj (by simpa using hbest)
            cases heq
            exact hbit
        by_cases hj : j < g
        · by_cases ht : mask.testBit j
          · simp only [step, dif_pos hj, if_pos ht]
            split <;> simp [good, ht, hold]
          · simp [step, hj, ht, good, hold]
        · simp [step, hj, good, hold]
  have hfold : ∀ (xs : List Nat) s, good s → good (xs.foldl step s) := by
    intro xs
    induction xs with
    | nil => intro s hs; simpa using hs
    | cons j xs ih =>
        intro s hs
        simp only [List.foldl_cons]
        exact ih (step s j) (hstep s hs j)
  have hg := hfold (List.range g) (none, 0) (Or.inl rfl)
  dsimp only [fillMask] at h
  change ((match (List.range g).foldl step (none, 0) with
    | (best, count) =>
        match best with
        | none => (emptyCell g, count)
        | some (p, j) => ((⟨p, some j⟩ : Cell g), count)).1.last) = some i at h
  cases hs : (List.range g).foldl step (none, 0) with
  | mk best count =>
      simp only [hs] at h
      cases best with
      | none => simp [emptyCell] at h
      | some entry =>
          rcases entry with ⟨p, j⟩
          injection h with hij
          subst i
          have hgood : good (some (p, j), count) := by
            simpa [hs] using hg
          rcases hgood with hn | ⟨p', j', heq, hbit⟩
          · simp at hn
          · have heq' : (p, j) = (p', j') := Option.some.inj heq
            cases heq'
            exact hbit

/-- A `fillMask` winner is a member of the represented subset. -/
theorem fillMask_last_mem {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g)
    (h : (fillMask C mask table).1.last = some i) :
    i ∈ maskSet g mask := by
  simp [maskSet, fillMask_last_bit C mask table i h]

/-- The predecessor selected by `fillMask` is strictly smaller than its
current mask, so the actual backtracking step decreases the mask. -/
theorem fillMask_predecessor_lt {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g)
    (h : (fillMask C mask table).1.last = some i) :
    mask - 2 ^ i.val < mask :=
  predecessor_lt_of_testBit (fillMask_last_bit C mask table i h)

/-- `fillMask` records a predecessor exactly when its mask contains a group. -/
theorem fillMask_last_none_iff {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) :
    (fillMask C mask table).1.last = none ↔ maskSet g mask = ∅ := by
  classical
  let step := fun (state : Option (Nat × Fin g) × Nat) (j : Nat) =>
    if hj : j < g then
      if mask.testBit j then
        let i : Fin g := ⟨j, hj⟩
        let previous := mask - 2 ^ j
        let candidate := max ((table[previous]?).getD (emptyCell g)).peak
          (stepCost C (maskSet g previous) i)
        let best' := match state.1 with
          | none => some (candidate, i)
          | some (p, old) => if candidate < p then some (candidate, i) else some (p, old)
        (best', state.2 + 1)
      else state
    else state
  have hstep : ∀ s j,
      (step s j).1.isSome ↔ s.1.isSome ∨ j < g ∧ mask.testBit j = true := by
    intro s j
    by_cases hj : j < g
    · by_cases ht : mask.testBit j
      · cases s with
        | mk best count =>
            cases best with
            | none => simp [step, hj, ht]
            | some val =>
                simp only [step, dif_pos hj, if_pos ht]
                split <;> simp [Option.isSome]
      · simp [step, hj, ht]
    · simp [step, hj]
  have hfold : ∀ (xs : List Nat) s,
      (xs.foldl step s).1.isSome ↔
        s.1.isSome ∨ ∃ j, j ∈ xs ∧ j < g ∧ mask.testBit j = true := by
    intro xs
    induction xs with
    | nil =>
        intro s
        simp
    | cons j xs ih =>
        intro s
        simp only [List.foldl_cons]
        rw [ih, hstep]
        simp [List.mem_cons, or_assoc, or_left_comm]
  have hhit : ((List.range g).foldl step (none, 0)).1.isSome ↔
      (maskSet g mask).Nonempty := by
    rw [hfold]
    simp only [Option.isSome_none, List.mem_range, Bool.false_eq_true, false_or]
    constructor
    · intro hh
      rcases hh with ⟨j, hj, hrest⟩
      rcases hrest with ⟨hj', hbit⟩
      exact ⟨⟨j, hj⟩, by simp [maskSet, hbit]⟩
    · rintro ⟨i, hi⟩
      have hbit : mask.testBit i.val = true := (Finset.mem_filter.mp hi).2
      exact ⟨i.val, i.isLt, ⟨i.isLt, hbit⟩⟩
  have hnone : (fillMask C mask table).1.last = none ↔
      ¬ ((List.range g).foldl step (none, 0)).1.isSome := by
    dsimp only [fillMask]
    cases hs : (List.range g).foldl step (none, 0) with
    | mk best count =>
        cases best <;> simp [emptyCell]
  rw [hnone, hhit, Finset.not_nonempty_iff_eq_empty]

/-- Under the exact subset-cell invariant, backtracking lists each represented
group once when supplied at least the subset cardinality as fuel. -/
theorem reconstruct_nodup_exact_of_tableInvariant {g : Nat}
    (table : Array (Cell g))
    (hnone : ∀ (mask : Nat), mask < 2 ^ g →
      ((((table[mask]?).getD (emptyCell g)).last = none) ↔
        (maskSet g mask = ∅)))
    (hmem : ∀ (mask : Nat) (i : Fin g), (mask < 2 ^ g) →
      ((table[mask]?).getD (emptyCell g)).last = some i → i ∈ maskSet g mask) :
    ∀ (fuel : Nat) (mask : Nat), (mask < 2 ^ g) →
      (maskSet g mask).card ≤ fuel →
      (reconstruct table fuel mask).Nodup ∧
        (reconstruct table fuel mask).toFinset = maskSet g mask := by
  intro fuel
  induction fuel with
  | zero =>
      intro mask hbound hcard
      have hempty : maskSet g mask = ∅ := by
        have : (maskSet g mask).card = 0 := by omega
        exact Finset.card_eq_zero.mp this
      simp [reconstruct, hempty]
  | succ fuel ih =>
      intro mask hbound hcard
      cases hlast : ((table[mask]?).getD (emptyCell g)).last with
      | none =>
          have hnoneMaskBound :
              (((table[mask]?).getD (emptyCell g)).last = none) ↔
                maskSet g mask = ∅ := hnone mask hbound
          have hempty := hnoneMaskBound.mp hlast
          simp [reconstruct, hlast, hempty]
      | some i =>
          have hi := hmem mask i hbound hlast
          have hbit : mask.testBit i.val = true := by
            simpa [maskSet] using hi
          have hpredSet := maskSet_predecessor_erase hbit
          have hpredCard : (maskSet g (mask - 2 ^ i.val)).card <
              (maskSet g mask).card := by
            rw [hpredSet]
            exact Finset.card_erase_lt_of_mem hi
          have hpredFuel : (maskSet g (mask - 2 ^ i.val)).card ≤ fuel := by
            omega
          have hpredBound : mask - 2 ^ i.val < 2 ^ g := by
            have hdec := predecessor_lt_of_testBit hbit
            omega
          have hrec := ih (mask - 2 ^ i.val) hpredBound hpredFuel
          have hrecon : reconstruct table (fuel + 1) mask =
              reconstruct table fuel (mask - 2 ^ i.val) ++ [i] := by
            simp [reconstruct, hlast]
          rw [hrecon]
          constructor
          · apply List.nodup_append.mpr
            refine ⟨hrec.1, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst b
            have haSet : a ∈ (reconstruct table fuel (mask - 2 ^ i.val)).toFinset := by
              simpa using ha
            rw [hrec.2, hpredSet] at haSet
            exact (Finset.mem_erase.mp haSet).1
          · calc
              (reconstruct table fuel (mask - 2 ^ i.val) ++ [i]).toFinset =
                  insert i (reconstruct table fuel (mask - 2 ^ i.val)).toFinset := by simp
              _ = insert i (maskSet g (mask - 2 ^ i.val)) := by rw [hrec.2]
              _ = maskSet g mask := by rw [hpredSet]; exact Finset.insert_erase hi


/-- The backtracking equation follows the actual predecessor stored by the
final table cell. -/
theorem reconstruct_succ_eq {g : Nat} (table : Array (Cell g))
    (fuel mask : Nat) (i : Fin g)
    (h : ((table[mask]?).getD (emptyCell g)).last = some i) :
    reconstruct table (fuel + 1) mask =
      reconstruct table fuel (mask - 2 ^ i.val) ++ [i] := by
  simp [reconstruct, h]

/-- Appending one group updates the objective by precisely the transition
cost used by the subset recurrence. -/
theorem orderState_append_singleton {g : Nat} (C : Costs g)
    (order : List (Fin g)) (i : Fin g) :
    orderState C (order ++ [i]) =
      (insert i (orderState C order).1,
       max (orderState C order).2 (stepCost C (orderState C order).1 i)) := by
  simp [orderState, List.foldl_append]

/-- The actual ascending-mask `runDP` fill leaves the empty mask at its
initial empty cell and stores a valid last group at every nonempty mask. -/
theorem runDP_tableInvariant {g : Nat} (C : Costs g) :
    let table := (runDP C).1
    ∀ (mask : Nat), mask < 2 ^ g →
      ((((table[mask]?).getD (emptyCell g)).last = none) ↔
        maskSet g mask = ∅) ∧
      (∀ i : Fin g,
        ((table[mask]?).getD (emptyCell g)).last = some i →
          i ∈ maskSet g mask) := by
  let initial : Array (Cell g) × Nat :=
    (Array.replicate (2 ^ g) (emptyCell g), 0)
  let step := fun (state : Array (Cell g) × Nat) (k : Nat) =>
    let mask := k + 1
    let (cell, count) := fillMask C mask state.1
    (state.1.set! mask cell, state.2 + count)
  let lookupCell := fun (table : Array (Cell g)) (mask : Nat) =>
    (table[mask]?).getD (emptyCell g)
  let invariant := fun (n : Nat) (state : Array (Cell g) × Nat) =>
    ∀ mask, mask < 2 ^ g →
      if mask = 0 then (lookupCell state.1 mask).last = none
      else if mask ≤ n then
        (((lookupCell state.1 mask).last = none) ↔ maskSet g mask = ∅) ∧
          (∀ i : Fin g, (lookupCell state.1 mask).last = some i →
            i ∈ maskSet g mask)
      else (lookupCell state.1 mask).last = none
  let states := fun n => (List.range n).foldl step initial
  have hsizeAll : ∀ n, (states n).1.size = 2 ^ g := by
    intro n
    induction n with
    | zero => simp [states, initial]
    | succ n ih =>
        rw [show states (n + 1) = step (states n) n by
          simp [states, List.range_succ, List.foldl_append, step]]
        simp [step, Array.size_setIfInBounds, ih]
  have hprefix : ∀ n, n ≤ 2 ^ g - 1 → invariant n (states n) := by
    intro n
    induction n with
    | zero =>
        intro _
        intro mask hmask
        by_cases hzero : mask = 0
        · simp [invariant, lookupCell, states, initial, hzero,
            Array.getElem?_replicate, Nat.pow_pos, emptyCell]
        · have hnotle : ¬ mask ≤ 0 := by omega
          simp [invariant, lookupCell, states, initial, hzero, hnotle,
            Array.getElem?_replicate, hmask, emptyCell]
    | succ n ih =>
        intro hn
        have hnprev : n ≤ 2 ^ g - 1 := by omega
        have hprev := ih hnprev
        have hstates : states (n + 1) = step (states n) n := by
          simp [states, List.range_succ, List.foldl_append, step]
        rw [hstates]
        intro mask hmask
        by_cases hzero : mask = 0
        · subst mask
          have hprevZero := hprev 0 (Nat.pow_pos (by omega))
          simp [invariant, lookupCell] at hprevZero
          simp [invariant, step, lookupCell, Array.getElem?_setIfInBounds]
          exact hprevZero
        · by_cases hcurrent : mask = n + 1
          · subst mask
            have hidxBound : n + 1 < 2 ^ g := by omega
            have hsize := hsizeAll n
            have hfill := fillMask_last_none_iff C (n + 1) (states n).1
            have hmem := fillMask_last_mem C (n + 1) (states n).1
            have hnpos : n + 1 ≠ 0 := by omega
            simp only [invariant, lookupCell, if_neg hnpos, if_pos le_rfl]
            change
              ((((step (states n) n).1[n + 1]?).getD (emptyCell g)).last = none ↔
                maskSet g (n + 1) = ∅) ∧
                (∀ i : Fin g,
                  (((step (states n) n).1[n + 1]?).getD (emptyCell g)).last =
                    some i → i ∈ maskSet g (n + 1))
            simp [step, Array.getElem?_setIfInBounds, hidxBound, hsize]
            exact ⟨hfill, hmem⟩
          · have hidx : n + 1 ≠ mask := by omega
            have hprevMask := hprev mask hmask
            simp only [invariant, lookupCell] at hprevMask
            simp only [if_neg hzero] at hprevMask ⊢
            by_cases hle : mask ≤ n
            · have hprevGood := hprevMask
              simp only [if_pos hle] at hprevGood
              rcases hprevGood with ⟨hgood, hgoodMem⟩
              simp only [if_pos (by omega : mask ≤ n + 1)]
              change
                ((((step (states n) n).1[mask]?).getD (emptyCell g)).last = none ↔
                  maskSet g mask = ∅) ∧
                  (∀ i : Fin g,
                    (((step (states n) n).1[mask]?).getD (emptyCell g)).last =
                      some i → i ∈ maskSet g mask)
              simp [step, Array.getElem?_setIfInBounds, hidx]
              exact ⟨hgood, hgoodMem⟩
            · have hprevNone := hprevMask
              simp only [if_neg (by omega : ¬ mask ≤ n)] at hprevNone
              have hnone :
                  (((states n).1[mask]?).getD (emptyCell g)).last = none :=
                hprevNone
              simp only [if_neg (by omega : ¬ mask ≤ n + 1)]
              change
                (((step (states n) n).1[mask]?).getD (emptyCell g)).last = none
              simp [step, Array.getElem?_setIfInBounds, hidx]
              exact hnone
  let N := 2 ^ g - 1
  have hrun : runDP C = states N := by
    rfl
  rw [hrun]
  have hN : N ≤ 2 ^ g - 1 := le_rfl
  have hfinal := hprefix N hN
  change ∀ (mask : Nat), mask < 2 ^ g →
    ((((states N).1[mask]?).getD (emptyCell g)).last = none ↔
      maskSet g mask = ∅) ∧
    (∀ i : Fin g,
      (((states N).1[mask]?).getD (emptyCell g)).last = some i →
        i ∈ maskSet g mask)
  intro mask hmask
  have hnotzero : mask = 0 ∨ mask ≠ 0 := eq_or_ne mask 0
  rcases hnotzero with hzero | hnonzero
  · subst mask
    have h := hfinal 0 hmask
    simp only [invariant, lookupCell, if_pos rfl] at h
    have hset : maskSet g 0 = ∅ := by simp [maskSet]
    constructor
    · constructor
      · intro _
        exact hset
      · intro _
        exact h
    · intro i hi
      rw [h] at hi
      cases hi
  · have hle : mask ≤ N := by dsimp [N]; omega
    have h := hfinal mask hmask
    simp [invariant, lookupCell, hnonzero, hle] at h
    exact h

/-- The actual `runDP` table yields a nonrepeating reconstruction whose set
is exactly the represented mask, whenever enough fuel is supplied. -/
theorem runDP_reconstruct_nodup_exact {g : Nat} (C : Costs g)
    (fuel mask : Nat) (hmask : mask < 2 ^ g)
    (hcard : (maskSet g mask).card ≤ fuel) :
    (reconstruct (runDP C).1 fuel mask).Nodup ∧
      (reconstruct (runDP C).1 fuel mask).toFinset = maskSet g mask := by
  let table := (runDP C).1
  have hnone : ∀ (m : Nat), m < 2 ^ g →
      ((((table[m]?).getD (emptyCell g)).last = none) ↔
        maskSet g m = ∅) := by
    intro m hm
    exact (runDP_tableInvariant C m hm).1
  have hmem : ∀ (m : Nat) (i : Fin g), m < 2 ^ g →
      ((table[m]?).getD (emptyCell g)).last = some i →
        i ∈ maskSet g m := by
    intro m i hm hi
    exact (runDP_tableInvariant C m hm).2 i hi
  exact reconstruct_nodup_exact_of_tableInvariant table hnone hmem
    fuel mask hmask hcard
/-- The full-mask predecessor chain reconstructs each represented group
exactly once; this packages the actual `runDP` table invariant at full fuel. -/
theorem runDP_reconstruct_full_exact {g : Nat} (C : Costs g) :
    (reconstruct (runDP C).1 g (2 ^ g - 1)).Nodup ∧
      (reconstruct (runDP C).1 g (2 ^ g - 1)).toFinset =
        maskSet g (2 ^ g - 1) := by
  apply runDP_reconstruct_nodup_exact C g (2 ^ g - 1) ?_ ?_
  · have hp : 0 < 2 ^ g := Nat.pow_pos (by omega)
    omega
  · calc
      (maskSet g (2 ^ g - 1)).card ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = g := Finset.card_fin g




end
end GroupOrderMinimaxSubsetDP



open Classical

namespace GroupOrderMinimaxSubsetDP

noncomputable section

/-- The actual cost of choosing `i` last in `mask`. -/
def maskCandidate {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g) : Nat :=
  max ((table[mask - 2 ^ i.val]?).getD (emptyCell g)).peak
    (stepCost C (maskSet g (mask - 2 ^ i.val)) i)

/-- The executable fold step from `fillMask`, including its transition count. -/
def maskChooseStep {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (state : Option (Nat × Fin g) × Nat)
    (j : Nat) : Option (Nat × Fin g) × Nat :=
  if hj : j < g then
    if mask.testBit j then
      let i : Fin g := ⟨j, hj⟩
      let candidate := maskCandidate C mask table i
      let best' := match state.1 with
        | none => some (candidate, i)
        | some (p, old) => if candidate < p then some (candidate, i) else some (p, old)
      (best', state.2 + 1)
    else state
  else state

/-- A stored winner always records the actual candidate at that index. -/
theorem fillMask_last_peak_eq {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g)
    (h : (fillMask C mask table).1.last = some i) :
    (fillMask C mask table).1.peak = maskCandidate C mask table i := by
  let step := maskChooseStep C mask table
  let good := fun (s : Option (Nat × Fin g) × Nat) =>
    match s.1 with
    | none => True
    | some (p, j) => p = maskCandidate C mask table j
  have hstep : ∀ s, good s → ∀ j, good (step s j) := by
    intro s hs j
    rcases s with ⟨best, count⟩
    cases best with
    | none =>
        by_cases hj : j < g
        · by_cases ht : mask.testBit j
          · simp [step, maskChooseStep, good, hj, ht]
          · simp [step, maskChooseStep, good, hj, ht]
        · simp [step, maskChooseStep, good, hj]
    | some old =>
        rcases old with ⟨p, oldi⟩
        have hold : p = maskCandidate C mask table oldi := by simpa [good] using hs
        by_cases hj : j < g
        · by_cases ht : mask.testBit j
          · simp only [step, maskChooseStep, dif_pos hj, if_pos ht]
            split <;> simp [good, hold]
          · simp [step, maskChooseStep, good, hj, ht, hold]
        · simp [step, maskChooseStep, good, hj, hold]
  have hfold : ∀ (xs : List Nat) s, good s → good (xs.foldl step s) := by
    intro xs
    induction xs with
    | nil => intro s hs; simpa using hs
    | cons j xs ih =>
        intro s hs
        simp only [List.foldl_cons]
        exact ih (step s j) (hstep s hs j)
  have hg := hfold (List.range g) (none, 0) (by simp [good])
  have hfill : fillMask C mask table =
      match (List.range g).foldl step (none, 0) with
      | (none, count) => (emptyCell g, count)
      | (some (p, j), count) => (⟨p, some j⟩, count) := by
    unfold fillMask
    change (match (List.range g).foldl step (none, 0) with
      | (best, count) =>
        match best with
        | none => (emptyCell g, count)
        | some (p, j) => ((⟨p, some j⟩ : Cell g), count)) = _
    cases hs : (List.range g).foldl step (none, 0) with
    | mk best count =>
      cases best with
      | none => rfl
      | some entry => cases entry; rfl
  rw [hfill] at h ⊢
  cases hs : (List.range g).foldl step (none, 0) with
  | mk best count =>
      simp only [hs] at h ⊢
      cases best with
      | none => simp [emptyCell] at h
      | some entry =>
          rcases entry with ⟨p, j⟩
          simp only at h ⊢
          injection h with hij
          subst i
          have hgood : good (some (p, j), count) := by simpa [hs] using hg
          simpa [good] using hgood

/-- The executable scan chooses a peak no larger than any eligible last
group's candidate value. -/
theorem fillMask_peak_le_candidate {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g)) (i : Fin g) (hi : mask.testBit i.val = true) :
    (fillMask C mask table).1.peak ≤ maskCandidate C mask table i := by
  let step := maskChooseStep C mask table
  let target := maskCandidate C mask table i
  let good := fun (s : Option (Nat × Fin g) × Nat) =>
    match s.1 with
    | none => False
    | some (p, _) => p ≤ target
  have hstep : ∀ s, good s → ∀ j, good (step s j) := by
    intro s hs j
    rcases s with ⟨best, count⟩
    cases best with
    | none => simp [good] at hs
    | some old =>
        rcases old with ⟨p, oldi⟩
        have hold : p ≤ target := by simpa [good] using hs
        by_cases hj : j < g
        · by_cases ht : mask.testBit j
          · simp only [step, maskChooseStep, dif_pos hj, if_pos ht]
            split <;> simp only [good] <;> omega
          · simp [step, maskChooseStep, good, hj, ht, hold]
        · simp [step, maskChooseStep, good, hj, hold]
  have htarget : ∀ s, good (step s i.val) := by
    intro s
    rcases s with ⟨best, count⟩
    cases best with
    | none => simp [step, maskChooseStep, good, i.isLt, hi, target]
    | some old =>
        rcases old with ⟨p, oldi⟩
        have heta : (⟨i.val, i.isLt⟩ : Fin g) = i := Fin.ext rfl
        simp only [step, maskChooseStep, dif_pos i.isLt, if_pos hi]
        split <;> simp only [good, target, heta] at * <;> omega
  have hpreserve : ∀ (xs : List Nat) s, good s → good (xs.foldl step s) := by
    intro xs
    induction xs with
    | nil => intro s hs; simpa using hs
    | cons j xs ih =>
        intro s hs
        simp only [List.foldl_cons]
        exact ih (step s j) (hstep s hs j)
  have hcontains : ∀ (xs : List Nat) s, i.val ∈ xs → good (xs.foldl step s) := by
    intro xs
    induction xs with
    | nil => intro s hmem; simp at hmem
    | cons j xs ih =>
        intro s hmem
        simp only [List.mem_cons] at hmem
        simp only [List.foldl_cons]
        rcases hmem with heq | hmem
        · subst j
          exact hpreserve xs (step s i.val) (htarget s)
        · exact ih (step s j) hmem
  have hg := hcontains (List.range g) (none, 0) (List.mem_range.mpr i.isLt)
  have hfill : fillMask C mask table =
      match (List.range g).foldl step (none, 0) with
      | (none, count) => (emptyCell g, count)
      | (some (p, j), count) => (⟨p, some j⟩, count) := by
    unfold fillMask
    change (match (List.range g).foldl step (none, 0) with
      | (best, count) =>
        match best with
        | none => (emptyCell g, count)
        | some (p, j) => ((⟨p, some j⟩ : Cell g), count)) = _
    cases hs : (List.range g).foldl step (none, 0) with
    | mk best count =>
      cases best with
      | none => rfl
      | some entry => cases entry; rfl
  rw [hfill]
  cases hs : (List.range g).foldl step (none, 0) with
  | mk best count =>
      cases best with
      | none =>
          have hbad : good (none, count) := by simpa [hs] using hg
          simp [good] at hbad
      | some entry =>
          rcases entry with ⟨p, j⟩
          have hgood : good (some (p, j), count) := by simpa [hs] using hg
          simpa [good, target] using hgood

/-- A mask with no candidate receives the zero-valued empty cell. -/
theorem fillMask_last_none_peak_zero {g : Nat} (C : Costs g) (mask : Nat)
    (table : Array (Cell g))
    (h : (fillMask C mask table).1.last = none) :
    (fillMask C mask table).1.peak = 0 := by
  unfold fillMask at h ⊢
  split at * <;> split at * <;> simp_all [emptyCell]

end
end GroupOrderMinimaxSubsetDP



open Classical

namespace GroupOrderMinimaxSubsetDP
noncomputable section

/-- Folding an order records exactly the groups that occurred in it. -/
theorem orderState_set {g : Nat} (C : Costs g) (order : List (Fin g)) :
    (orderState C order).1 = order.toFinset := by
  induction order using List.reverseRecOn with
  | nil => simp [orderState]
  | append_singleton xs i ih =>
      simp only [orderState, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change insert i ((orderState C xs).1) = (xs ++ [i]).toFinset
      rw [ih]
      simp [List.toFinset_append, Finset.union_comm]

/-- Appending a group takes exactly the maximum of the previous peak and the
last transition cost, evaluated at the actual previous set. -/
theorem orderState_peak_snoc {g : Nat} (C : Costs g) (order : List (Fin g))
    (i : Fin g) :
    (orderState C (order ++ [i])).2 =
      max (orderState C order).2 (stepCost C order.toFinset i) := by
  simp only [orderState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change max (orderState C order).2 (stepCost C (orderState C order).1 i) = _
  rw [orderState_set]
  rfl

/-- The semantic Bellman conditions needed for optimality. These conditions
will be established for the actual table produced by `runDP`. -/
structure BellmanTableSpec {g : Nat} (C : Costs g) (table : Array (Cell g)) : Prop where
  emptyPeak : ∀ mask, mask < 2 ^ g → maskSet g mask = ∅ →
    ((table[mask]?).getD (emptyCell g)).peak = 0
  lowerCandidate : ∀ mask, mask < 2 ^ g → ∀ i : Fin g,
    i ∈ maskSet g mask →
    ((table[mask]?).getD (emptyCell g)).peak ≤ maskCandidate C mask table i
  chosenCandidate : ∀ mask, mask < 2 ^ g → ∀ i : Fin g,
    ((table[mask]?).getD (emptyCell g)).last = some i →
    ((table[mask]?).getD (emptyCell g)).peak = maskCandidate C mask table i
  noneIffEmpty : ∀ mask, mask < 2 ^ g →
    (((table[mask]?).getD (emptyCell g)).last = none ↔ maskSet g mask = ∅)
  chosenMem : ∀ mask, mask < 2 ^ g → ∀ i : Fin g,
    ((table[mask]?).getD (emptyCell g)).last = some i → i ∈ maskSet g mask

/-- Any duplicate-free order of a represented subset has peak at least the
Bellman table value for that subset. -/
theorem bellman_peak_le_order {g : Nat} (C : Costs g) (table : Array (Cell g))
    (hB : BellmanTableSpec C table) (order : List (Fin g)) :
    order.Nodup → ∀ mask, mask < 2 ^ g →
      order.toFinset = maskSet g mask →
      ((table[mask]?).getD (emptyCell g)).peak ≤ (orderState C order).2 := by
  induction order using List.reverseRecOn with
  | nil =>
      intro _ mask hmask hset
      have hempty : maskSet g mask = ∅ := by simpa using hset.symm
      rw [hB.emptyPeak mask hmask hempty]
      simp [orderState]
  | append_singleton xs i ih =>
      intro hnodup mask hmask hset
      have hnodupxs : xs.Nodup := (List.nodup_append.mp hnodup).1
      have hnotin : i ∉ xs := by
        intro hi
        have hdis := (List.nodup_append.mp hnodup).2.2 i hi i (by simp)
        exact hdis rfl
      have hi : i ∈ maskSet g mask := by
        rw [← hset]
        simp
      have hbit : mask.testBit i.val = true := by simpa [maskSet] using hi
      have hprevLt : mask - 2 ^ i.val < 2 ^ g :=
        lt_trans (predecessor_lt_of_testBit hbit) hmask
      have hprevSet : xs.toFinset = maskSet g (mask - 2 ^ i.val) := by
        rw [maskSet_predecessor_erase hbit, ← hset]
        have hnotinSet : i ∉ xs.toFinset := by simpa using hnotin
        simp [List.toFinset_append, Finset.union_comm, hnotinSet]
      have hprior := ih hnodupxs (mask - 2 ^ i.val) hprevLt hprevSet
      have hcandidate := hB.lowerCandidate mask hmask i hi
      rw [orderState_peak_snoc]
      unfold maskCandidate at hcandidate
      rw [← hprevSet] at hcandidate
      exact hcandidate.trans (max_le_max hprior (le_refl _))

/-- The actual predecessor chain attains the Bellman value whenever the
supplied fuel covers the represented subset. -/
theorem bellman_reconstruct_peak {g : Nat} (C : Costs g) (table : Array (Cell g))
    (hB : BellmanTableSpec C table) :
    ∀ fuel mask, mask < 2 ^ g → (maskSet g mask).card ≤ fuel →
      (orderState C (reconstruct table fuel mask)).2 =
        ((table[mask]?).getD (emptyCell g)).peak := by
  intro fuel
  induction fuel with
  | zero =>
      intro mask hmask hcard
      have hempty : maskSet g mask = ∅ := by
        apply Finset.card_eq_zero.mp
        omega
      rw [hB.emptyPeak mask hmask hempty]
      simp [reconstruct, orderState]
  | succ fuel ih =>
      intro mask hmask hcard
      cases hlast : ((table[mask]?).getD (emptyCell g)).last with
      | none =>
          have hempty := (hB.noneIffEmpty mask hmask).mp hlast
          rw [hB.emptyPeak mask hmask hempty]
          simp [reconstruct, hlast, orderState]
      | some i =>
          have hi := hB.chosenMem mask hmask i hlast
          have hbit : mask.testBit i.val = true := by simpa [maskSet] using hi
          have hpredSet := maskSet_predecessor_erase hbit
          have hpredCard : (maskSet g (mask - 2 ^ i.val)).card <
              (maskSet g mask).card := by
            rw [hpredSet]
            exact Finset.card_erase_lt_of_mem hi
          have hpredFuel : (maskSet g (mask - 2 ^ i.val)).card ≤ fuel := by omega
          have hpredBound : mask - 2 ^ i.val < 2 ^ g :=
            lt_trans (predecessor_lt_of_testBit hbit) hmask
          have hnone : ∀ m, m < 2 ^ g →
              (((table[m]?).getD (emptyCell g)).last = none ↔ maskSet g m = ∅) :=
            hB.noneIffEmpty
          have hmem : ∀ m (j : Fin g), m < 2 ^ g →
              ((table[m]?).getD (emptyCell g)).last = some j → j ∈ maskSet g m := by
            intro m j hm hj
            exact hB.chosenMem m hm j hj
          have hset := (reconstruct_nodup_exact_of_tableInvariant table hnone hmem
            fuel (mask - 2 ^ i.val) hpredBound hpredFuel).2
          rw [reconstruct_succ_eq table fuel mask i hlast, orderState_peak_snoc, hset]
          rw [ih (mask - 2 ^ i.val) hpredBound hpredFuel]
          exact (hB.chosenCandidate mask hmask i hlast).symm

/-- The final bit mask represents every group. -/
theorem maskSet_full (g : Nat) : maskSet g (2 ^ g - 1) = Finset.univ := by
  ext i
  simp [maskSet, Nat.testBit_two_pow_sub_one, i.isLt]

/-- The complete original claim follows once the actual executable table is
shown to satisfy the Bellman conditions. -/
theorem fullClaim_of_runDP_spec
    (hB : ∀ g (C : Costs g), BellmanTableSpec C (runDP C).1) : FullClaim := by
  intro g C
  have hmask : 2 ^ g - 1 < 2 ^ g := by
    have hp : 0 < 2 ^ g := Nat.pow_pos (by omega)
    omega
  have hcard : (maskSet g (2 ^ g - 1)).card ≤ g := by
    rw [maskSet_full]
    simp
  have hvalid : ValidOrder (reconstruct (runDP C).1 g (2 ^ g - 1)) := by
    have h := runDP_reconstruct_full_exact C
    unfold ValidOrder
    simpa [maskSet_full] using h
  refine ⟨hvalid, ?_, ?_, runDP_count_le g C⟩
  · exact bellman_reconstruct_peak C (runDP C).1 (hB g C) g (2 ^ g - 1) hmask hcard
  · intro other hother
    apply bellman_peak_le_order C (runDP C).1 (hB g C) other hother.1
      (2 ^ g - 1) hmask
    simpa [maskSet_full] using hother.2

end
end GroupOrderMinimaxSubsetDP



open Classical

namespace GroupOrderMinimaxSubsetDP

noncomputable section

def runDPStep {g : Nat} (C : Costs g)
    (state : Array (Cell g) × Nat) (k : Nat) : Array (Cell g) × Nat :=
  let mask := k + 1
  let (cell, count) := fillMask C mask state.1
  (state.1.set! mask cell, state.2 + count)

def runDPStates {g : Nat} (C : Costs g) (n : Nat) : Array (Cell g) × Nat :=
  (List.range n).foldl (runDPStep C)
    (Array.replicate (2 ^ g) (emptyCell g), 0)

theorem runDPStates_succ {g : Nat} (C : Costs g) (n : Nat) :
    runDPStates C (n + 1) = runDPStep C (runDPStates C n) n := by
  simp [runDPStates, List.range_succ, List.foldl_append, runDPStep]

theorem runDPStates_size {g : Nat} (C : Costs g) (n : Nat) :
    (runDPStates C n).1.size = 2 ^ g := by
  induction n with
  | zero => simp [runDPStates]
  | succ n ih =>
      rw [runDPStates_succ]
      simp [runDPStep, Array.size_setIfInBounds, ih]

theorem runDPStates_lookup_stable {g : Nat} (C : Costs g)
    (n d index : Nat) (hindex : index < n + 1) :
    ((runDPStates C (n + d)).1[index]?) = ((runDPStates C n).1[index]?) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show n + Nat.succ d = (n + d) + 1 by omega, runDPStates_succ]
      simp only [runDPStep, Array.set!]
      rw [Array.getElem?_setIfInBounds]
      · simp only [if_neg (by omega : n + d + 1 ≠ index)]
        exact ih
      

theorem runDP_eq_runDPStates {g : Nat} (C : Costs g) :
    runDP C = runDPStates C (2 ^ g - 1) := rfl

theorem runDP_cell_from_prefix {g : Nat} (C : Costs g)
    (mask : Nat) (hmask : 0 < mask) (hbound : mask < 2 ^ g) :
    ((runDPStates C mask).1[mask]?).getD (emptyCell g) =
      (fillMask C mask (runDPStates C (mask - 1)).1).1 := by
  have hsucc : mask - 1 + 1 = mask := by omega
  rw [← hsucc, runDPStates_succ]
  have hsize := runDPStates_size C (mask - 1)
  have hlt : mask < (runDPStates C (mask - 1)).1.size := by
    rw [hsize]
    exact hbound
  simp [runDPStep, Array.set!, Array.getElem?_setIfInBounds, hsize, hlt, hsucc, hbound]

theorem runDP_cell_stable_after_fill {g : Nat} (C : Costs g)
    (mask : Nat) (hmask : 0 < mask) (hfinal : mask ≤ 2 ^ g - 1) :
    ((runDP C).1[mask]?).getD (emptyCell g) =
      (fillMask C mask (runDPStates C (mask - 1)).1).1 := by
  rw [runDP_eq_runDPStates]
  have hbound : mask < 2 ^ g := by omega
  have hstable : ((runDPStates C (2 ^ g - 1)).1[mask]?) =
      ((runDPStates C mask).1[mask]?) := by
    have h := runDPStates_lookup_stable C mask (2 ^ g - 1 - mask) mask (by omega)
    simpa [Nat.add_sub_of_le hfinal] using h
  rw [hstable]
  exact runDP_cell_from_prefix C mask hmask hbound

theorem fillMask_congr_below {g : Nat} (C : Costs g) (mask : Nat)
    (table table' : Array (Cell g))
    (hlookup : ∀ k, k < mask → table[k]? = table'[k]?) :
    fillMask C mask table = fillMask C mask table' := by
  let step (t : Array (Cell g)) (s : Option (Nat × Fin g) × Nat) (j : Nat) :=
    if hj : j < g then
      if mask.testBit j then
        let i : Fin g := ⟨j, hj⟩
        let previous := mask - 2 ^ j
        let candidate := max ((t[previous]?).getD (emptyCell g)).peak
          (stepCost C (maskSet g previous) i)
        let best' := match s.1 with
          | none => some (candidate, i)
          | some (p, old) =>
            if candidate < p then some (candidate, i) else some (p, old)
        (best', s.2 + 1)
      else s
    else s
  have hstep : ∀ s j, step table s j = step table' s j := by
    intro s j
    by_cases hj : j < g
    · by_cases ht : mask.testBit j
      · have hprev : mask - 2 ^ j < mask :=
          predecessor_lt_of_testBit ht
        simp [step, hj, ht, hlookup (mask - 2 ^ j) hprev]
      · simp [step, hj, ht]
    · simp [step, hj]
  have hfold : ∀ (xs : List Nat) s,
      List.foldl (step table) s xs = List.foldl (step table') s xs := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons j xs ih =>
        intro s
        simp only [List.foldl_cons]
        rw [ih, hstep]
  change (match List.foldl (step table) (none, 0) (List.range g) with
    | (best, count) =>
      match best with
      | none => (emptyCell g, count)
      | some (p, i) => (⟨p, some i⟩, count)) = _
  rw [hfold]
  rfl

theorem runDP_fillMask_final_eq_cell {g : Nat} (C : Costs g)
    (mask : Nat) (hmask : 0 < mask) (hfinal : mask ≤ 2 ^ g - 1) :
    (fillMask C mask (runDP C).1).1 =
      ((runDP C).1[mask]?).getD (emptyCell g) := by
  have hbound : mask < 2 ^ g := by omega
  have hlookup : ∀ k, k < mask →
      (runDP C).1[k]? = (runDPStates C (mask - 1)).1[k]? := by
    intro k hk
    rw [runDP_eq_runDPStates]
    have hstable := runDPStates_lookup_stable C (mask - 1)
      (2 ^ g - 1 - (mask - 1)) k (by omega)
    have hle : mask - 1 ≤ 2 ^ g - 1 := by omega
    simpa [Nat.add_sub_of_le hle] using hstable
  have hfill := fillMask_congr_below C mask (runDP C).1
    (runDPStates C (mask - 1)).1 hlookup
  rw [hfill]
  exact (runDP_cell_stable_after_fill C mask hmask hfinal).symm

theorem runDP_fillMask_zero_eq {g : Nat} (C : Costs g) :
    (fillMask C 0 (runDP C).1).1 =
      ((runDP C).1[0]?).getD (emptyCell g) := by
  rw [runDP_eq_runDPStates]
  have hstable : (runDPStates C (2 ^ g - 1)).1[0]? =
      (runDPStates C 0).1[0]? := by
    have h := runDPStates_lookup_stable C 0 (2 ^ g - 1) 0 (by omega)
    simpa using h
  rw [hstable]
  simp [fillMask, runDPStates, Nat.pow_pos]

end
end GroupOrderMinimaxSubsetDP



namespace GroupOrderMinimaxSubsetDP
noncomputable section

/-- Index zero is never overwritten by the ascending-mask loop. -/
theorem runDP_zero_cell {g : Nat} (C : Costs g) :
    ((runDP C).1[0]?).getD (emptyCell g) = emptyCell g := by
  have hp : 0 < 2 ^ g := Nat.pow_pos (by omega)
  rw [runDP_eq_runDPStates]
  have hstable := runDPStates_lookup_stable C 0 (2 ^ g - 1) 0 (by omega)
  simpa [runDPStates, hp] using congrArg (fun o => o.getD (emptyCell g)) hstable

/-- The real executable table satisfies the semantic Bellman conditions. -/
theorem runDP_bellman_spec {g : Nat} (C : Costs g) :
    BellmanTableSpec C (runDP C).1 := by
  let table := (runDP C).1
  have hlookup : ∀ mask, 0 < mask → mask < 2 ^ g →
      (fillMask C mask table).1 = ((table[mask]?).getD (emptyCell g)) := by
    intro mask hpos hbound
    exact runDP_fillMask_final_eq_cell C mask hpos (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro mask hmask hempty
    by_cases hzero : mask = 0
    · subst mask
      simpa [table, emptyCell] using congrArg Cell.peak (runDP_zero_cell C)
    · have hlast : ((table[mask]?).getD (emptyCell g)).last = none :=
        ((runDP_tableInvariant C mask hmask).1).mpr hempty
      have heq := hlookup mask (by omega) hmask
      have hfillLast : (fillMask C mask table).1.last = none := by rw [heq]; exact hlast
      have hzeroPeak := fillMask_last_none_peak_zero C mask table hfillLast
      rw [heq] at hzeroPeak
      exact hzeroPeak
  · intro mask hmask i hi
    have hbit : mask.testBit i.val = true := by simpa [maskSet] using hi
    have hpos : 0 < mask := by
      by_contra h
      have hz : mask = 0 := by omega
      simp [hz] at hbit
    have hmin := fillMask_peak_le_candidate C mask table i hbit
    rw [hlookup mask hpos hmask] at hmin
    exact hmin
  · intro mask hmask i hlast
    by_cases hzero : mask = 0
    · subst mask
      have hz := congrArg Cell.last (runDP_zero_cell C)
      change ((table[0]?).getD (emptyCell g)).last = none at hz
      rw [hz] at hlast
      cases hlast
    · have heq := hlookup mask (by omega) hmask
      have hfillLast : (fillMask C mask table).1.last = some i := by rw [heq]; exact hlast
      have hchosen := fillMask_last_peak_eq C mask table i hfillLast
      rw [heq] at hchosen
      exact hchosen
  · intro mask hmask
    exact (runDP_tableInvariant C mask hmask).1
  · intro mask hmask i hi
    exact (runDP_tableInvariant C mask hmask).2 i hi

theorem provedGroupOrderMinimax : FullClaim := by
  apply fullClaim_of_runDP_spec
  intro g C
  exact runDP_bellman_spec C

end
end GroupOrderMinimaxSubsetDP


theorem solution : GroupOrderMinimaxSubsetDP.FullClaim := GroupOrderMinimaxSubsetDP.provedGroupOrderMinimax
