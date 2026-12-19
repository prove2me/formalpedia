-- Prove2me | solution 1 for cert246Data.nilResultBound_block_sound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:12:43.587839+00:00
-- url     : https://prove2.me/submissions/4fb224b9-8450-49e8-b12b-6482349a537a

import Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
import Mathlib.Algebra.BigOperators.Intervals
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

/- Excerpts merged from Sums, TableSound and BoundSound. The public statement uses the triangular offset directly. -/
namespace PG246Bounds
theorem sum_range_head {M : Type*} [AddCommMonoid M] (value : ℕ → M) (cursor count : ℕ) :
    ∑ offset ∈ Finset.range (count + 1), value (cursor + offset) =
      value cursor + ∑ offset ∈ Finset.range count, value (cursor + 1 + offset) := by
  rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun offset _ ↦ by
    rw [Nat.add_assoc, Nat.add_comm 1 offset])
/-- Entries preceding row `t + j` in a triangular walk beginning at row `t`. -/
def rowsBase (t j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (t + i + 1)

/-- Splitting the first row off a triangular walk. -/
theorem rowsBase_succ (t j : ℕ) : rowsBase t (j + 1) = t + 1 + rowsBase (t + 1) j :=
  sum_range_head (· + 1) t j

/-- Triangular row bases add along a split of the row index. -/
theorem rowsBase_add (t j : ℕ) : rowsBase 0 (t + j) = rowsBase 0 t + rowsBase t j := by
  simp [rowsBase, Finset.sum_range_add]

/-- The number of entries preceding triangular row `j`. -/
theorem rowsBase_zero (j : ℕ) : rowsBase 0 j = j * (j + 1) / 2 := by
  have hsum : rowsBase 0 j = ∑ i ∈ Finset.range (j + 1), i := by
    simp [rowsBase, Finset.sum_range_succ']
  rw [hsum, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
/-- The shifted packed leaf containing the field at table index `i`. -/
noncomputable def cursorAt (cs pmask width : ℕ) (tree : Lean.RArray ℕ) (i : ℕ) : ℕ :=
  (tree.get (i.shiftRight cs)).shiftRight (width * (i.land pmask))

/-- A packed table entry is the masked field of the cursor sitting at its index. -/
theorem treeAt_cursorAt (cs pmask width mask : ℕ) (tree : Lean.RArray ℕ) (i : ℕ) :
    cert246Data.treeAt cs pmask width mask tree i =
      (cursorAt cs pmask width tree i).land mask := by
  simp only [cert246Data.treeAt, cert246Data.eagerAt_eq]
  rfl

private theorem shiftRight_shiftRight (x a b : ℕ) :
    (x.shiftRight a).shiftRight b = x.shiftRight (a + b) :=
  (Nat.shiftRight_add x a b).symm

/-- Advancing a packed cursor either shifts within its leaf or loads the next leaf. -/
theorem cursorAt_next {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (i : ℕ) :
    (Bool.rec ((cursorAt cs pmask width tree i).shiftRight width) (tree.get (i.succ.shiftRight cs))
      ((i.land pmask).beq pmask) : ℕ) = cursorAt cs pmask width tree (i + 1) := by
  have hpositive : 0 < 2 ^ cs := Nat.two_pow_pos cs
  obtain rfl : pmask = 2 ^ cs - 1 := by omega
  have hland : ∀ x : ℕ, x.land (2 ^ cs - 1) = x % 2 ^ cs := (Nat.and_two_pow_sub_one_eq_mod · cs)
  have hshift : ∀ x : ℕ, x.shiftRight cs = x / 2 ^ cs := (Nat.shiftRight_eq_div_pow · cs)
  have hdecompose : 2 ^ cs * (i / 2 ^ cs) + i % 2 ^ cs = i := Nat.div_add_mod i (2 ^ cs)
  have hlt : i % 2 ^ cs < 2 ^ cs := Nat.mod_lt i hpositive
  unfold cursorAt
  rcases hboundary : (i.land (2 ^ cs - 1)).beq (2 ^ cs - 1) with _ | _
  · have hne : i % 2 ^ cs ≠ 2 ^ cs - 1 := hland i ▸ Nat.ne_of_beq_eq_false hboundary
    have hsmall : i % 2 ^ cs + 1 < 2 ^ cs := by omega
    have hsucc : i + 1 = 2 ^ cs * (i / 2 ^ cs) + (i % 2 ^ cs + 1) := by omega
    simp only [hshift, hland, hsucc, Nat.mul_add_mod, Nat.mul_add_div hpositive,
      Nat.mod_eq_of_lt hsmall, Nat.div_eq_of_lt hsmall, Nat.add_zero]
    exact shiftRight_shiftRight _ _ _
  · have heq : i % 2 ^ cs = 2 ^ cs - 1 := hland i ▸ Nat.eq_of_beq_eq_true hboundary
    have hsucc : i + 1 = 2 ^ cs * (i / 2 ^ cs + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmod : (i + 1) % 2 ^ cs = 0 := by rw [hsucc]; exact Nat.mul_mod_right _ _
    simp only [hland, hmod]
    rfl

/-- On or below the diagonal, `triIdx` is the ordinary triangular row offset. -/
theorem triIdx_eq {s t : ℕ} (h : s ≤ t) : cert246Data.triIdx s t = rowsBase 0 t + s := by
  unfold cert246Data.triIdx
  have hcompare : Nat.ble (Nat.succ t) s = false := by
    simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using Nat.not_le.mpr (Nat.lt_succ_of_le h)
  rw [hcompare, rowsBase_zero]
  rfl
private theorem resultWindowCons {P : ℕ → ℕ → Prop} {C : ℕ → Prop}
    {s index count : ℕ} (head : P s index)
    (tail : ∀ j < count, P (s + 1 + j) (index + 1 + j))
    (continuation : C (index + 1 + count)) :
    (∀ j < count + 1, P (s + j) (index + j)) ∧ C (index + (count + 1)) := by
  refine ⟨fun j hj ↦ ?_, by rwa [(by omega : index + (count + 1) = index + 1 + count)]⟩
  rcases j with _ | j
  · simpa using head
  · simpa [(by omega : s + (j + 1) = s + 1 + j),
      (by omega : index + (j + 1) = index + 1 + j)] using tail j (by omega)

private theorem resultScan_sound (check : ℕ → ℕ → ℕ → Bool) (next : ℕ → ℕ → ℕ)
    (cursor : ℕ → ℕ) (hnext : ∀ index, next index (cursor index) = cursor (index + 1))
    (continuation : ℕ → ℕ → Bool) : ∀ count s index : ℕ,
      Nat.rec
        (fun _ index' current ↦ continuation index' current)
        (fun _ inductionHypothesis s' index' current ↦
          Bool.rec false
            (inductionHypothesis s'.succ index'.succ (next index' current))
            (check s' index' current))
        count s index (cursor index) = true →
      (∀ j < count, check (s + j) (index + j) (cursor (index + j)) = true) ∧
        continuation (index + count) (cursor (index + count)) = true
  | 0, _, _, h => ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h⟩
  | count + 1, s, index, h => by
      dsimp only at h
      rw [hnext index] at h
      rcases hcheck : check s index (cursor index) with _ | _
      · simp [hcheck] at h
      · rw [hcheck] at h
        obtain ⟨hall, hcontinuation⟩ :=
          resultScan_sound check next cursor hnext continuation count s.succ index.succ h
        exact resultWindowCons (P := fun a b ↦ check a b (cursor b) = true)
          (C := fun b ↦ continuation b (cursor b) = true) hcheck hall hcontinuation

private noncomputable def resultRow (cs pmask width : ℕ) (tree : Lean.RArray ℕ)
    (check : ℕ → ℕ → ℕ → Bool) (continuation : ℕ → ℕ → ℕ → Bool) (t index current : ℕ) : Bool :=
  Nat.rec
    (fun _ index' current' ↦ continuation t.succ index' current')
    (fun _ inductionHypothesis s index' current' ↦
      Bool.rec false
        (inductionHypothesis s.succ index'.succ
          (Bool.rec (current'.shiftRight width)
            (tree.get (index'.succ.shiftRight cs)) ((index'.land pmask).beq pmask)))
        (check s t current'))
    t.succ 0 index current

private noncomputable def resultRows (cs pmask width : ℕ) (tree : Lean.RArray ℕ)
    (check : ℕ → ℕ → ℕ → Bool) (count t index current : ℕ) : Bool :=
  Nat.rec
    (fun _ _ _ ↦ true)
    (fun _ inductionHypothesis t' index' current' ↦
      resultRow cs pmask width tree check inductionHypothesis t' index' current')
    count t index current

private theorem resultRow_sound {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (check : ℕ → ℕ → ℕ → Bool)
    (continuation : ℕ → ℕ → ℕ → Bool) (t index : ℕ)
    (h : resultRow cs pmask width tree check continuation t index
      (cursorAt cs pmask width tree index) = true) :
    (∀ s ≤ t, check s t (cursorAt cs pmask width tree (index + s)) = true) ∧
      continuation (t + 1) (index + (t + 1))
        (cursorAt cs pmask width tree (index + (t + 1))) = true := by
  unfold resultRow at h
  obtain ⟨hall, hcontinuation⟩ := resultScan_sound _ _
    (cursorAt cs pmask width tree) (cursorAt_next hpmask) _ t.succ 0 index h
  refine ⟨fun s hs ↦ ?_, hcontinuation⟩
  simpa only [Nat.zero_add] using hall s (Nat.lt_succ_of_le hs)

private theorem resultRowsBase_shift (index t j s : ℕ) :
    index + (t + 1) + rowsBase (t + 1) j + s = index + rowsBase t (j + 1) + s := by
  rw [rowsBase_succ]
  omega

private theorem resultRows_sound {cs pmask width : ℕ} {tree : Lean.RArray ℕ}
    (hpmask : pmask + 1 = 2 ^ cs) (check : ℕ → ℕ → ℕ → Bool) :
    ∀ count t index,
      resultRows cs pmask width tree check count t index
          (cursorAt cs pmask width tree index) = true →
        ∀ j < count, ∀ s ≤ t + j,
          check s (t + j) (cursorAt cs pmask width tree (index + rowsBase t j + s)) = true
  | 0, _, _, _ => fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | count + 1, t, index, h => by
      intro j hj s hs
      unfold resultRows at h
      obtain ⟨hentry, hrest⟩ := resultRow_sound hpmask check _ t index h
      rcases j with _ | j
      · simpa [rowsBase] using hentry s (by omega)
      · have result := resultRows_sound hpmask check count t.succ (index + t.succ) hrest
          j (Nat.lt_of_succ_lt_succ hj) s (by omega)
        rwa [resultRowsBase_shift, (by omega : t.succ + j = t + (j + 1))] at result


end PG246Bounds
open PG246Bounds
theorem solution
    {outWidth pairCs pairPmask pairWidth pairMask coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)}
    {resultTree : Lean.RArray ℕ} {tLo tHi index : ℕ}
    (hpairPmask : pairPmask + 1 = 2 ^ pairCs) (hindex : index = tLo * (tLo + 1) / 2)
    (h : cert246Data.nilResultBoundLevelsCheck outWidth pairCs pairPmask pairWidth
      pairMask coeffT maxLevel sigEnc shifts pmasks widths masks trees resultTree
      tLo tHi index = true) :
    ∀ t, tLo ≤ t → t < tHi → ∀ s ≤ t,
      cert246Data.treeAt pairCs pairPmask pairWidth pairMask resultTree
          (cert246Data.triIdx s t) =
          (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).1 ∧
        (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
            shifts pmasks widths masks trees s t).2 < 2 ^ outWidth := by
  rw [← rowsBase_zero] at hindex
  let check : ℕ → ℕ → ℕ → Bool := fun s t current ↦
    let reconstructed := cert246Data.nilMomentPairPredLevels outWidth coeffT
      maxLevel sigEnc shifts pmasks widths masks trees s t
    Bool.and' (Nat.beq (Nat.land current pairMask) reconstructed.1)
      (Nat.blt reconstructed.2 (Nat.shiftLeft 1 outWidth))
  change resultRows pairCs pairPmask pairWidth resultTree check (tHi - tLo) tLo index
    (cursorAt pairCs pairPmask pairWidth resultTree index) = true at h
  intro t hlow hhigh s hst
  have hentry := resultRows_sound hpairPmask check (tHi - tLo) tLo index h
    (t - tLo) (by omega) s (by omega)
  have ht : tLo + (t - tLo) = t := by omega
  have htableIndex : index + rowsBase tLo (t - tLo) + s = cert246Data.triIdx s t := by
    rw [hindex, triIdx_eq hst, ← rowsBase_add, ht]
  rw [ht, htableIndex] at hentry
  simp only [check, Bool.and'_eq_and, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hentry
  rw [← treeAt_cursorAt] at hentry
  refine ⟨hentry.1, ?_⟩
  simpa only [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul] using hentry.2

