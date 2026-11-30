-- Prove2me | solution 1 for LefebvreVariations.steiner_quadruple_system_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:13:37.470817+00:00
-- url     : https://prove2.me/submissions/adb63529-465d-4cdd-90a1-af1d039c0565

import Definitions.hex_f6.hex_d5.Def_SteinerSystem
import Mathlib

open Finset

namespace SteinerMask

/-- The subset of `Fin n` whose indicator bits are the binary digits of `m`. -/
def toFS (n m : ℕ) : Finset (Fin n) := univ.filter (fun i => m.testBit i.val)

/-- Number of set bits of `x` below `n`. -/
def pc (n x : ℕ) : ℕ := #((range n).filter (fun j => x.testBit j))

/-- The bitmask `∑ i ∈ c, 2 ^ i` of a subset of `Fin n`. -/
def ofFS {n : ℕ} (c : Finset (Fin n)) : ℕ := ∑ j ∈ c.map Fin.valEmbedding, 2 ^ j

def checkSized (n k : ℕ) (L : List ℕ) : Bool := L.all (fun m => pc n m == k)

lemma testBit_ofFS {n : ℕ} (c : Finset (Fin n)) (j : ℕ) :
    (ofFS c).testBit j = true ↔ j ∈ c.map Fin.valEmbedding := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, ofFS, Finset.toFinset_bitIndices_sum_two_pow]

lemma toFS_ofFS {n : ℕ} (c : Finset (Fin n)) : toFS n (ofFS c) = c := by
  ext i
  simp [toFS, testBit_ofFS, Fin.val_inj]

lemma ofFS_lt {n : ℕ} (c : Finset (Fin n)) : ofFS c < 2 ^ n :=
  Nat.geomSum_lt le_rfl (by simp)

lemma map_toFS (n m : ℕ) :
    (toFS n m).map Fin.valEmbedding = (range n).filter (fun j => m.testBit j) := by
  ext j
  simp only [toFS, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hj, hb⟩
    exact ⟨⟨j, hj⟩, hb, rfl⟩

lemma card_toFS (n m : ℕ) : #(toFS n m) = pc n m := by
  rw [pc, ← map_toFS, card_map]

lemma subset_toFS_iff {n : ℕ} (c : Finset (Fin n)) (m : ℕ) :
    c ⊆ toFS n m ↔ ofFS c &&& m = ofFS c := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases hx : (ofFS c).testBit j
    · rfl
    · have hj : j ∈ c.map Fin.valEmbedding := (testBit_ofFS c j).mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      have := h hi
      simp only [toFS, mem_filter, mem_univ, true_and] at this
      simp [this]
  · intro h i hi
    have hx : (ofFS c).testBit i = true :=
      (testBit_ofFS c i).mpr (mem_map_of_mem _ hi)
    rw [← h, Nat.testBit_land] at hx
    simp only [toFS, mem_filter, mem_univ, true_and]
    simp only [Bool.and_eq_true] at hx
    exact hx.2

lemma sized_of_check {n k : ℕ} (L : List ℕ) (h : checkSized n k L = true) :
    ∀ b ∈ (L.map (toFS n)).toFinset, #b = k := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have := List.all_eq_true.mp h m hm
  rw [card_toFS]
  simpa using this

/-- Exactly one mask in `L` contains all bits of `x`. -/
def good (L : List ℕ) (x : ℕ) : Bool := (L.filter (fun m => x &&& m == x)).length == 1

def m3 (i j k : ℕ) : ℕ := 2 ^ i + 2 ^ j + 2 ^ k

/-- `good` holds for every 3-bit mask `2^i + 2^j + 2^k` with `i < j < k < n`. -/
def checkCover3 (n : ℕ) (L : List ℕ) : Bool :=
  (List.range n).all fun k => (List.range k).all fun j => (List.range j).all fun i =>
    good L (m3 i j k)

lemma good_of_check3 {n : ℕ} {L : List ℕ} (h : checkCover3 n L = true) {a b d : ℕ}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : a < n) (hb : b < n) (hd : d < n) :
    good L (m3 a b d) = true := by
  have key : ∀ i j k, i < j → j < k → k < n → good L (m3 i j k) = true := by
    intro i j k hij hjk hk
    simp only [checkCover3, List.all_eq_true, List.mem_range] at h
    exact h k hk j hjk i hij
  have e1 : ∀ x y z, m3 x y z = m3 y x z := by intros; simp only [m3]; ring
  have e2 : ∀ x y z, m3 x y z = m3 x z y := by intros; simp only [m3]; ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne had with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbd with h3 | h3
  · exact key a b d h1 h3 hd
  · rw [e2]; exact key a d b h2 h3 hb
  · omega
  · rw [e2, e1]; exact key d a b h2 h1 hb
  · rw [e1]; exact key b a d h1 h2 hd
  · omega
  · rw [e1, e2]; exact key b d a h3 h2 ha
  · rw [e1, e2, e1]; exact key d b a h3 h1 ha

lemma ofFS_three {n : ℕ} (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ofFS ({a, b, d} : Finset (Fin n)) = m3 a.val b.val d.val := by
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have had' : a.val ≠ d.val := Fin.val_ne_of_ne had
  have hbd' : b.val ≠ d.val := Fin.val_ne_of_ne hbd
  simp [ofFS, m3, Finset.sum_insert, hab', had', hbd', add_assoc]

lemma cover_of_good {n : ℕ} (L : List ℕ) (c : Finset (Fin n)) (h1 : good L (ofFS c) = true) :
    ∃! b ∈ (L.map (toFS n)).toFinset, c ⊆ b := by
  simp only [good, beq_iff_eq] at h1
  obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp h1
  have hmem : m ∈ L.filter (fun m => ofFS c &&& m == ofFS c) := by rw [hm]; simp
  rw [List.mem_filter, beq_iff_eq] at hmem
  refine ⟨toFS n m, ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hmem.1),
    (subset_toFS_iff c m).mpr hmem.2⟩, ?_⟩
  rintro b' ⟨hb', hcb'⟩
  obtain ⟨m', hm'L, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb')
  have : m' ∈ L.filter (fun m => ofFS c &&& m == ofFS c) :=
    List.mem_filter.mpr ⟨hm'L, beq_iff_eq.mpr ((subset_toFS_iff c m').mp hcb')⟩
  rw [hm, List.mem_singleton] at this
  rw [this]

lemma cover_of_check3 {n : ℕ} (L : List ℕ) (h : checkCover3 n L = true)
    (c : Finset (Fin n)) (hc : #c = 3) : ∃! b ∈ (L.map (toFS n)).toFinset, c ⊆ b := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hc
  apply cover_of_good
  rw [ofFS_three a b d hab had hbd]
  exact good_of_check3 h (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne had) (Fin.val_ne_of_ne hbd)
    a.isLt b.isLt d.isLt

end SteinerMask

/-- Bitmasks of the 91 blocks. -/
def sqs14Masks : List ℕ := [2055, 523, 275, 8227, 195, 5123, 45, 4117, 8261, 645, 1285, 2073, 329, 9225, 4233, 8721, 113, 1169, 417, 10369, 12545, 2817, 4641, 3105, 1601, 6209, 270, 102, 4230, 1046, 8710, 1066, 154, 2210, 562, 4386, 1666, 8578, 834, 3330, 9282, 6658, 4170, 10250, 2130, 12306, 540, 12300, 340, 2436, 4868, 8484, 2628, 3084, 204, 1572, 180, 10260, 6180, 5188, 9348, 4152, 1112, 8472, 2152, 808, 8360, 8776, 1416, 2696, 6408, 5640, 2352, 9264, 8400, 4688, 912, 6288, 5392, 3600, 1376, 736, 12384, 5280, 10784, 4544, 3264, 10560, 12928, 9984, 15360]

lemma sqs14_sized_check : SteinerMask.checkSized 14 4 sqs14Masks = true := by decide +kernel

lemma sqs14_cover_check : SteinerMask.checkCover3 14 sqs14Masks = true := by decide +kernel

theorem solution : Nonempty (SteinerSystem 14 4 3) :=
  ⟨{ blocks := (sqs14Masks.map (SteinerMask.toFS 14)).toFinset,
      sized := SteinerMask.sized_of_check sqs14Masks sqs14_sized_check,
      cover := SteinerMask.cover_of_check3 sqs14Masks sqs14_cover_check }⟩
