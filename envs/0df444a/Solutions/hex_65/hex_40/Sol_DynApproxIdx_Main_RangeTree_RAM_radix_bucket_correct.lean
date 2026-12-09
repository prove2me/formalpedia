-- Prove2me | solution 1 for DynApproxIdx.Main.RangeTree.RAM.radix_bucket_correct
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:11:25.625757+00:00
-- url     : https://prove2.me/submissions/8850d70c-1906-43be-b4f5-229ac947c271

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree

namespace DynApproxIdx.Main.RangeTree

section Merge
variable {α : Type} (key : α → ℕ)

private abbrev precedes (a b : α) : Bool := decide (key a ≤ key b)

/-- Stable merge is associative. Equality of keys favors the earlier run. -/
private theorem merge_assoc_keys (xs ys zs : List α) :
    (xs.merge ys (precedes key)).merge zs (precedes key) =
      xs.merge (ys.merge zs (precedes key)) (precedes key) := by
  match xs, ys, zs with
  | [], _, _ => simp
  | _, [], _ => simp
  | _, _, [] => simp
  | x :: xs, y :: ys, z :: zs =>
    by_cases hxy : key x ≤ key y
    · by_cases hyz : key y ≤ key z
      · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxy.trans hyz] using
          congrArg (List.cons x) (merge_assoc_keys xs (y :: ys) (z :: zs))
      · by_cases hxz : key x ≤ key z
        · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
            congrArg (List.cons x) (merge_assoc_keys xs (y :: ys) (z :: zs))
        · simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
            congrArg (List.cons z) (merge_assoc_keys (x :: xs) (y :: ys) zs)
    · by_cases hyz : key y ≤ key z
      · simpa [List.cons_merge_cons, precedes, hxy, hyz] using
          congrArg (List.cons y) (merge_assoc_keys (x :: xs) ys (z :: zs))
      · have hxz : ¬ key x ≤ key z := by omega
        simpa [List.cons_merge_cons, precedes, hxy, hyz, hxz] using
          congrArg (List.cons z) (merge_assoc_keys (x :: xs) (y :: ys) zs)
termination_by xs.length + ys.length + zs.length

private def mergeFold (xs : List α) : List α :=
  xs.foldr (fun a tail => [a].merge tail (precedes key)) []

private theorem mergeFold_append (xs ys : List α) :
    mergeFold key (xs ++ ys) = (mergeFold key xs).merge (mergeFold key ys) (precedes key) := by
  induction xs with
  | nil => simp [mergeFold]
  | cons a xs ih =>
    change [a].merge (mergeFold key (xs ++ ys)) _ = ([a].merge (mergeFold key xs) _).merge _ _
    rw [ih, merge_assoc_keys]

private theorem mergeSort_eq_fold (xs : List α) : xs.mergeSort (precedes key) = mergeFold key xs := by
  match xs with
  | [] => simp [mergeFold]
  | [a] => simp [mergeFold]
  | a :: b :: xs =>
    rw [List.mergeSort]
    simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
    rw [mergeSort_eq_fold, mergeSort_eq_fold, ← mergeFold_append, List.take_append_drop]
termination_by xs.length
decreasing_by all_goals simp; omega

theorem mergeSort_append_keys (xs ys : List α) :
    (xs ++ ys).mergeSort (fun a b => decide (key a ≤ key b)) =
      (xs.mergeSort (fun a b => decide (key a ≤ key b))).merge
        (ys.mergeSort (fun a b => decide (key a ≤ key b))) (fun a b => decide (key a ≤ key b)) := by
  change (xs ++ ys).mergeSort (precedes key) = (xs.mergeSort (precedes key)).merge _ _
  rw [mergeSort_eq_fold, mergeSort_eq_fold, mergeSort_eq_fold, mergeFold_append]

end Merge

/-- Adjacent dyadic runs merge in linear time even when the last run is truncated. -/
theorem catalog_parent (pts : Points) (l b : ℕ) :
    catalog pts (l+1) b = (catalog pts l (2*b)).merge (catalog pts l (2*b+1))
      (fun i j => decide ((point pts i).2.1 ≤ (point pts j).2.1)) := by
  let m := 2^l
  let xs := (xOrder pts).drop (2*b*m)
  have cut : (xs.take (m+m)) = xs.take m ++ (xs.drop m).take m := by
    rw [List.take_drop (l := xs) (i := m) (j := m)]
    simpa [List.take_take] using (List.take_append_drop m (xs.take (m+m))).symm
  have b0 : b * 2^(l+1) = 2*b*m := by dsimp [m]; ring
  have b1 : (2*b+1)*m = 2*b*m+m := by ring
  unfold catalog
  rw [b0]
  change (xs.take (2^(l+1))).mergeSort _ = ((xs.take m).mergeSort _).merge _ _
  have hm : 2^(l+1) = m+m := by dsimp [m]; ring
  rw [hm, cut, mergeSort_append_keys]
  simp [xs, List.drop_drop, b1, m]

end DynApproxIdx.Main.RangeTree
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree
namespace Radix

private theorem merge_filter_left {α} (r : α → α → Bool) (p : α → Bool) (xs ys : List α)
    (h : ∀ a ∈ xs, p a = false) : (xs.merge ys r).filter p = ys.filter p := by
  match xs, ys with
  | [], _ => simp
  | a::xs, [] => simpa using h
  | a::xs, b::ys =>
    have ha := h a (by simp)
    have ht (x) (hx : x ∈ xs) := h x (List.mem_cons_of_mem _ hx)
    cases e : r a b
    · simp only [List.cons_merge_cons,e,Bool.false_eq_true,if_false,List.filter_cons]
      rw [merge_filter_left r p (a::xs) ys h]
    · simp only [List.cons_merge_cons,e,if_true,List.filter_cons,ha,Bool.false_eq_true,if_false]
      rw [merge_filter_left r p xs (b::ys) ht,List.filter_cons]
termination_by xs.length+ys.length

private theorem merge_filter_right {α} (r : α → α → Bool) (p : α → Bool) (xs ys : List α)
    (h : ∀ a ∈ ys, p a = false) : (xs.merge ys r).filter p = xs.filter p := by
  match xs, ys with
  | _, [] => simp
  | [], b::ys => simpa using h
  | a::xs, b::ys =>
    have hb := h b (by simp)
    have ht (x) (hx : x ∈ ys) := h x (List.mem_cons_of_mem _ hx)
    cases e : r a b
    · simp only [List.cons_merge_cons,e,Bool.false_eq_true,if_false,List.filter_cons,hb]
      rw [merge_filter_right r p (a::xs) ys ht,List.filter_cons]
    · simp only [List.cons_merge_cons,e,if_true,List.filter_cons]
      rw [merge_filter_right r p xs (b::ys) h]
termination_by xs.length+ys.length

/-- Stable distribution of a globally sorted stream into a bucket gives exactly
the stable sort of the original contiguous block, including all ties. -/
theorem bucket_sort {α} (key : α → ℕ) (p : α → Bool) (before block after : List α)
    (h₁ : ∀ i ∈ before, p i = false) (h₂ : ∀ i ∈ block, p i = true)
    (h₃ : ∀ i ∈ after, p i = false) :
    (byKey key (before ++ (block ++ after))).filter p = byKey key block := by
  unfold byKey
  rw [mergeSort_append_keys,merge_filter_left _ _ _ _ (fun x hx => h₁ x (List.mem_mergeSort.mp hx))]
  rw [mergeSort_append_keys,merge_filter_right _ _ _ _ (fun x hx => h₃ x (List.mem_mergeSort.mp hx))]
  exact List.filter_eq_self.mpr (fun x hx => h₂ x (List.mem_mergeSort.mp hx))

theorem bucket_catalog (pts : Points) (l b : ℕ) :
    ((yStream pts).filter (fun i => decide (bucketID pts l i = b))) = catalog pts l b := by
  let xs := xOrder pts
  let size := 2^l
  let base := b*size
  let A := xs.take base
  let B := (xs.drop base).take size
  let C := (xs.drop base).drop size
  have split : xs = A ++ (B ++ C) := by simp [A,B,C]
  have pos : 0 < size := Nat.two_pow_pos _
  have nodup : xs.Nodup := RAM.xOrder_nodup _
  have idx (j) (hj : j < xs.length) : xs.idxOf xs[j] = j := by simp [nodup]
  let keep := fun i => decide (bucketID pts l i = b)
  have cond (i) : keep i = true ↔ base ≤ xs.idxOf i ∧ xs.idxOf i < base+size := by
    change decide (xs.idxOf i / size = b) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro eq; constructor
      · exact (Nat.le_div_iff_mul_le pos).mp eq.ge
      · have ht := (Nat.div_lt_iff_lt_mul pos).mp (show xs.idxOf i / size < b+1 by omega)
        simpa [base,Nat.add_mul] using ht
    · intro ⟨le,lt⟩
      have lo := (Nat.le_div_iff_mul_le pos).mpr le
      have hi := (Nat.div_lt_iff_lt_mul pos).mpr (show xs.idxOf i < (b+1)*size by simpa [base,Nat.add_mul] using lt)
      omega
  have aa (i) (ha : i ∈ A) : keep i = false := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    have lim : j < min base xs.length := by simpa [A] using hj
    have eq : A[j] = xs[j]'(by omega) := List.getElem_take ..
    rw [eq,Bool.eq_false_iff]; intro h; have bad := (cond _).mp h
    rw [idx] at bad; omega
  have bb (i) (hb : i ∈ B) : keep i = true := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
    have lim : j < min size (xs.length-base) := by simpa [B] using hj
    have eq : B[j] = xs[base+j]'(by omega) := by simp [B,List.getElem_take,List.getElem_drop]
    rw [eq,cond,idx]; omega
  have cc (i) (hc : i ∈ C) : keep i = false := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    have lim : j < xs.length-(base+size) := by simpa [C] using hj
    have eq : C[j] = xs[base+(size+j)]'(by omega) := by simp only [C,List.getElem_drop]
    rw [eq,Bool.eq_false_iff]; intro h; have bad := (cond _).mp h
    rw [idx] at bad; omega
  change (byKey _ xs).filter keep = byKey _ B
  conv_lhs => rw [split]
  exact bucket_sort _ keep A B C aa bb cc

end Radix
end DynApproxIdx.Main.RangeTree

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM

theorem solution : ∀ (pts : Points) (l b : ℕ), ((Radix.yStream pts).filter (fun i => decide (Radix.bucketID pts l i = b))) = catalog pts l b := by
  exact Radix.bucket_catalog
