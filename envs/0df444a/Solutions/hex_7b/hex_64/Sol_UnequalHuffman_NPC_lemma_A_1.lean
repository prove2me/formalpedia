-- Prove2me | solution 1 for UnequalHuffman.NPC.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:36:21.80026+00:00
-- url     : https://prove2.me/submissions/589a5b3e-7ff1-41a2-9955-2936bde52eaa

import Definitions.hex_14.hex_a1.Def_UnequalHuffman_NPC_IntervalPenalty
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unequal-cost binary Huffman coding, Lemma A.1

For a vertex with z right edges and h levels remaining, use the potential
2^h (z² + hz). Its increase when replaced by both children depends only
on h. Telescoping over levels recovers the offset from the leaf profile.
The remaining proof works row by row with the sorted coordinates.
-/

namespace HuffmanA1
open UnequalHuffman.NPC IntervalData Finset
abbrev Word := List Bool
def L (T : OTree) (t : ℕ) := T.leaves.filter fun v => v.length = t
def B (T : OTree) (t : ℕ) := T.internals.filter fun v => v.length = t
def child (b : Bool) (v : Word) := v ++ [b]

variable {T : OTree} {J : IntervalData}

lemma split_level (hf : T.IsFull) (t : ℕ) :
    L T (t+1) ∪ B T (t+1) =
    (B T t).image (child false) ∪ (B T t).image (child true) := by
  ext w
  have side : w ∈ L T (t+1) ∪ B T (t+1) ↔ w ∈ T.verts ∧ w.length = t+1 := by
    simp only [L,B,OTree.leaves,OTree.internals,mem_union,mem_filter]
    tauto
  rw [side,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨hw,hlen⟩
    obtain ⟨v,b,rfl⟩ : ∃ v : Word, ∃ b : Bool, w = v ++ [b] := by
      cases w using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton v b => exact ⟨v,b,rfl⟩
    have hv := T.prefix_closed _ hw v ⟨[b],rfl⟩
    have hi : v ∈ B T t := by
      simp only [B,OTree.internals,mem_filter]
      exact ⟨⟨hv,by cases b; exact Or.inl hw; exact Or.inr hw⟩,
        by simpa using hlen⟩
    cases b
    · exact Or.inl ⟨v,hi,rfl⟩
    · exact Or.inr ⟨v,hi,rfl⟩
  · have aux (v : Word) (hv : v ∈ B T t) (b : Bool) :
        child b v ∈ T.verts ∧ (child b v).length = t+1 := by
      simp only [B,OTree.internals,mem_filter] at hv
      have e := hf v hv.1.1
      refine ⟨?_, by simp [child,hv.2]⟩
      unfold child
      cases b
      · exact hv.1.2.elim id e.mpr
      · exact hv.1.2.elim e.mp id
    rintro (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact aux v hv _
    · exact aux v hv _

/-- Count each child of an internal vertex exactly once. -/
lemma level_sum (hf : T.IsFull) (t : ℕ) (f : Word → ℤ) :
    (∑ v ∈ L T (t+1), f v) + (∑ v ∈ B T (t+1), f v) =
    ∑ v ∈ B T t, (f (child false v) + f (child true v)) := by
  have hdis : Disjoint (L T (t+1)) (B T (t+1)) := by
    rw [disjoint_left]
    simp only [L,B,OTree.leaves,OTree.internals,mem_filter]
    tauto
  have hch : Disjoint ((B T t).image (child false)) ((B T t).image (child true)) := by
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h1
    obtain ⟨u,hu,he⟩ := mem_image.mp h2
    have hh := (List.append_inj (show u ++ [true] = v ++ [false] from he)
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)).2
    simp at hh
  have inj (b : Bool) : Set.InjOn (child b) ↑(B T t) :=
    fun _ _ _ _ h => List.append_cancel_right h
  rw [← sum_union hdis,split_level hf,sum_union hch,sum_image (inj false),
    sum_image (inj true),sum_add_distrib]

lemma root_level (h : IsProfileTree J.counts T) : B T 0 = {[]} := by
  have hc : (L T 0).card = 0 := (h.2 0).trans (by simp [profileCount])
  have hr : [] ∉ L T 0 := by rw [card_eq_zero.mp hc]; simp
  simp [L,OTree.leaves,T.root_mem] at hr
  ext v
  simp [B,OTree.internals]
  have hr0 := T.root_mem
  have hr1 : [false] ∈ T.verts ∨ [true] ∈ T.verts := or_iff_not_imp_left.mpr hr
  aesop

lemma count_eq (h : IsProfileTree J.counts T) (t : ℕ) :
    intCount J.counts t = ((B T t).card : ℤ) := by
  induction t with
  | zero => simp [intCount,root_level h]
  | succ t ih =>
    have e := level_sum h.1 t (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    rw [intCount,ih,← h.2]
    change 2 * _ - ((L T (t+1)).card : ℤ) = _
    linarith

/-- A deepest vertex must be a leaf, so there is no internal vertex at H. -/
lemma last_level (h : IsProfileTree J.counts T) : B T J.length = ∅ := by
  obtain ⟨w,hw,hm⟩ := exists_max_image T.verts List.length ⟨[],T.root_mem⟩
  have hn (b : Bool) : w ++ [b] ∉ T.verts := by
    intro he
    simpa using hm _ he
  have hl : w ∈ L T w.length :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hn false,hn true⟩,rfl⟩
  have he : w.length ≤ J.length := by
    by_contra! hh
    have hc : (L T w.length).card = 0 := by
      rw [show (L T w.length).card = _ from h.2 w.length]
      have le : J.counts.length ≤ w.length - 1 := by simp [counts]; omega
      simp [profileCount,show w.length ≠ 0 by omega,List.getD_eq_getElem?_getD,
        List.getElem?_eq_none le]
    rw [card_eq_zero.mp hc] at hl
    simp at hl
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hlen⟩ := mem_filter.mp hv
  obtain ⟨_,hc⟩ := mem_filter.mp hv
  rcases hc with hc|hc <;> have hh := hm _ hc <;> simp [hlen] at hh <;> omega

/-- Potential for a vertex with h levels remaining and z right edges. -/
def F (h z : ℕ) : ℤ := 2^h * ((z:ℤ)^2 + (h:ℤ)*z)

lemma step (h z : ℕ) :
    F h z + F h (z+1) = F (h+1) z + 2^h * ((h+1 : ℕ) : ℤ) := by
  unfold F
  push_cast
  ring

def internalSum (T : OTree) (H t : ℕ) : ℤ :=
  ∑ v ∈ B T t, F (H-t) (v.count true)

/-- Sorting preserves sums of functions of the coordinates. -/
lemma as_coords (T : OTree) (t : ℕ) (f : ℕ → ℤ) :
    ((T.leafCoords t).map f).sum = ∑ v ∈ L T t, f (v.count true) := by
  unfold OTree.leafCoords
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  rfl

lemma telescope (h : IsProfileTree J.counts T) (t : ℕ) (ht : t < J.length) :
    ((T.leafCoords (t+1)).map (F (J.length-(t+1)))).sum =
      intCount J.counts t * 2^(J.length-t-1) * ((J.length-t : ℕ) : ℤ)
      - (internalSum T J.length (t+1) - internalSum T J.length t) := by
  let m := J.length-(t+1)
  have he : J.length-t = m+1 := by unfold m; omega
  have hh := level_sum h.1 t (fun v => F m (v.count true))
  have heq (v : Word) :
      F m ((child false v).count true) + F m ((child true v).count true) =
      F (m+1) (v.count true) + 2^m * ((m+1 : ℕ) : ℤ) := by
    simpa [child,List.count_append] using step m (v.count true)
  simp only [heq,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  rw [as_coords,count_eq h, he, Nat.add_sub_cancel]
  unfold internalSum
  rw [he]
  change (∑ v ∈ L T (t+1), F m (v.count true)) =
    _ - ((∑ v ∈ B T (t+1), F m (v.count true)) - _)
  rw [mul_assoc]
  linear_combination hh

/-- Sum the increases in potential. Both internal boundary terms vanish. -/
lemma moment (h : IsProfileTree J.counts T) :
    (∑ t ∈ Icc 1 J.length, ((T.leafCoords t).map (F (J.length-t))).sum) = J.Sstar := by
  have hi : Icc 1 J.length = Ico 1 (J.length+1) := by ext; simp
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have e := sum_congr (s₁ := range J.length) rfl
    (fun t ht => telescope h t (mem_range.mp ht))
  simp only [Nat.add_comm 1]
  rw [e, sum_sub_distrib, sum_range_sub]
  have left : internalSum T J.length 0 = 0 := by simp [internalSum,root_level h,F]
  have right : internalSum T J.length J.length = 0 := by simp [internalSum,last_level h]
  rw [left,right,sub_zero,sub_zero]
  rfl

abbrev Pair := ℤ × ℤ
def coeff (m : ℕ) (p : Pair) : ℤ := -(2:ℤ)^m * (p.1+p.2+m)
def offset (m : ℕ) (p : Pair) : ℤ := 2^m * p.1 * p.2
def cost (m : ℕ) (p : Pair) (z : ℕ) : ℤ := 2^m * ((z:ℤ)-p.1) * ((z:ℤ)-p.2)
def linear (m : ℕ) (r : List Pair) (l : List ℕ) :=
  (List.zipWith (fun (g : ℤ) (z : ℕ) => g*z) (r.map (coeff m)) l).sum
def loss (m : ℕ) (r : List Pair) (l : List ℕ) := (List.zipWith (cost m) r l).sum

lemma row_ok (hj : J.IsIntervalSystem) (t : ℕ) :
    (∀ p ∈ J.row t, p.1 ≤ p.2 ∧ p.2 ≤ p.1+1) ∧
    ((J.row t).map Prod.fst).Pairwise (· ≤ ·) ∧
    ((J.row t).map Prod.snd).Pairwise (· ≤ ·) := by
  unfold row
  split
  · simp
  rw [List.getD_eq_getElem?_getD]
  cases e : J[t-1]? with
  | none => simp
  | some r =>
    obtain ⟨hl,he⟩ := List.getElem?_eq_some_iff.mp e
    exact hj r (he ▸ List.getElem_mem hl)

lemma ordered (hj : J.IsIntervalSystem) (t : ℕ) :
    (J.gRow t).Pairwise (· ≥ ·) := by
  obtain ⟨_,hl,hr⟩ := row_ok hj t
  rw [List.pairwise_map,List.pairwise_iff_getElem] at hl hr
  rw [gRow,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj' hij
  exact mul_le_mul_of_nonpos_left
    (add_le_add_left (add_le_add (hl i j hi hj' hij) (hr i j hi hj' hij)) _)
    (neg_nonpos.mpr (by positivity))

lemma lengths (h : IsProfileTree J.counts T) (t : ℕ) :
    (J.row t).length = (T.leafCoords t).length := by
  have he : (T.leafCoords t).length = T.leafCount t := by
    simp [OTree.leafCoords, OTree.leafCount]
    rfl
  rw [he,h.2 t,row,profileCount,counts]
  split
  · rfl
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases J[t-1]? <;> rfl

lemma expand_row (m : ℕ) (r : List Pair) (l : List ℕ) (hlen : r.length = l.length) :
    loss m r l = linear m r l + (l.map (F m)).sum + (r.map (offset m)).sum := by
  induction r generalizing l with
  | nil => cases l <;> simp_all [linear,loss]
  | cons p r ih =>
    cases l with
    | nil => simp at hlen
    | cons z l =>
      have he := ih l (Nat.succ.inj hlen)
      simp only [loss,linear,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at he ⊢
      rw [he]
      unfold cost coeff offset F
      ring

/-- No integer lies strictly between the endpoints of a width-one interval. -/
lemma cell (m : ℕ) (p : Pair) (z : ℕ) (h : p.1 ≤ p.2 ∧ p.2 ≤ p.1+1) :
    0 ≤ cost m p z ∧ (cost m p z = 0 ↔ p.1 ≤ (z:ℤ) ∧ (z:ℤ) ≤ p.2) := by
  unfold cost
  constructor
  · rw [mul_assoc]
    apply mul_nonneg (by positivity)
    by_cases hz : (z:ℤ) ≤ p.1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  · have hn : (2:ℤ)^m ≠ 0 := by positivity
    simp only [mul_eq_zero,hn,false_or]
    omega

lemma row_cost (m : ℕ) (r : List Pair) (l : List ℕ) (hlen : r.length = l.length)
    (hok : ∀ p ∈ r, p.1 ≤ p.2 ∧ p.2 ≤ p.1+1) :
    0 ≤ loss m r l ∧ (loss m r l = 0 ↔
      List.Forall₂ (fun (p : Pair) (z : ℕ) => p.1 ≤ (z:ℤ) ∧ (z:ℤ) ≤ p.2) r l) := by
  induction r generalizing l with
  | nil => cases l <;> simp_all [loss]
  | cons p r ih =>
    cases l with
    | nil => simp at hlen
    | cons z l =>
      obtain ⟨hp,he⟩ := cell m p z (hok p (by simp))
      obtain ⟨hr,her⟩ := ih l (Nat.succ.inj hlen) (fun q hq => hok q (by simp [hq]))
      change 0 ≤ cost m p z + loss m r l ∧ (cost m p z + loss m r l = 0 ↔ _)
      refine ⟨add_nonneg hp hr,?_⟩
      rw [show cost m p z + loss m r l = 0 ↔ cost m p z = 0 ∧ loss m r l = 0 by omega,
        he,her]
      simp

lemma identity (h : IsProfileTree J.counts T) : J.Q T - J.Q0 = J.penalty T := by
  let s := Icc 1 J.length
  have he := sum_congr (s₁ := s) rfl (fun t _ =>
    expand_row (J.length-t) (J.row t) (T.leafCoords t) (lengths h t))
  rw [sum_add_distrib,sum_add_distrib] at he
  unfold s at he
  rw [moment h] at he
  change J.Q T - (-J.Sstar - ∑ t ∈ Icc 1 J.length,
    ((J.row t).map (offset (J.length-t))).sum) =
      ∑ t ∈ Icc 1 J.length, loss (J.length-t) (J.row t) (T.leafCoords t)
  rw [he]
  change J.Q T - (-J.Sstar - _) = J.Q T + J.Sstar + _
  ring

lemma exact_penalty (hj : J.IsIntervalSystem) (h : IsProfileTree J.counts T) :
    0 ≤ J.penalty T ∧ (J.penalty T = 0 ↔ J.Respects T) := by
  let f (t : ℕ) := loss (J.length-t) (J.row t) (T.leafCoords t)
  have hc (t : ℕ) := row_cost (J.length-t) (J.row t) (T.leafCoords t)
    (lengths h t) (row_ok hj t).1
  have hp (t : ℕ) (_ : t ∈ Icc 1 J.length) : 0 ≤ f t := (hc t).1
  refine ⟨sum_nonneg hp, (sum_eq_zero_iff_of_nonneg hp).trans ?_⟩
  exact forall_congr' fun t => forall_congr' fun _ => (hc t).2

end HuffmanA1
open UnequalHuffman.NPC UnequalHuffman.NPC.IntervalData
theorem solution (J : IntervalData) (hJ : J.IsIntervalSystem)
    (_hsat : ∃ T : OTree, IsProfileTree J.counts T ∧ J.Respects T) :
    (∀ t, (J.gRow t).Pairwise (· ≥ ·)) ∧
    ∀ T : OTree, IsProfileTree J.counts T →
      J.Q T - J.Q0 = J.penalty T ∧
      J.Q0 ≤ J.Q T ∧
      (J.Q T = J.Q0 ↔ J.Respects T) ∧
      (J.Q T ≠ J.Q0 → J.Q0 + 1 ≤ J.Q T) := by
  refine ⟨HuffmanA1.ordered hJ, ?_⟩
  intro T hT
  have he := HuffmanA1.identity hT
  obtain ⟨hn,hz⟩ := HuffmanA1.exact_penalty hJ hT
  refine ⟨he,by omega,?_,by omega⟩
  rw [← hz, ← he, sub_eq_zero]

