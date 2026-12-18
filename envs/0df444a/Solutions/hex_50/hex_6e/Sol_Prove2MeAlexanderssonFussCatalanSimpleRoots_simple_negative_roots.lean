-- Prove2me | solution 1 for Prove2MeAlexanderssonFussCatalanSimpleRoots.simple_negative_roots
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:19:20.651046+00:00
-- url     : https://prove2.me/submissions/6f98a5b2-729f-424d-8962-435cc73de852

import Definitions.hex_5b.hex_eb.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/FussCounting.lean, lean/Conjectures/FussCycle.lean, lean/Conjectures/FussWords.lean, lean/Conjectures/FussBlocks.lean, lean/Conjectures/FussCatalan.lean, lean/Conjectures/FussSlot.lean, lean/Conjectures/FussFinal.lean, lean/Conjectures/FussRoots.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.FussCounting.lean

/-! Stars-and-bars counts needed for the north-run block enumeration. -/
namespace FussCounting
open scoped BigOperators

noncomputable def weakCompositions (i q : ℕ) := {f : Fin i → ℕ // ∑ x, f x = q}

noncomputable instance (i q : ℕ) : Fintype (weakCompositions i q) :=
  Fintype.ofEquiv (Sym (Fin i) q) (Sym.equivNatSumOfFintype (Fin i) q)

theorem weakCompositions_card (i q : ℕ) :
    Fintype.card (weakCompositions i q) = (i+q-1).choose q := by
  let e : Sym (Fin i) q ≃ weakCompositions i q := Sym.equivNatSumOfFintype (Fin i) q
  rw [← Fintype.card_congr e]
  simpa using (Sym.card_sym_eq_choose (α := Fin i) q)

noncomputable def positiveCompositions (i q : ℕ) :=
  {f : Fin i → ℕ // (∀ x, 0 < f x) ∧ ∑ x, f x = q+i}

noncomputable def positiveEquivWeak (i q : ℕ) : positiveCompositions i q ≃ weakCompositions i q where
  toFun f := ⟨fun x => f.val x - 1, by
    have hsum : ∑ x : Fin i, ((f.val x - 1) + 1) = q+i := by
      calc
        _ = ∑ x : Fin i, f.val x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Nat.sub_add_cancel (f.property.1 x)
        _ = q+i := f.property.2
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id] at hsum
    exact Nat.add_right_cancel hsum⟩
  invFun f := ⟨fun x => f.val x + 1, by
    constructor
    · intro x; exact Nat.zero_lt_succ _
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, f.property, Nat.cast_id]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact Nat.sub_add_cancel (f.property.1 x)
  right_inv f := by
    apply Subtype.ext
    funext x
    simp

noncomputable instance (i q : ℕ) : Fintype (positiveCompositions i q) :=
  Fintype.ofEquiv (weakCompositions i q) (positiveEquivWeak i q).symm

theorem positiveCompositions_card (i q : ℕ) :
    Fintype.card (positiveCompositions i q) = (i+q-1).choose q := by
  rw [Fintype.card_congr (positiveEquivWeak i q), weakCompositions_card]

/-- Choose the positive slots, then choose the slots with additional mass. -/
def blockShapes (L k i : ℕ) :=
  Σ A : {s : Finset (Fin L) // s.card = k}, {B : Finset A.val // B.card = i}

noncomputable instance (L k i : ℕ) : Fintype (blockShapes L k i) := by
  classical
  unfold blockShapes
  infer_instance

theorem blockShapes_card (L k i : ℕ) :
    Fintype.card (blockShapes L k i) = L.choose k * k.choose i := by
  classical
  unfold blockShapes
  rw [Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_coe]
  simp_rw [show ∀ x : {s : Finset (Fin L) // s.card = k}, x.val.card = k from fun x => x.property]
  simp

/-- Choice of slots and positive allocations of the excess. -/
def blockData (L k i q : ℕ) := blockShapes L k i × positiveCompositions i q

noncomputable instance (L k i q : ℕ) : Fintype (blockData L k i q) := by
  unfold blockData
  infer_instance

theorem blockData_card (L k i q : ℕ) :
    Fintype.card (blockData L k i q) = L.choose k * k.choose i * (i+q-1).choose q := by
  unfold blockData
  rw [Fintype.card_prod, blockShapes_card, positiveCompositions_card]

theorem blockData_card_for_excess (L k i n : ℕ) (hi : 0 < i) (hbound : i ≤ n-k) :
    Fintype.card (blockData L k i (n-k-i)) =
      L.choose k * k.choose i * (n-k-1).choose (i-1) := by
  rw [blockData_card]
  have htotal : i+(n-k-i)-1 = n-k-1 := by omega
  rw [htotal]
  have hsym : (n-k-1).choose (n-k-i) = (n-k-1).choose (i-1) := by
    rw [← Nat.choose_symm (by omega : n-k-i ≤ n-k-1)]
    congr 1
    omega
  rw [hsym]

end FussCounting
-- from Conjectures.FussCycle.lean

/-! The first-minimum form of the cycle lemma. -/
namespace FussCycle

def FirstMinimum (L q : ℕ) (f : ℕ → ℤ) : Prop :=
  q < L ∧ (∀ r < L, f q ≤ f r) ∧ (∀ r < q, f q < f r)

theorem existsUnique_firstMinimum (L : ℕ) (hL : 0 < L) (f : ℕ → ℤ) :
    ∃! q, FirstMinimum L q f := by
  classical
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.range L) f ⟨0, by simp [hL]⟩
  let s := (Finset.range L).filter (fun i => f i = f a)
  have hs : s.Nonempty := ⟨a, by simp [s, ha]⟩
  let q := s.min' hs
  have hq : q ∈ s := s.min'_mem hs
  have hqL : q < L := by simpa using (Finset.mem_filter.mp hq).1
  have hqf : f q = f a := (Finset.mem_filter.mp hq).2
  have hqmin : ∀ r < L, f q ≤ f r := by
    intro r hr
    rw [hqf]
    exact hmin r (by simpa using hr)
  have hqfirst : ∀ r < q, f q < f r := by
    intro r hr
    have hrL : r < L := lt_trans hr hqL
    have hle := hqmin r hrL
    have hne : f q ≠ f r := by
      intro heq
      have hrs : r ∈ s := by simp [s, hrL, ← hqf, ← heq]
      have := s.min'_le r hrs
      omega
    exact lt_of_le_of_ne hle hne
  refine ⟨q, ⟨hqL, hqmin, hqfirst⟩, ?_⟩
  intro r ⟨hrL, hrmin, hrfirst⟩
  rcases lt_trichotomy r q with hrq | rfl | hqr
  · exact False.elim ((not_lt_of_ge (hrmin q hqL)) (hqfirst r hrq))
  · rfl
  · exact False.elim ((not_lt_of_ge (hqmin r hrL)) (hrfirst q hqr))

def partialSum (xs : List ℤ) (q : ℕ) : ℤ := (xs.take q).sum

theorem rotated_prefix_no_wrap (xs : List ℤ) (q t : ℕ)
    (hq : q ≤ xs.length) (ht : t ≤ xs.length-q) :
    partialSum (xs.rotate q) t = partialSum xs (q+t) - partialSum xs q := by
  unfold partialSum
  rw [List.rotate_eq_drop_append_take hq, List.take_append, List.length_drop]
  have hsub : t - (xs.length-q) = 0 := by omega
  simp only [hsub, List.take_zero, List.append_nil, List.take_drop]
  have h := congrArg List.sum (List.take_append_drop q (xs.take (q+t)))
  simp only [List.take_take, Nat.min_eq_left (by omega : q ≤ q+t), List.sum_append] at h
  omega

theorem rotated_prefix_wrap (xs : List ℤ) (q t : ℕ)
    (hq : q ≤ xs.length) (ht : xs.length-q ≤ t) (htL : t ≤ xs.length) :
    partialSum (xs.rotate q) t = xs.sum - partialSum xs q +
      partialSum xs (t-(xs.length-q)) := by
  unfold partialSum
  rw [List.rotate_eq_drop_append_take hq, List.take_append, List.length_drop]
  have hdrop : (xs.drop q).take t = xs.drop q := by
    apply List.take_of_length_le
    simp only [List.length_drop]
    exact ht
  rw [hdrop, List.take_take, Nat.min_eq_left (by omega : t-(xs.length-q) ≤ q), List.sum_append]
  have h := congrArg List.sum (List.take_append_drop q xs)
  simp only [List.sum_append] at h
  omega

def GoodRotation (xs : List ℤ) (q : ℕ) : Prop :=
  q < xs.length ∧ ∀ t < xs.length, 0 ≤ partialSum (xs.rotate q) t

theorem firstMinimum_goodRotation (xs : List ℤ) (hs : xs.sum = -1)
    (q : ℕ) (hq : FirstMinimum xs.length q (partialSum xs)) : GoodRotation xs q := by
  obtain ⟨hqL, hmin, hfirst⟩ := hq
  refine ⟨hqL, ?_⟩
  intro t ht
  by_cases hnowrap : t ≤ xs.length-q
  · rw [rotated_prefix_no_wrap xs q t (by omega) hnowrap]
    by_cases hqplus : q+t < xs.length
    · have hm := hmin (q+t) hqplus
      omega
    · have hqpos : 0 < q := by omega
      have hf := hfirst 0 hqpos
      have hzero : partialSum xs 0 = 0 := by simp [partialSum]
      have hfull : partialSum xs (q+t) = -1 := by
        have heq : q+t = xs.length := by omega
        simp [partialSum, heq, hs]
      omega
  · have hwrap : xs.length-q ≤ t := by omega
    rw [rotated_prefix_wrap xs q t (by omega) hwrap (by omega), hs]
    have hr : t-(xs.length-q) < q := by omega
    have hf := hfirst (t-(xs.length-q)) hr
    omega

theorem goodRotation_firstMinimum (xs : List ℤ) (hs : xs.sum = -1)
    (q : ℕ) (hq : GoodRotation xs q) : FirstMinimum xs.length q (partialSum xs) := by
  obtain ⟨hqL, hgood⟩ := hq
  refine ⟨hqL, ?_, ?_⟩
  · intro r hr
    by_cases hqr : q ≤ r
    · have ht : r-q < xs.length := by omega
      have h := hgood (r-q) ht
      rw [rotated_prefix_no_wrap xs q (r-q) (by omega) (by omega)] at h
      have heq : q+(r-q) = r := by omega
      rw [heq] at h
      omega
    · have hrq : r < q := by omega
      have ht : xs.length-q+r < xs.length := by omega
      have h := hgood (xs.length-q+r) ht
      rw [rotated_prefix_wrap xs q (xs.length-q+r) (by omega) (by omega) (by omega), hs] at h
      have heq : xs.length-q+r-(xs.length-q) = r := by omega
      rw [heq] at h
      omega
  · intro r hrq
    have ht : xs.length-q+r < xs.length := by omega
    have h := hgood (xs.length-q+r) ht
    rw [rotated_prefix_wrap xs q (xs.length-q+r) (by omega) (by omega) (by omega), hs] at h
    have heq : xs.length-q+r-(xs.length-q) = r := by omega
    rw [heq] at h
    omega

theorem cycle_lemma (xs : List ℤ) (hne : xs ≠ []) (hs : xs.sum = -1) :
    ∃! q, GoodRotation xs q := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hne
  obtain ⟨q, hq, huniq⟩ := existsUnique_firstMinimum xs.length hL (partialSum xs)
  exact ⟨q, firstMinimum_goodRotation xs hs q hq,
    fun r hr => huniq r (goodRotation_firstMinimum xs hs r hr)⟩

theorem no_nontrivial_rotation (xs : List ℤ) (hs : xs.sum = -1)
    (q : ℕ) (hq0 : 0 < q) (hqL : q < xs.length) : xs.rotate q ≠ xs := by
  intro heq
  have hne : xs ≠ [] := by intro h; simp [h] at hqL
  obtain ⟨g, hg, huniq⟩ := cycle_lemma xs hne hs
  have hL : 0 < xs.length := by omega
  have hrot : xs.rotate ((q+g) % xs.length) = xs.rotate g := by
    rw [List.rotate_mod, ← List.rotate_rotate, heq]
  have hg' : GoodRotation xs ((q+g) % xs.length) := by
    refine ⟨Nat.mod_lt _ hL, ?_⟩
    rw [hrot]
    exact hg.2
  have he : (q+g) % xs.length = g := huniq _ hg'
  have hgL := hg.1
  by_cases hsmall : q+g < xs.length
  · rw [Nat.mod_eq_of_lt hsmall] at he
    omega
  · have hge : xs.length ≤ q+g := by omega
    have hrem : q+g-xs.length < xs.length := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hrem] at he
    omega

theorem rotations_injective (xs : List ℤ) (hs : xs.sum = -1) :
    Function.Injective (fun i : Fin xs.length => xs.rotate i.val) := by
  intro i j hij
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hrot : xs.rotate (j.val-i.val) = xs := by
      apply List.rotate_injective i.val
      change (xs.rotate (j.val-i.val)).rotate i.val = xs.rotate i.val
      rw [List.rotate_rotate, Nat.sub_add_cancel (le_of_lt hlt)]
      exact hij.symm
    exact False.elim (no_nontrivial_rotation xs hs (j.val-i.val) (by omega) (by omega) hrot)
  · exact heq
  · have hrot : xs.rotate (i.val-j.val) = xs := by
      apply List.rotate_injective j.val
      change (xs.rotate (i.val-j.val)).rotate j.val = xs.rotate j.val
      rw [List.rotate_rotate, Nat.sub_add_cancel (le_of_lt hgt)]
      exact hij
    exact False.elim (no_nontrivial_rotation xs hs (i.val-j.val) (by omega) (by omega) hrot)

noncomputable def goodIndex (xs : List ℤ) : ℕ :=
  if h : xs ≠ [] ∧ xs.sum = -1 then Classical.choose (cycle_lemma xs h.1 h.2) else 0

theorem goodIndex_good (xs : List ℤ) (hne : xs ≠ []) (hs : xs.sum = -1) :
    GoodRotation xs (goodIndex xs) := by
  rw [goodIndex, dite_eq_left ⟨hne, hs⟩]
  exact (Classical.choose_spec (cycle_lemma xs hne hs)).1

theorem goodIndex_unique (xs : List ℤ) (hne : xs ≠ []) (hs : xs.sum = -1)
    (q : ℕ) (hq : GoodRotation xs q) : goodIndex xs = q := by
  have hu := (Classical.choose_spec (cycle_lemma xs hne hs)).2
  rw [goodIndex, dite_eq_left ⟨hne, hs⟩]
  exact (hu q hq).symm

theorem canonical_good (xs : List ℤ) (hne : xs ≠ []) (hs : xs.sum = -1) :
    GoodRotation (xs.rotate (goodIndex xs)) 0 := by
  have hg := goodIndex_good xs hne hs
  refine ⟨?_, ?_⟩
  · simpa using (List.length_pos_iff.mpr hne)
  · simpa using hg.2

noncomputable def goodWords (S : Finset (List ℤ)) : Finset (List ℤ) := by
  classical
  exact S.filter fun xs => GoodRotation xs 0

theorem rotation_count (S : Finset (List ℤ)) (L : ℕ) (hL : 0 < L)
    (hlen : ∀ xs ∈ S, xs.length = L)
    (hsum : ∀ xs ∈ S, xs.sum = -1)
    (hclosed : ∀ xs ∈ S, ∀ q, xs.rotate q ∈ S) :
    S.card = (goodWords S).card * L := by
  classical
  let T := goodWords S
  have hc : S.card = (T ×ˢ Finset.range L).card := by
    apply Finset.card_bij (fun xs _ => (xs.rotate (goodIndex xs), goodIndex xs))
    · intro xs hxs
      have hn : xs ≠ [] := by
        intro h
        have hxlen := hlen xs hxs
        simp [h] at hxlen
        omega
      have hg := goodIndex_good xs hn (hsum xs hxs)
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, T, goodWords]
      exact ⟨⟨hclosed xs hxs _, canonical_good xs hn (hsum xs hxs)⟩, by simpa [hlen xs hxs] using hg.1⟩
    · intro a ha b hb he
      have hindex : goodIndex a = goodIndex b := congrArg Prod.snd he
      have hwords : a.rotate (goodIndex a) = b.rotate (goodIndex b) := congrArg Prod.fst he
      rw [hindex] at hwords
      exact List.rotate_injective _ hwords
    · rintro ⟨w,q⟩ hp
      obtain ⟨hw, hq⟩ := Finset.mem_product.mp hp
      obtain ⟨hwS, hwgood⟩ := Finset.mem_filter.mp (show w ∈ S.filter (fun xs => GoodRotation xs 0) from hw)
      have hqL : q < L := Finset.mem_range.mp hq
      let xs := w.rotate (L-q)
      have hxsS : xs ∈ S := hclosed w hwS _
      have hxslen : xs.length = L := hlen xs hxsS
      have hxssum : xs.sum = -1 := hsum xs hxsS
      have hxsne : xs ≠ [] := by intro he; simp [he] at hxslen; omega
      have hrot : xs.rotate q = w := by
        dsimp [xs]
        rw [List.rotate_rotate]
        have heq : L-q+q = w.length := by rw [hlen w hwS]; omega
        rw [heq, List.rotate_length]
      have hgood : GoodRotation xs q := by
        refine ⟨by omega, ?_⟩
        rw [hrot]
        intro t ht
        simpa using hwgood.2 t (by simpa [hxslen, hlen w hwS] using ht)
      have hidx := goodIndex_unique xs hxsne hxssum q hgood
      refine ⟨xs, hxsS, ?_⟩
      simp [hidx, hrot]
  simpa [T, Finset.card_product] using hc

end FussCycle
-- from Conjectures.FussWords.lean

/-! North-run blocks and their literal word statistics. -/
namespace FussWords

def encode : List ℕ → List Bool
  | [] => []
  | n :: ns => List.replicate n true ++ false :: encode ns

def decode : List Bool → List ℕ
  | [] => []
  | false :: xs => 0 :: decode xs
  | true :: xs => match decode xs with
    | [] => []
    | n :: ns => (n+1) :: ns

theorem decode_run (n : ℕ) (xs : List Bool) :
    decode (List.replicate n true ++ false :: xs) = n :: decode xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, decode, ih]

theorem decode_encode (ns : List ℕ) : decode (encode ns) = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [encode, decode_run, ih]

theorem encode_injective : Function.Injective encode := by
  intro x y h
  simpa [decode_encode] using congrArg decode h

def countNE : List Bool → ℕ
  | [] => 0
  | x :: xs => (if x = true ∧ xs.head? = some false then 1 else 0) + countNE xs

def countNNE : List Bool → ℕ
  | [] => 0
  | x :: xs => (if x = true ∧ xs.take 2 = [true, false] then 1 else 0) + countNNE xs

theorem countNE_run (n : ℕ) (xs : List Bool) :
    countNE (List.replicate n true ++ false :: xs) = (if 0 < n then 1 else 0) + countNE xs := by
  cases n with
  | zero => simp [countNE]
  | succ n =>
    induction n with
    | zero => simp [countNE]
    | succ n ih =>
      simpa [List.replicate_succ, countNE] using ih

theorem countNNE_run (n : ℕ) (xs : List Bool) :
    countNNE (List.replicate n true ++ false :: xs) = (if 1 < n then 1 else 0) + countNNE xs := by
  cases n with
  | zero => simp [countNNE]
  | succ n =>
    cases n with
    | zero => simp [countNNE]
    | succ n =>
      induction n with
      | zero => simp [countNNE]
      | succ n ih =>
        simpa [List.replicate_succ, countNNE] using ih

theorem countNE_encode (ns : List ℕ) : countNE (encode ns) = (ns.filter (fun n => 0 < n)).length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [encode, countNE_run, ih]
    by_cases hn : 0 < n <;> simp [hn, Nat.add_comm]

theorem countNNE_encode (ns : List ℕ) : countNNE (encode ns) = (ns.filter (fun n => 1 < n)).length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [encode, countNNE_run, ih]
    by_cases hn : 1 < n <;> simp [hn, Nat.add_comm]

theorem encode_decode_of_ends_east (xs : List Bool) (h : xs.getLast? = some false) :
    encode (decode xs) = xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> simp [decode, encode] at h ⊢
    | cons y ys =>
      have htail : (y :: ys).getLast? = some false := by simpa using h
      have ht := ih htail
      cases x with
      | false => simpa [decode, encode] using congrArg (List.cons false) ht
      | true =>
        cases hd : decode (y :: ys) with
        | nil => simp [hd, encode] at ht
        | cons n ns =>
          have he : encode (n :: ns) = y :: ys := by simpa [hd] using ht
          simpa [decode, hd, encode, List.replicate_succ] using congrArg (List.cons true) he

/-- Every proper prefix starts at nonnegative height. `true` is north. -/
def safeWord (m : ℕ) : ℤ → List Bool → Prop
  | _, [] => True
  | h, x :: xs => 0 ≤ h ∧ safeWord m (if x then h + m else h - 1) xs

def safeBlocks (m : ℕ) : ℤ → List ℕ → Prop
  | _, [] => True
  | h, n :: ns => 0 ≤ h ∧ safeBlocks m (h + (m : ℤ) * n - 1) ns

theorem safeWord_run (m n : ℕ) (h : ℤ) (xs : List Bool) :
    safeWord m h (List.replicate n true ++ false :: xs) ↔
      0 ≤ h ∧ safeWord m (h + (m : ℤ)*n - 1) xs := by
  induction n generalizing h with
  | zero => simp [safeWord]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, safeWord,
      ↓reduceIte, ih, Nat.cast_succ]
    have hm : (0 : ℤ) ≤ m := by exact_mod_cast (Nat.zero_le m)
    constructor
    · rintro ⟨hh, _, ht⟩
      refine ⟨hh, ?_⟩
      convert ht using 1; ring
    · rintro ⟨hh, ht⟩
      refine ⟨hh, by omega, ?_⟩
      convert ht using 1; ring

theorem safeWord_encode (m : ℕ) (h : ℤ) (ns : List ℕ) :
    safeWord m h (encode ns) ↔ safeBlocks m h ns := by
  induction ns generalizing h with
  | nil => simp [encode, safeWord, safeBlocks]
  | cons n ns ih => simp only [encode, safeWord_run, safeBlocks, ih]

def blockWeight (m n : ℕ) : ℤ := (m : ℤ)*n - 1

def safeWeights : ℤ → List ℤ → Prop
  | _, [] => True
  | h, x :: xs => 0 ≤ h ∧ safeWeights (h+x) xs

theorem safeBlocks_iff_safeWeights (m : ℕ) (h : ℤ) (ns : List ℕ) :
    safeBlocks m h ns ↔ safeWeights h (ns.map (blockWeight m)) := by
  induction ns generalizing h with
  | nil => simp [safeBlocks, safeWeights]
  | cons n ns ih =>
    simp only [safeBlocks, List.map_cons, safeWeights, ih, blockWeight]
    constructor <;> rintro ⟨hh, ht⟩ <;> refine ⟨hh, ?_⟩ <;> convert ht using 1 <;> ring

theorem safeWeights_iff_prefix (xs : List ℤ) (h : ℤ) :
    safeWeights h xs ↔ ∀ t < xs.length, 0 ≤ h + FussCycle.partialSum xs t := by
  induction xs generalizing h with
  | nil => simp [safeWeights]
  | cons x xs ih =>
    simp only [safeWeights, ih, List.length_cons]
    constructor
    · rintro ⟨hh, ht⟩ t hlen
      cases t with
      | zero => simpa [FussCycle.partialSum] using hh
      | succ t =>
        have ht' := ht t (by omega)
        simpa [FussCycle.partialSum, add_assoc] using ht'
    · intro hgood
      constructor
      · have ht := hgood 0 (by simp)
        simpa [FussCycle.partialSum] using ht
      · intro t ht
        have ht' := hgood (t+1) (by omega)
        simpa [FussCycle.partialSum, add_assoc] using ht'

theorem safeWord_encode_iff_good (m : ℕ) (ns : List ℕ) (hne : ns ≠ []) :
    safeWord m 0 (encode ns) ↔ FussCycle.GoodRotation (ns.map (blockWeight m)) 0 := by
  rw [safeWord_encode, safeBlocks_iff_safeWeights, safeWeights_iff_prefix]
  simp only [FussCycle.GoodRotation, List.length_map, List.rotate_zero, zero_add]
  have hlen : 0 < ns.length := List.length_pos_iff.mpr hne
  simp [hlen]

def endHeight (m : ℕ) : ℤ → List Bool → ℤ
  | h, [] => h
  | h, x :: xs => endHeight m (if x then h+m else h-1) xs

theorem safeWord_append (m : ℕ) (h : ℤ) (xs ys : List Bool) :
    safeWord m h (xs ++ ys) ↔ safeWord m h xs ∧ safeWord m (endHeight m h xs) ys := by
  induction xs generalizing h with
  | nil => simp [safeWord, endHeight]
  | cons x xs ih => simp only [List.cons_append, safeWord, endHeight, ih, and_assoc]

theorem safeWord_append_east (m : ℕ) (h : ℤ) (xs : List Bool) :
    safeWord m h (xs ++ [false]) ↔ safeWord m h xs ∧ 0 ≤ endHeight m h xs := by
  rw [safeWord_append]
  simp [safeWord]

theorem endHeight_counts (m : ℕ) (h : ℤ) (xs : List Bool) :
    endHeight m h xs = h + (m : ℤ) * (xs.count true : ℤ) - (xs.count false : ℤ) := by
  induction xs generalizing h with
  | nil => simp [endHeight]
  | cons x xs ih => cases x <;> simp [endHeight, ih] <;> ring

theorem encode_count_north (ns : List ℕ) : (encode ns).count true = ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [encode, ih]

theorem encode_count_east (ns : List ℕ) : (encode ns).count false = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [encode, ih, List.count_replicate]

theorem endHeight_encode (m : ℕ) (h : ℤ) (ns : List ℕ) :
    endHeight m h (encode ns) = h + (m : ℤ)*(ns.sum : ℤ) - ns.length := by
  rw [endHeight_counts, encode_count_north, encode_count_east]

theorem encode_append (as bs : List ℕ) : encode (as ++ bs) = encode as ++ encode bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [encode, ih, List.append_assoc]

theorem weight_sum (m : ℕ) (ns : List ℕ) :
    (ns.map (blockWeight m)).sum = (m : ℤ) * (ns.sum : ℤ) - ns.length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons, blockWeight, List.length_cons, Nat.cast_add,
      Nat.cast_succ, ih]
    ring

theorem good_blocks_end_zero (m : ℕ) (hm : 0 < m) (ns : List ℕ) (hne : ns ≠ [])
    (hsum : (ns.map (blockWeight m)).sum = -1)
    (hgood : FussCycle.GoodRotation (ns.map (blockWeight m)) 0) : ns.getLast hne = 0 := by
  let a := ns.getLast hne
  let front := ns.dropLast
  have hsplit : front ++ [a] = ns := List.dropLast_append_getLast hne
  have hgood' := hgood.2 front.length (by rw [← hsplit]; simp)
  have hprefix : FussCycle.partialSum ((front ++ [a]).map (blockWeight m)) front.length =
      (front.map (blockWeight m)).sum := by
    simp [FussCycle.partialSum]
  rw [← hsplit] at hsum hgood'
  simp only [List.rotate_zero] at hgood'
  rw [hprefix] at hgood'
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, blockWeight] at hsum
  have hp : (0 : ℤ) < m := by exact_mod_cast hm
  have ha : (0 : ℤ) ≤ a := by exact_mod_cast Nat.zero_le a
  have hprod : (m : ℤ) * a = 0 := by nlinarith
  have haz : (a : ℤ) = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hp)
  exact_mod_cast haz

/-- Removing the compulsory final east step gives a literal Fuss--Dyck word. -/
theorem good_blocks_give_path (m n : ℕ) (hm : 0 < m) (ns : List ℕ)
    (hsum : ns.sum = n) (hlen : ns.length = m*n+1)
    (hgood : FussCycle.GoodRotation (ns.map (blockWeight m)) 0) :
    ∃ w : List Bool, encode ns = w ++ [false] ∧
      w.count true = n ∧ w.count false = m*n ∧ safeWord m 0 w ∧ endHeight m 0 w = 0 ∧
      countNE w = (ns.filter (fun a => 0 < a)).length ∧
      countNNE w = (ns.filter (fun a => 1 < a)).length := by
  have hne : ns ≠ [] := by intro he; simp [he] at hlen
  have hw : (ns.map (blockWeight m)).sum = -1 := by
    rw [weight_sum, hsum, hlen]
    push_cast
    ring
  have hz := good_blocks_end_zero m hm ns hne hw hgood
  let front := ns.dropLast
  have hsplit : front ++ [0] = ns := by
    simpa [hz, front] using (List.dropLast_append_getLast hne)
  have hfrontsum : front.sum = n := by simpa [← hsplit] using hsum
  have hfrontlen : front.length = m*n := by
    rw [← hsplit] at hlen
    simp at hlen
    omega
  refine ⟨encode front, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hsplit, encode_append]
    rfl
  · simpa [encode_count_north] using hfrontsum
  · simpa [encode_count_east] using hfrontlen
  · have hs := (safeWord_encode_iff_good m ns hne).mpr hgood
    rw [← hsplit, encode_append] at hs
    exact (safeWord_append_east m 0 (encode front)).mp hs |>.1
  · rw [endHeight_encode, hfrontsum, hfrontlen]
    push_cast
    ring
  · rw [countNE_encode, ← hsplit]
    simp
  · rw [countNNE_encode, ← hsplit]
    simp

theorem endHeight_append (m : ℕ) (h : ℤ) (xs ys : List Bool) :
    endHeight m h (xs ++ ys) = endHeight m (endHeight m h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, endHeight, ih]

theorem positive_path_ends_east (m : ℕ) (hm : 0 < m) (w : List Bool) (hne : w ≠ [])
    (hsafe : safeWord m 0 w) (hend : endHeight m 0 w = 0) : w.getLast? = some false := by
  let last := w.getLast hne
  let front := w.dropLast
  have hsplit : front ++ [last] = w := List.dropLast_append_getLast hne
  cases hl : last with
  | false => rw [← hsplit, hl]; simp
  | true =>
    rw [← hsplit, safeWord_append] at hsafe
    rw [← hsplit, endHeight_append, hl] at hend
    have hstart : 0 ≤ endHeight m 0 front := by simpa [safeWord, hl] using hsafe.2
    simp only [endHeight, ↓reduceIte] at hend
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    omega

theorem countNE_append_east (w : List Bool) (h : w.getLast? = some false) :
    countNE (w ++ [false]) = countNE w := by
  have he := encode_decode_of_ends_east w h
  have henc : encode (decode w ++ [0]) = w ++ [false] := by rw [encode_append, he]; rfl
  rw [← henc, countNE_encode, ← he, countNE_encode]
  simp [decode_encode]

theorem countNNE_append_east (w : List Bool) (h : w.getLast? = some false) :
    countNNE (w ++ [false]) = countNNE w := by
  have he := encode_decode_of_ends_east w h
  have henc : encode (decode w ++ [0]) = w ++ [false] := by rw [encode_append, he]; rfl
  rw [← henc, countNNE_encode, ← he, countNNE_encode]
  simp [decode_encode]

/-- Appending east and decoding recovers the unique good block sequence. -/
theorem path_gives_good_blocks (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (w : List Bool)
    (hN : w.count true = n) (hE : w.count false = m*n)
    (hsafe : safeWord m 0 w) (hend : endHeight m 0 w = 0) :
    ∃ ns : List ℕ, encode ns = w ++ [false] ∧ ns.sum = n ∧ ns.length = m*n+1 ∧
      FussCycle.GoodRotation (ns.map (blockWeight m)) 0 ∧
      (ns.filter (fun a => 0 < a)).length = countNE w ∧
      (ns.filter (fun a => 1 < a)).length = countNNE w := by
  have hne : w ≠ [] := by intro he; simp [he] at hN; omega
  have hlast := positive_path_ends_east m hm w hne hsafe hend
  let ns := decode (w ++ [false])
  have hencode : encode ns = w ++ [false] := by
    apply encode_decode_of_ends_east
    simp
  have hnsne : ns ≠ [] := by intro he; simp [he, encode] at hencode
  refine ⟨ns, hencode, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← encode_count_north, hencode]
    simpa using hN
  · rw [← encode_count_east, hencode]
    simp [hE]
  · apply (safeWord_encode_iff_good m ns hnsne).mp
    rw [hencode, safeWord_append_east, hend]
    exact ⟨hsafe, by simp⟩
  · rw [← countNE_encode, hencode, countNE_append_east w hlast]
  · rw [← countNNE_encode, hencode, countNNE_append_east w hlast]

/-- Actual words and good block sequences with the two pattern statistics fixed. -/
def DyckPaths (m n k i : ℕ) :=
  {w : List Bool // w.count true = n ∧ w.count false = m*n ∧ safeWord m 0 w ∧
    endHeight m 0 w = 0 ∧ countNE w = k ∧ countNNE w = i}

def GoodBlocks (m n k i : ℕ) :=
  {ns : List ℕ // ns.sum = n ∧ ns.length = m*n+1 ∧
    FussCycle.GoodRotation (ns.map (blockWeight m)) 0 ∧
    (ns.filter (fun a => 0 < a)).length = k ∧
    (ns.filter (fun a => 1 < a)).length = i}

noncomputable def blocksToWord (m n k i : ℕ) (hm : 0 < m) (b : GoodBlocks m n k i) : DyckPaths m n k i :=
  ⟨Classical.choose (good_blocks_give_path m n hm b.val b.property.1
    b.property.2.1 b.property.2.2.1), by
    obtain ⟨hs, hl, hg, hk, hi⟩ := b.property
    obtain ⟨he, hN, hE, hsafe, hend, hNE, hNNE⟩ := Classical.choose_spec (good_blocks_give_path m n hm b.val b.property.1
      b.property.2.1 b.property.2.2.1)
    exact ⟨hN, hE, hsafe, hend, hNE.trans hk, hNNE.trans hi⟩⟩

theorem blocksToWord_encode (m n k i : ℕ) (hm : 0 < m) (b : GoodBlocks m n k i) :
    encode b.val = (blocksToWord m n k i hm b).val ++ [false] := by
  exact (Classical.choose_spec (good_blocks_give_path m n hm b.val b.property.1
    b.property.2.1 b.property.2.2.1)).1

noncomputable def wordToBlocks (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) (w : DyckPaths m n k i) : GoodBlocks m n k i :=
  ⟨Classical.choose (path_gives_good_blocks m n hm hn w.val w.property.1
    w.property.2.1 w.property.2.2.1 w.property.2.2.2.1), by
    obtain ⟨hN, hE, hsafe, hend, hNE, hNNE⟩ := w.property
    obtain ⟨he, hs, hl, hg, hk, hi⟩ := Classical.choose_spec (path_gives_good_blocks m n hm hn w.val w.property.1
      w.property.2.1 w.property.2.2.1 w.property.2.2.2.1)
    exact ⟨hs, hl, hg, hk.trans hNE, hi.trans hNNE⟩⟩

theorem wordToBlocks_encode (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) (w : DyckPaths m n k i) :
    encode (wordToBlocks m n k i hm hn w).val = w.val ++ [false] := by
  exact (Classical.choose_spec (path_gives_good_blocks m n hm hn w.val w.property.1
    w.property.2.1 w.property.2.2.1 w.property.2.2.2.1)).1

noncomputable def goodBlocksEquivPaths (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) :
    GoodBlocks m n k i ≃ DyckPaths m n k i where
  toFun := blocksToWord m n k i hm
  invFun := wordToBlocks m n k i hm hn
  left_inv b := by
    apply Subtype.ext
    apply encode_injective
    rw [wordToBlocks_encode, ← blocksToWord_encode]
  right_inv w := by
    apply Subtype.ext
    apply List.append_cancel_right (bs := [false])
    rw [← blocksToWord_encode, wordToBlocks_encode]

theorem countNE_le_north (w : List Bool) : countNE w ≤ w.count true := by
  induction w with
  | nil => simp [countNE]
  | cons x xs ih =>
    cases x <;> simp [countNE] <;> (try split_ifs) <;> omega

theorem countNNE_le_north (w : List Bool) : countNNE w ≤ w.count true := by
  induction w with
  | nil => simp [countNNE]
  | cons x xs ih =>
    cases x <;> simp [countNNE] <;> (try split_ifs) <;> omega

def PathsByNE (m n k : ℕ) :=
  {w : List Bool // w.count true = n ∧ w.count false = m*n ∧ safeWord m 0 w ∧
    endHeight m 0 w = 0 ∧ countNE w = k}

def pathsByCountEquiv (m n k : ℕ) :
    PathsByNE m n k ≃ Σ i : Fin (n+1), DyckPaths m n k i.val where
  toFun w := ⟨⟨countNNE w.val, by have h := countNNE_le_north w.val; rw [w.property.1] at h; omega⟩,
    ⟨w.val, w.property.1, w.property.2.1, w.property.2.2.1, w.property.2.2.2.1,
      w.property.2.2.2.2, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.1, p.2.property.2.1, p.2.property.2.2.1,
    p.2.property.2.2.2.1, p.2.property.2.2.2.2.1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i,hi⟩,w⟩
    have he : countNNE w.val = i := w.property.2.2.2.2.2
    cases w with
    | mk w hw =>
      dsimp only at he
      cases he
      rfl

end FussWords
-- from Conjectures.FussBlocks.lean

/-! Finite lists of north-run block lengths. -/
namespace FussBlocks
open scoped BigOperators

def BlockLists (L n : ℕ) := {xs : List ℕ // xs.length = L ∧ xs.sum = n}

noncomputable def weakEquivLists (L n : ℕ) : FussCounting.weakCompositions L n ≃ BlockLists L n where
  toFun f := ⟨List.ofFn f.val, by simp [List.sum_ofFn, f.property]⟩
  invFun xs := ⟨fun i => xs.val[i.val]'(by have := i.isLt; have hl := xs.property.1; omega), by
    have h := List.sum_ofFn (f := fun i : Fin L => xs.val[i.val]'(by have := i.isLt; have hl := xs.property.1; omega))
    have hof : List.ofFn (fun i : Fin L => xs.val[i.val]'(by have := i.isLt; have hl := xs.property.1; omega)) = xs.val := by
      cases xs with
      | mk xs hx =>
        obtain ⟨hl, hs⟩ := hx
        subst L
        exact List.ofFn_getElem
    rw [hof] at h
    exact h.symm.trans xs.property.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp
  right_inv xs := by
    apply Subtype.ext
    cases xs with
    | mk xs hx =>
      obtain ⟨hl, hs⟩ := hx
      subst L
      exact List.ofFn_getElem

noncomputable instance (L n : ℕ) : Fintype (BlockLists L n) :=
  Fintype.ofEquiv (FussCounting.weakCompositions L n) (weakEquivLists L n)

theorem blockLists_card (L n : ℕ) : Fintype.card (BlockLists L n) = (L+n-1).choose n := by
  rw [← Fintype.card_congr (weakEquivLists L n), FussCounting.weakCompositions_card]

noncomputable def RawBlocks (L n k i : ℕ) :=
  {xs : BlockLists L n // (xs.val.filter (fun a => 0 < a)).length = k ∧
    (xs.val.filter (fun a => 1 < a)).length = i}

noncomputable instance (L n k i : ℕ) : Fintype (RawBlocks L n k i) := by
  classical
  unfold RawBlocks
  infer_instance

theorem blockWeight_injective (m : ℕ) (hm : 0 < m) : Function.Injective (FussWords.blockWeight m) := by
  intro a b h
  simp only [FussWords.blockWeight] at h
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hcast : (a : ℤ) = b := mul_left_cancel₀ hmz (by omega : (m : ℤ)*a = m*b)
  exact_mod_cast hcast

noncomputable def weights (m L n k i : ℕ) (xs : RawBlocks L n k i) : List ℤ :=
  xs.val.val.map (FussWords.blockWeight m)

theorem weights_injective (m L n k i : ℕ) (hm : 0 < m) :
    Function.Injective (weights m L n k i) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  exact (blockWeight_injective m hm).list_map he

noncomputable def rotatedRaw (L n k i : ℕ) (xs : RawBlocks L n k i) (q : ℕ) : RawBlocks L n k i := by
  refine ⟨⟨xs.val.val.rotate q, ?_⟩, ?_⟩
  · exact ⟨by simpa using xs.val.property.1, by simpa using (List.rotate_perm xs.val.val q).sum_eq.trans xs.val.property.2⟩
  · constructor
    · exact ((List.rotate_perm xs.val.val q).filter (fun a => decide (0 < a))).length_eq.trans xs.property.1
    · exact ((List.rotate_perm xs.val.val q).filter (fun a => decide (1 < a))).length_eq.trans xs.property.2

theorem weights_rotated (m L n k i : ℕ) (xs : RawBlocks L n k i) (q : ℕ) :
    weights m L n k i (rotatedRaw L n k i xs q) = (weights m L n k i xs).rotate q := by
  simp [weights, rotatedRaw, List.map_rotate]

noncomputable def GoodRaw (m L n k i : ℕ) :=
  {xs : RawBlocks L n k i // FussCycle.GoodRotation (weights m L n k i xs) 0}

noncomputable instance (m L n k i : ℕ) : Fintype (GoodRaw m L n k i) := by
  classical
  unfold GoodRaw
  infer_instance

theorem raw_good_rotation_count (m n k i : ℕ) (hm : 0 < m) :
    Fintype.card (RawBlocks (m*n+1) n k i) =
      Fintype.card (GoodRaw m (m*n+1) n k i) * (m*n+1) := by
  classical
  let L := m*n+1
  let wt := weights m L n k i
  let S : Finset (List ℤ) := Finset.univ.image wt
  have hwi : Function.Injective wt := weights_injective m L n k i hm
  have hscard : S.card = Fintype.card (RawBlocks L n k i) := by
    simp [S, Finset.card_image_of_injective _ hwi]
  have hgoodset : FussCycle.goodWords S = Finset.univ.image (fun x : GoodRaw m L n k i => wt x.val) := by
    ext v
    simp only [FussCycle.goodWords, Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hg⟩
      exact ⟨⟨x,hg⟩, rfl⟩
    · rintro ⟨⟨x,hg⟩, rfl⟩
      exact ⟨⟨x,rfl⟩, hg⟩
  have hgi : Function.Injective (fun x : GoodRaw m L n k i => wt x.val) := by
    intro x y h
    exact Subtype.ext (hwi h)
  have hgcard : (FussCycle.goodWords S).card = Fintype.card (GoodRaw m L n k i) := by
    rw [hgoodset]
    simp [Finset.card_image_of_injective _ hgi]
  have hlen : ∀ xs ∈ S, xs.length = L := by
    intro xs hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    simp [wt, weights, b.val.property.1]
  have hsum : ∀ xs ∈ S, xs.sum = -1 := by
    intro xs hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [wt, weights, FussWords.weight_sum, b.val.property.1, b.val.property.2, L]
    push_cast
    ring
  have hclosed : ∀ xs ∈ S, ∀ q, xs.rotate q ∈ S := by
    intro xs hx q
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨rotatedRaw L n k i b q, Finset.mem_univ _, ?_⟩
    exact weights_rotated m L n k i b q
  have hc := FussCycle.rotation_count S L (by dsimp [L]; omega) hlen hsum hclosed
  rw [hscard, hgcard] at hc
  exact hc

noncomputable def goodRawEquivGoodBlocks (m n k i : ℕ) :
    GoodRaw m (m*n+1) n k i ≃ FussWords.GoodBlocks m n k i where
  toFun b := ⟨b.val.val.val, b.val.val.property.2, b.val.val.property.1,
    b.property, b.val.property.1, b.val.property.2⟩
  invFun b := ⟨⟨⟨b.val, b.property.2.1, b.property.1⟩,
    b.property.2.2.2.1, b.property.2.2.2.2⟩, b.property.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (m n k i : ℕ) : Fintype (FussWords.GoodBlocks m n k i) :=
  Fintype.ofEquiv (GoodRaw m (m*n+1) n k i) (goodRawEquivGoodBlocks m n k i)

noncomputable instance (m n k i : ℕ) [hm : Fact (0 < m)] [hn : Fact (0 < n)] :
    Fintype (FussWords.DyckPaths m n k i) :=
  Fintype.ofEquiv (FussWords.GoodBlocks m n k i)
    (FussWords.goodBlocksEquivPaths m n k i hm.out hn.out)

theorem raw_path_rotation_count (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Fintype.card (RawBlocks (m*n+1) n k i) =
      @Fintype.card (FussWords.DyckPaths m n k i)
        (Fintype.ofEquiv (FussWords.GoodBlocks m n k i)
          (FussWords.goodBlocksEquivPaths m n k i hm hn)) * (m*n+1) := by
  let : Fact (0 < m) := ⟨hm⟩
  let : Fact (0 < n) := ⟨hn⟩
  have h1 := Fintype.card_congr (goodRawEquivGoodBlocks m n k i)
  have h2 := Fintype.card_congr (FussWords.goodBlocksEquivPaths m n k i hm hn)
  rw [← h2, ← h1]
  exact raw_good_rotation_count m n k i hm

theorem length_filter_eq_sum (p : ℕ → Bool) (xs : List ℕ) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih, Nat.add_comm]

theorem length_filter_ofFn (L : ℕ) (f : Fin L → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter (fun x => p (f x))).card := by
  rw [length_filter_eq_sum]
  rw [List.map_ofFn, List.sum_ofFn, Finset.card_filter]
  rfl

def RawVectors (L n k i : ℕ) :=
  {f : FussCounting.weakCompositions L n //
    (Finset.univ.filter (fun x => 0 < f.val x)).card = k ∧
    (Finset.univ.filter (fun x => 1 < f.val x)).card = i}

noncomputable def rawVectorsEquiv (L n k i : ℕ) : RawVectors L n k i ≃ RawBlocks L n k i := by
  apply Equiv.subtypeEquiv (weakEquivLists L n)
  intro f
  change ((Finset.univ.filter (fun x => 0 < f.val x)).card = k ∧
    (Finset.univ.filter (fun x => 1 < f.val x)).card = i) ↔
    (((List.ofFn f.val).filter (fun a => 0 < a)).length = k ∧
     ((List.ofFn f.val).filter (fun a => 1 < a)).length = i)
  rw [length_filter_ofFn, length_filter_ofFn]
  simp

noncomputable instance (L n k i : ℕ) : Fintype (RawVectors L n k i) :=
  Fintype.ofEquiv (RawBlocks L n k i) (rawVectorsEquiv L n k i).symm

end FussBlocks
-- from Conjectures.FussCatalan.lean

/-! Real-rooted polynomials remain real-rooted under differentiation. -/

namespace FussCatalan
open Polynomial

theorem splits_derivative (p : ℝ[X]) (hp : p.Splits) : p.derivative.Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := p.card_roots_le_derivative
  have h2 := p.derivative.card_roots'
  rw [natDegree_derivative] at h2 ⊢
  omega

theorem splits_iterate_derivative (p : ℝ[X]) (hp : p.Splits) (n : ℕ) :
    (derivative^[n] p).Splits := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative _ ih

/-- Reversing coefficients preserves real-rootedness. -/
theorem splits_reverse (p : ℝ[X]) (hp : p.Splits) : p.reverse.Splits := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with hp | hp
    · obtain ⟨a, rfl⟩ := hp
      simp
    · obtain ⟨a, rfl⟩ := hp
      apply Splits.of_natDegree_le_one
      exact (reverse_natDegree_le _).trans (by simp)
  | one =>
    have he : reverse (1 : ℝ[X]) = 1 := by simpa only [map_one] using (reverse_C (1 : ℝ))
    rw [he]
    exact Splits.one
  | mul a b ha hb iha ihb =>
    rw [reverse_mul_of_domain]
    exact iha.mul ihb

/-- A coefficient reversal and translation implement a fractional-linear root transform. -/
noncomputable def rootTransform (p : ℝ[X]) : ℝ[X] := (p.reverse.comp (X+1)).reverse

theorem rootTransform_splits (p : ℝ[X]) (hp : p.Splits) : (rootTransform p).Splits := by
  apply splits_reverse
  apply Splits.comp_X_add_C
  exact splits_reverse p hp

/-- The derivatives used in the Rolle proof have only real roots. -/
theorem base_iterated_derivative_splits (d e : ℕ) :
    (derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e)).Splits := by
  apply splits_iterate_derivative
  apply Splits.mul (Splits.X_pow _)
  apply Splits.pow _ e
  have h : (1-X : ℝ[X]) = -(X + C (-1)) := by simp; ring
  rw [h]
  exact (Splits.X_add_C (-1)).neg

/-- The fractional-linear transform of the derivative in the proof is real-rooted. -/
theorem transformed_base_splits (d e : ℕ) :
    (rootTransform (derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e))).Splits :=
  rootTransform_splits _ (base_iterated_derivative_splits d e)

/-- The binomial polynomial appearing after removing the zero at the origin. -/
noncomputable def binomialPolynomial (d e : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1), C (((d.choose j : ℝ) * (e.choose j : ℝ)) / (j+1)) * X^j

theorem binomialPolynomial_pos (d e : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (binomialPolynomial d e).eval x := by
  have hs : 1 ≤ (binomialPolynomial d e).eval x := by
    simp only [binomialPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    calc
      (1 : ℝ) = ((d.choose 0 : ℝ) * (e.choose 0 : ℝ)) / (0+1) * x^0 := by simp
      _ ≤ ∑ j ∈ Finset.range (d+1), ((d.choose j : ℝ) * (e.choose j : ℝ)) / (j+1) * x^j := by
        have hh := Finset.single_le_sum (s := Finset.range (d+1))
          (f := fun j : ℕ => ((d.choose j : ℝ) * (e.choose j : ℝ)) / (j+1) * x^j)
          (a := 0) (by intro j hj; positivity) (by simp)
        simpa using hh
  linarith

theorem binomialPolynomial_zero (e : ℕ) : binomialPolynomial 0 e = 1 := by
  simp [binomialPolynomial]

theorem binomialPolynomial_coeff (d e j : ℕ) :
    (binomialPolynomial d e).coeff j =
      if j ≤ d then ((d.choose j : ℝ) * (e.choose j : ℝ)) / (j+1) else 0 := by
  classical
  simp [binomialPolynomial]

theorem binomialPolynomial_natDegree (d e : ℕ) (hde : d ≤ e) :
    (binomialPolynomial d e).natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [binomialPolynomial_coeff, Nat.not_le_of_gt hj]
  · rw [binomialPolynomial_coeff]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul]
    have hpos : 0 < e.choose d := Nat.choose_pos hde
    positivity

/-- Coefficients of the iterated derivative reduce to the binomial factor. -/
theorem base_derivative_coeff (d e j : ℕ) :
    (derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e)).coeff (j+1) =
      ((j+1+d).descFactorial d : ℕ) • ((1-X : ℝ[X])^e).coeff j := by
  rw [coeff_iterate_derivative]
  have heq : j+1+d = j+(d+1) := by omega
  rw [heq, coeff_X_pow_mul]

theorem coeff_one_sub_X_pow (e j : ℕ) (hj : j ≤ e) :
    ((1-X : ℝ[X])^e).coeff j = (-1 : ℝ)^j * (e.choose j : ℝ) := by
  have heq : (1-X : ℝ[X]) = -(X + C (-1)) := by simp; ring
  rw [heq, neg_pow]
  have hc : (-1 : ℝ[X])^e = C ((-1 : ℝ)^e) := by simp
  rw [hc, coeff_C_mul, coeff_X_add_C_pow]
  have hparity : (-1 : ℝ)^e * (-1)^(e-j) = (-1)^j := by
    rw [← pow_add]
    have hn : e + (e-j) = j + 2*(e-j) := by omega
    rw [hn, pow_add, pow_mul]
    norm_num
  rw [← mul_assoc, hparity]

theorem binomialPolynomial_real_root_negative (d e : ℕ) (x : ℝ)
    (hx : (binomialPolynomial d e).IsRoot x) : x < 0 := by
  by_contra h
  have hpos := binomialPolynomial_pos d e (le_of_not_gt h)
  exact (ne_of_gt hpos) hx

theorem base_derivative_coeff_explicit (d e j : ℕ) (hj : j ≤ e) :
    (derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e)).coeff (j+1) =
      ((j+1+d).descFactorial d : ℝ) * (-1)^j * (e.choose j : ℝ) := by
  rw [base_derivative_coeff, coeff_one_sub_X_pow e j hj]
  simp only [nsmul_eq_mul]
  ring

theorem iterate_derivative_one_sub_X_pow (e k : ℕ) (hk : k ≤ e) :
    derivative^[k] ((1-X : ℝ[X])^e) =
      C ((-1 : ℝ)^k * e.descFactorial k) * (1-X)^(e-k) := by
  have heq : (1-X : ℝ[X]) = -(X - C 1) := by simp
  rw [heq, neg_pow]
  have hc : (-1 : ℝ[X])^e = C ((-1 : ℝ)^e) := by simp
  rw [hc, iterate_derivative_C_mul, iterate_derivative_X_sub_pow]
  simp only [nsmul_eq_mul]
  rw [neg_pow (X - C 1 : ℝ[X]) (e-k)]
  have hc2 : (-1 : ℝ[X])^(e-k) = C ((-1 : ℝ)^(e-k)) := by simp
  rw [hc2]
  have hparity : (-1 : ℝ)^k * (-1)^(e-k) = (-1)^e := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hparity]
  simp only [map_mul, map_natCast]
  ring

/-- Leibniz expansion of the derivative used in the real-root argument. -/
theorem base_derivative_expansion (d e : ℕ) (hde : d ≤ e) :
    derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e) =
      ∑ j ∈ Finset.range (d+1),
        C ((d.choose j : ℝ) * ((d+1).descFactorial (d-j) : ℝ) *
          (-1)^j * (e.descFactorial j : ℝ)) * X^(j+1) * (1-X)^(e-j) := by
  rw [iterate_derivative_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  have hje : j ≤ e := hjd.trans hde
  rw [iterate_derivative_X_pow_eq_natCast_mul, iterate_derivative_one_sub_X_pow e j hje]
  have hexp : d+1-(d-j) = j+1 := by omega
  rw [hexp]
  simp only [nsmul_eq_mul, map_mul, map_natCast]
  ring

theorem derivative_scalar_identity (d e j : ℕ) (hj : j ≤ d) :
    ((d+1).descFactorial (d-j) : ℝ) * (e.descFactorial j : ℝ) =
      ((d+1).factorial : ℝ) * (e.choose j : ℝ) / (j+1) := by
  have hn : (j+1).factorial * (d+1).descFactorial (d-j) = (d+1).factorial := by
    have h := Nat.factorial_mul_descFactorial (n := d+1) (k := d-j) (by omega)
    have heq : d+1-(d-j) = j+1 := by omega
    simpa only [heq] using h
  have hr : ((j+1 : ℕ) : ℝ) * (j.factorial : ℝ) *
      ((d+1).descFactorial (d-j) : ℝ) = ((d+1).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_succ] using hn)
  push_cast at hr
  rw [Nat.descFactorial_eq_factorial_mul_choose e j]
  push_cast
  have hj0 : (j : ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination (e.choose j : ℝ) * hr

noncomputable def derivativeCore (d e : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1),
    C (((d.choose j : ℝ) * (e.choose j : ℝ)) / (j+1)) * (-X)^j * (1-X)^(d-j)

theorem base_derivative_factorization (d e : ℕ) (hde : d ≤ e) :
    derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e) =
      C ((d+1).factorial : ℝ) * X * (1-X)^(e-d) * derivativeCore d e := by
  rw [base_derivative_expansion d e hde]
  unfold derivativeCore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  have hp : e-j = (e-d)+(d-j) := by omega
  rw [hp, pow_add (1-X : ℝ[X]) (e-d) (d-j), pow_succ (X : ℝ[X]) j, neg_pow (X : ℝ[X]) j]
  have hc : ((d.choose j : ℝ) * ((d+1).descFactorial (d-j) : ℝ) *
      (-1)^j * (e.descFactorial j : ℝ)) =
      ((d+1).factorial : ℝ) * (((d.choose j : ℝ)*(e.choose j : ℝ))/(j+1)) * (-1)^j := by
    calc
      _ = (d.choose j : ℝ) * (((d+1).descFactorial (d-j) : ℝ) *
          (e.descFactorial j : ℝ)) * (-1)^j := by ring
      _ = _ := by rw [derivative_scalar_identity d e j hjd]; ring
  rw [hc]
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
  ring

theorem derivativeCore_splits (d e : ℕ) (hde : d ≤ e) : (derivativeCore d e).Splits := by
  have hs := base_iterated_derivative_splits d e
  rw [base_derivative_factorization d e hde] at hs
  have hone : (1-X : ℝ[X]) ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp at hh
  have hpre : C ((d+1).factorial : ℝ) * X * (1-X)^(e-d) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero ?_ X_ne_zero) (pow_ne_zero _ hone)
    exact C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero (d+1))
  exact ((splits_mul'.mp hs).2).resolve_right hpre

theorem natDegree_iterate_derivative_exact (p : ℝ[X]) (k : ℕ) :
    (derivative^[k] p).natDegree = p.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

theorem one_sub_X_ne_zero : (1-X : ℝ[X]) ≠ 0 := by
  intro h
  have hh := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp at hh

theorem one_sub_X_natDegree : (1-X : ℝ[X]).natDegree = 1 := by
  have heq : (1-X : ℝ[X]) = -(X - C 1) := by simp
  rw [heq, natDegree_neg, natDegree_X_sub_C]

theorem base_derivative_natDegree (d e : ℕ) :
    (derivative^[d] ((X : ℝ[X])^(d+1) * (1-X)^e)).natDegree = e+1 := by
  rw [natDegree_iterate_derivative_exact]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ one_sub_X_ne_zero),
    natDegree_pow, natDegree_pow, natDegree_X, one_sub_X_natDegree]
  simp
  omega

theorem derivativeCore_natDegree (d e : ℕ) (hde : d ≤ e) :
    (derivativeCore d e).natDegree = d := by
  have hbase := base_derivative_natDegree d e
  have hcore : derivativeCore d e ≠ 0 := by
    intro hc
    have hf := base_derivative_factorization d e hde
    rw [hc, mul_zero] at hf
    rw [hf, natDegree_zero] at hbase
    omega
  have hc : C ((d+1).factorial : ℝ) ≠ 0 :=
    C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero (d+1))
  have hp : C ((d+1).factorial : ℝ) * X * (1-X)^(e-d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc X_ne_zero) (pow_ne_zero _ one_sub_X_ne_zero)
  rw [base_derivative_factorization d e hde, natDegree_mul hp hcore,
    natDegree_mul (mul_ne_zero hc X_ne_zero) (pow_ne_zero _ one_sub_X_ne_zero),
    natDegree_mul hc X_ne_zero, natDegree_C, natDegree_X, natDegree_pow,
    one_sub_X_natDegree] at hbase
  simp only [zero_add] at hbase
  omega

theorem derivativeCore_eval_zero (d e : ℕ) : (derivativeCore d e).eval 0 = 1 := by
  simp only [derivativeCore, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg,
    eval_X, eval_sub, eval_one, sub_zero, one_pow, mul_one, neg_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hne
    simp [zero_pow hne]
  · simp

theorem derivativeCore_reverse_natDegree (d e : ℕ) (hde : d ≤ e) :
    (derivativeCore d e).reverse.natDegree = d := by
  rw [reverse_natDegree, derivativeCore_natDegree d e hde]
  have htr : (derivativeCore d e).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_zero_eq_eval_zero, derivativeCore_eval_zero]
    norm_num
  rw [htr, Nat.sub_zero]

theorem derivativeCore_eval_one (d e : ℕ) :
    (derivativeCore d e).eval 1 = ((e.choose d : ℝ) / (d+1)) * (-1)^d := by
  simp only [derivativeCore, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg,
    eval_X, eval_sub, eval_one, sub_self]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j hj hjne
    have hjd : j ≤ d := by simpa using hj
    have hdj : d-j ≠ 0 := by omega
    simp [zero_pow hdj]
  · simp

theorem fractional_power_identity (y : ℂ) (hy : y ≠ 1) (d j : ℕ) (hj : j ≤ d) :
    (-y)^j * (1-y)^(d-j) = (1-y)^d * (y/(y-1))^j := by
  have heq : (1-y) * (y/(y-1)) = -y := by
    field_simp
    ring
  calc
    _ = ((1-y) * (y/(y-1)))^j * (1-y)^(d-j) := by rw [heq]
    _ = (1-y)^(j+(d-j)) * (y/(y-1))^j := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [Nat.add_sub_of_le hj]

theorem core_eval_substitution (d e : ℕ) (y : ℂ) (hy : y ≠ 1) :
    ((derivativeCore d e).map (algebraMap ℝ ℂ)).eval y =
      (1-y)^d * ((binomialPolynomial d e).map (algebraMap ℝ ℂ)).eval (y/(y-1)) := by
  simp only [derivativeCore, binomialPolynomial, Polynomial.map_sum, eval_finsetSum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, eval_C, eval_mul, eval_pow, eval_neg, eval_sub, eval_one, eval_X]
  rw [mul_assoc, fractional_power_identity y hy d j hjd]
  ring

/-- Every zero of the binomial factor is real. -/
theorem binomialPolynomial_splits (d e : ℕ) (hde : d ≤ e) :
    (binomialPolynomial d e).Splits := by
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ
  apply Splits.of_splits_map ι (IsAlgClosed.splits _)
  intro z hz
  have hzroot : ((binomialPolynomial d e).map ι).IsRoot z := (mem_roots'.mp hz).2
  have hzero : ((binomialPolynomial d e).map ι).eval z = 0 := hzroot
  have hz1 : z ≠ 1 := by
    intro hz1
    subst z
    have hp := binomialPolynomial_pos d e (x := 1) (by norm_num)
    have heval : ((binomialPolynomial d e).map ι).eval 1 = ι ((binomialPolynomial d e).eval 1) := by
      simp
    rw [heval] at hzero
    apply (ne_of_gt hp)
    apply ι.injective
    simpa using hzero
  let y : ℂ := z/(z-1)
  have hy1 : y ≠ 1 := by
    dsimp [y]
    intro heq
    have : z = z-1 := (div_eq_one_iff_eq (sub_ne_zero.mpr hz1)).mp heq
    have hbad : (1 : ℂ) = 0 := by linear_combination this
    exact one_ne_zero hbad
  have hyz : y/(y-1) = z := by
    dsimp [y]
    field_simp
    ring
  have hyroot : ((derivativeCore d e).map ι).eval y = 0 := by
    rw [core_eval_substitution d e y hy1, hyz, hzero, mul_zero]
  have hq : derivativeCore d e ≠ 0 := by
    intro h
    have hqzero := derivativeCore_eval_zero d e
    simp [h] at hqzero
  have hymem : y ∈ ((derivativeCore d e).map ι).roots :=
    (mem_roots (map_ne_zero hq)).mpr hyroot
  rw [(derivativeCore_splits d e hde).roots_map ι, Multiset.mem_map] at hymem
  obtain ⟨r, hr, hry⟩ := hymem
  have hr1 : r ≠ 1 := by
    intro hr1
    subst r
    apply hy1
    simpa using hry.symm
  refine ⟨r/(r-1), ?_⟩
  simp [map_div₀, map_sub, map_one, hry, hyz]

/-- The binomial sum from the stated coefficient formula, indexed from zero. -/
noncomputable def enumeratorFactor (a b : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (min a b + 1),
    C (((a+1).choose (j+1) : ℝ) * (b.choose j : ℝ)) * X^(j+1)

theorem choose_coefficient_identity (a b j : ℕ) :
    ((a+1).choose (j+1) : ℝ) * (b.choose j : ℝ) =
      ((a+1 : ℕ) : ℝ) * (((a.choose j : ℝ) * (b.choose j : ℝ)) / (j+1)) := by
  have hh : ((a+1 : ℕ) : ℝ) * (a.choose j : ℝ) =
      ((a+1).choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a j
  push_cast at hh ⊢
  have hj : (j : ℝ)+1 ≠ 0 := by positivity
  field_simp
  linear_combination -(b.choose j : ℝ) * hh

theorem enumeratorFactor_identity (a b : ℕ) :
    enumeratorFactor a b = C ((a+1 : ℕ) : ℝ) * X * binomialPolynomial (min a b) (max a b) := by
  unfold enumeratorFactor binomialPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [choose_coefficient_identity]
  have hchoose : (min a b).choose j * (max a b).choose j = a.choose j * b.choose j := by
    rcases le_total a b with hab | hba
    · simp [min_eq_left hab, max_eq_right hab]
    · simp [min_eq_right hba, max_eq_left hba, mul_comm]
  have hchoose' : ((min a b).choose j : ℝ) * ((max a b).choose j : ℝ) =
      (a.choose j : ℝ) * (b.choose j : ℝ) := by exact_mod_cast hchoose
  rw [hchoose', map_mul, pow_succ]
  ring

theorem enumeratorFactor_splits (a b : ℕ) : (enumeratorFactor a b).Splits := by
  rw [enumeratorFactor_identity]
  exact (Splits.C _ |>.mul Splits.X).mul (binomialPolynomial_splits _ _ (min_le_max))

/-- The closed-form Fuss--Catalan polynomial, before its path enumeration is established. -/
noncomputable def closedForm (m n k : ℕ) : ℝ[X] :=
  if n = k then C (((m*n+1).choose n : ℝ) / (m*n+1))
  else C (((m*n+1).choose k : ℝ) / (m*n+1)) * enumeratorFactor (k-1) (n-k-1)

theorem closedForm_splits (m n k : ℕ) : (closedForm m n k).Splits := by
  unfold closedForm
  split
  · exact Splits.C _
  · exact (Splits.C _).mul (enumeratorFactor_splits _ _)

end FussCatalan
-- from Conjectures.FussSlot.lean

/-! Construct block lengths from occupied slots and positive excess allocations. -/
namespace FussSlot
open scoped BigOperators
open Polynomial

noncomputable def extraEquiv (L k i : ℕ) (s : FussCounting.blockShapes L k i) :
    s.2.val ≃ Fin i :=
  Fintype.equivFinOfCardEq (by simpa using s.2.property)

noncomputable def slotValue (L k i q : ℕ) (d : FussCounting.blockData L k i q)
    (x : Fin L) : ℕ :=
  if hx : x ∈ d.1.1.val then
    if hb : (⟨x,hx⟩ : d.1.1.val) ∈ d.1.2.val then
      1 + d.2.val (extraEquiv L k i d.1 ⟨⟨x,hx⟩,hb⟩)
    else 1
  else 0

theorem slotValue_pos (L k i q : ℕ) (d : FussCounting.blockData L k i q) (x : Fin L) :
    0 < slotValue L k i q d x ↔ x ∈ d.1.1.val := by
  classical
  by_cases hx : x ∈ d.1.1.val
  · simp only [slotValue, hx, dite_true, iff_true]
    split <;> omega
  · simp [slotValue, hx]

theorem slotValue_extra (L k i q : ℕ) (d : FussCounting.blockData L k i q)
    (x : d.1.1.val) :
    1 < slotValue L k i q d x.val ↔ x ∈ d.1.2.val := by
  classical
  by_cases hb : x ∈ d.1.2.val
  · have hp := d.2.property.1 (extraEquiv L k i d.1 ⟨x,hb⟩)
    simpa [slotValue, x.property, hb] using hp
  · simp [slotValue, x.property, hb]

theorem slotValue_pos_card (L k i q : ℕ) (d : FussCounting.blockData L k i q) :
    (Finset.univ.filter (fun x => 0 < slotValue L k i q d x)).card = k := by
  classical
  have heq : Finset.univ.filter (fun x => 0 < slotValue L k i q d x) = d.1.1.val := by
    ext x
    simp [slotValue_pos]
  rw [heq, d.1.1.property]

theorem slotValue_extra_card (L k i q : ℕ) (d : FussCounting.blockData L k i q) :
    (Finset.univ.filter (fun x => 1 < slotValue L k i q d x)).card = i := by
  classical
  have heq : Finset.univ.filter (fun x => 1 < slotValue L k i q d x) =
      d.1.2.val.image (fun x => x.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have hx : x ∈ d.1.1.val := (slotValue_pos L k i q d x).mp (by omega)
      refine ⟨⟨x,hx⟩, ?_, rfl⟩
      exact (slotValue_extra L k i q d ⟨x,hx⟩).mp h
    · rintro ⟨y,hy,rfl⟩
      exact (slotValue_extra L k i q d y).mpr hy
  rw [heq, Finset.card_image_of_injective _ Subtype.val_injective, d.1.2.property]

theorem slotValue_excess_sum (L k i q : ℕ) (d : FussCounting.blockData L k i q) :
    (∑ x ∈ Finset.univ.filter (fun x => 1 < slotValue L k i q d x),
      (slotValue L k i q d x - 1)) = q+i := by
  classical
  have hbij : (∑ y : d.1.2.val, d.2.val (extraEquiv L k i d.1 y)) =
      ∑ x ∈ Finset.univ.filter (fun x => 1 < slotValue L k i q d x),
        (slotValue L k i q d x - 1) := by
    apply Finset.sum_bij (fun y _ => y.val.val)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (slotValue_extra L k i q d y.val).mpr y.property
    · intro y hy z hz he
      apply Subtype.ext
      apply Subtype.ext
      exact he
    · intro x hx
      have hgt := (Finset.mem_filter.mp hx).2
      have ha : x ∈ d.1.1.val := (slotValue_pos L k i q d x).mp (by omega)
      have hb := (slotValue_extra L k i q d ⟨x,ha⟩).mp hgt
      exact ⟨⟨⟨x,ha⟩,hb⟩, Finset.mem_univ _, rfl⟩
    · intro y hy
      simp [slotValue, y.val.property, y.property]
  rw [← hbij, (extraEquiv L k i d.1).sum_comp]
  exact d.2.property.2

theorem slotValue_sum (L k i q : ℕ) (d : FussCounting.blockData L k i q) :
    (∑ x, slotValue L k i q d x) = k + (q+i) := by
  classical
  calc
    _ = ∑ x : Fin L, ((if 0 < slotValue L k i q d x then 1 else 0) +
          (if 1 < slotValue L k i q d x then slotValue L k i q d x - 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> omega
    _ = (∑ x : Fin L, if 0 < slotValue L k i q d x then 1 else 0) +
        (∑ x : Fin L, if 1 < slotValue L k i q d x then slotValue L k i q d x - 1 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = k + (q+i) := by
      rw [← Finset.card_filter, slotValue_pos_card, ← Finset.sum_filter, slotValue_excess_sum]

noncomputable def slotToRaw (L n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n-k)
    (d : FussCounting.blockData L k i (n-k-i)) : FussBlocks.RawVectors L n k i := by
  let f := slotValue L k i (n-k-i) d
  have hf : ∑ x, f x = n := by
    have hs := slotValue_sum L k i (n-k-i) d
    dsimp [f]
    omega
  exact ⟨⟨f,hf⟩, slotValue_pos_card _ _ _ _ d, slotValue_extra_card _ _ _ _ d⟩

noncomputable def positiveSlots (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun x => 0 < b.val.val x)

noncomputable def excessSlots (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    Finset (positiveSlots L n k i b) := by
  classical
  exact Finset.univ.filter (fun x => 1 < b.val.val x.val)

theorem positiveSlots_mem (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) (x : Fin L) :
    x ∈ positiveSlots L n k i b ↔ 0 < b.val.val x := by
  simp [positiveSlots]

theorem excessSlots_mem (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i)
    (x : positiveSlots L n k i b) :
    x ∈ excessSlots L n k i b ↔ 1 < b.val.val x.val := by
  simp [excessSlots]

theorem excessSlots_card (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    (excessSlots L n k i b).card = i := by
  classical
  have heq : (excessSlots L n k i b).image Subtype.val =
      Finset.univ.filter (fun x => 1 < b.val.val x) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (excessSlots_mem L n k i b y).mp hy
    · intro hx
      have hpos : x ∈ positiveSlots L n k i b := (positiveSlots_mem L n k i b x).mpr (by omega)
      exact ⟨⟨x,hpos⟩, (excessSlots_mem L n k i b ⟨x,hpos⟩).mpr hx, rfl⟩
  have hc := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ Subtype.val_injective, b.property.2] at hc
  exact hc

noncomputable def rawShape (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    FussCounting.blockShapes L k i :=
  ⟨⟨positiveSlots L n k i b, b.property.1⟩, ⟨excessSlots L n k i b, excessSlots_card L n k i b⟩⟩

theorem raw_excess_sum (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    (∑ x ∈ Finset.univ.filter (fun x => 1 < b.val.val x), (b.val.val x - 1)) = n-k := by
  classical
  have hs : n = k + ∑ x ∈ Finset.univ.filter (fun x => 1 < b.val.val x), (b.val.val x - 1) := by
    calc
      n = ∑ x, b.val.val x := b.val.property.symm
      _ = ∑ x : Fin L, ((if 0 < b.val.val x then 1 else 0) +
            (if 1 < b.val.val x then b.val.val x - 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro x hx
        split_ifs <;> omega
      _ = (∑ x : Fin L, if 0 < b.val.val x then 1 else 0) +
          (∑ x : Fin L, if 1 < b.val.val x then b.val.val x - 1 else 0) := by
        rw [Finset.sum_add_distrib]
      _ = k + ∑ x ∈ Finset.univ.filter (fun x => 1 < b.val.val x), (b.val.val x - 1) := by
        rw [← Finset.card_filter, b.property.1, ← Finset.sum_filter]
  omega

theorem raw_allocation_sum (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    (∑ x : (rawShape L n k i b).2.val, (b.val.val x.val.val - 1)) = n-k := by
  classical
  rw [← raw_excess_sum L n k i b]
  apply Finset.sum_bij (fun y _ => y.val.val)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (excessSlots_mem L n k i b y.val).mp y.property
  · intro y hy z hz he
    apply Subtype.ext
    apply Subtype.ext
    exact he
  · intro x hx
    have hgt := (Finset.mem_filter.mp hx).2
    have ha : x ∈ positiveSlots L n k i b := (positiveSlots_mem L n k i b x).mpr (by omega)
    have hb := (excessSlots_mem L n k i b ⟨x,ha⟩).mpr hgt
    exact ⟨⟨⟨x,ha⟩,hb⟩, Finset.mem_univ _, rfl⟩
  · intro y hy
    rfl

noncomputable def rawAllocation (L n k i : ℕ) (hi : i ≤ n-k)
    (b : FussBlocks.RawVectors L n k i) : FussCounting.positiveCompositions i (n-k-i) := by
  let e := extraEquiv L k i (rawShape L n k i b)
  refine ⟨fun j => b.val.val (e.symm j).val.val - 1, ?_⟩
  constructor
  · intro j
    have hj := (e.symm j).property
    have hgt := (excessSlots_mem L n k i b (e.symm j).val).mp hj
    change 0 < b.val.val (e.symm j).val.val - 1
    omega
  · have hs := (e.symm.sum_comp (fun x => b.val.val x.val.val - 1)).trans (raw_allocation_sum L n k i b)
    have heq : n-k = (n-k-i)+i := by omega
    exact hs.trans heq

noncomputable def rawToSlot (L n k i : ℕ) (hi : i ≤ n-k)
    (b : FussBlocks.RawVectors L n k i) : FussCounting.blockData L k i (n-k-i) :=
  ⟨rawShape L n k i b, rawAllocation L n k i hi b⟩

set_option backward.isDefEq.respectTransparency false in
theorem rawToSlot_value (L n k i : ℕ) (hi : i ≤ n-k)
    (b : FussBlocks.RawVectors L n k i) (x : Fin L) :
    slotValue L k i (n-k-i) (rawToSlot L n k i hi b) x = b.val.val x := by
  classical
  by_cases hx : 0 < b.val.val x
  · have hpos : x ∈ positiveSlots L n k i b := (positiveSlots_mem L n k i b x).mpr hx
    by_cases he : 1 < b.val.val x
    · have hex : (⟨x,hpos⟩ : positiveSlots L n k i b) ∈ excessSlots L n k i b :=
        (excessSlots_mem L n k i b ⟨x,hpos⟩).mpr he
      unfold slotValue
      dsimp only [rawToSlot, rawShape]
      rw [dite_eq_left hpos, dite_eq_left hex]
      dsimp only [rawAllocation]
      change 1 + (b.val.val (((extraEquiv L k i (rawShape L n k i b)).symm
        ((extraEquiv L k i (rawShape L n k i b)) ⟨⟨x,hpos⟩,hex⟩)).val.val) - 1) = b.val.val x
      rw [Equiv.symm_apply_apply]
      change 1 + (b.val.val x - 1) = b.val.val x
      omega
    · have hex : (⟨x,hpos⟩ : positiveSlots L n k i b) ∉ excessSlots L n k i b := by
        simpa [excessSlots_mem] using he
      unfold slotValue
      dsimp only [rawToSlot, rawShape]
      rw [dite_eq_left hpos, dite_eq_right hex]
      omega
  · have hnot : x ∉ positiveSlots L n k i b := by simpa [positiveSlots_mem] using hx
    unfold slotValue
    dsimp only [rawToSlot, rawShape]
    rw [dite_eq_right hnot]
    omega

theorem slotToRaw_rawToSlot (L n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n-k)
    (b : FussBlocks.RawVectors L n k i) : slotToRaw L n k i hk hi (rawToSlot L n k i hi b) = b := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact rawToSlot_value L n k i hi b x

set_option backward.isDefEq.respectTransparency false in
theorem slotValue_shape_injective (L k i q : ℕ) (d e : FussCounting.blockData L k i q)
    (hf : slotValue L k i q d = slotValue L k i q e) : d.1 = e.1 := by
  rcases d with ⟨⟨A,B⟩,u⟩
  rcases e with ⟨⟨A',B'⟩,u'⟩
  have hA : A = A' := by
    apply Subtype.ext
    ext x
    rw [← slotValue_pos L k i q ⟨⟨A,B⟩,u⟩ x, ← slotValue_pos L k i q ⟨⟨A',B'⟩,u'⟩ x, hf]
  subst A'
  have hB : B = B' := by
    apply Subtype.ext
    ext x
    rw [← slotValue_extra L k i q ⟨⟨A,B⟩,u⟩ x, ← slotValue_extra L k i q ⟨⟨A,B'⟩,u'⟩ x, hf]
  subst B'
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem slotValue_injective (L k i q : ℕ) : Function.Injective (slotValue L k i q) := by
  intro d e hf
  have hs := slotValue_shape_injective L k i q d e hf
  rcases d with ⟨shape,u⟩
  rcases e with ⟨shape',v⟩
  simp only at hs
  subst shape'
  have huv : u = v := by
    apply Subtype.ext
    funext j
    let x := (extraEquiv L k i shape).symm j
    have hv := congrFun hf x.val.val
    simp only [slotValue, x.val.property, dite_true, x.property] at hv
    have he : extraEquiv L k i shape x = j := (extraEquiv L k i shape).apply_symm_apply j
    change 1 + u.val (extraEquiv L k i shape x) = 1 + v.val (extraEquiv L k i shape x) at hv
    rw [he] at hv
    omega
  subst v
  rfl

theorem slotToRaw_injective (L n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n-k) :
    Function.Injective (slotToRaw L n k i hk hi) := by
  intro d e he
  apply slotValue_injective L k i (n-k-i)
  exact congrArg (fun b : FussBlocks.RawVectors L n k i => b.val.val) he

noncomputable def slotDataEquivRaw (L n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n-k) :
    FussCounting.blockData L k i (n-k-i) ≃ FussBlocks.RawVectors L n k i :=
  Equiv.ofBijective (slotToRaw L n k i hk hi)
    ⟨slotToRaw_injective L n k i hk hi,
      fun b => ⟨rawToSlot L n k i hi b, slotToRaw_rawToSlot L n k i hk hi b⟩⟩

theorem rawBlocks_card (L n k i : ℕ) (hk : k ≤ n) (hi0 : 0 < i) (hi : i ≤ n-k) :
    Fintype.card (FussBlocks.RawBlocks L n k i) =
      L.choose k * k.choose i * (n-k-1).choose (i-1) := by
  rw [← Fintype.card_congr (FussBlocks.rawVectorsEquiv L n k i),
    ← Fintype.card_congr (slotDataEquivRaw L n k i hk hi),
    FussCounting.blockData_card_for_excess L k i n hi0 hi]

theorem rawBounds (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i) :
    k ≤ n ∧ i ≤ k ∧ i ≤ n-k := by
  classical
  have hkn : k ≤ n := by
    calc
      k = (Finset.univ.filter (fun x => 0 < b.val.val x)).card := b.property.1.symm
      _ = ∑ x ∈ Finset.univ.filter (fun x => 0 < b.val.val x), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => 0 < b.val.val x), b.val.val x := by
        apply Finset.sum_le_sum
        intro x hx
        have hp := (Finset.mem_filter.mp hx).2
        omega
      _ ≤ ∑ x : Fin L, b.val.val x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro x hx hnot; omega
      _ = n := b.val.property
  have hik : i ≤ k := by
    calc
      i = (Finset.univ.filter (fun x => 1 < b.val.val x)).card := b.property.2.symm
      _ ≤ (Finset.univ.filter (fun x => 0 < b.val.val x)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        omega
      _ = k := b.property.1
  have hin : i ≤ n-k := by
    calc
      i = (Finset.univ.filter (fun x => 1 < b.val.val x)).card := b.property.2.symm
      _ = ∑ x ∈ Finset.univ.filter (fun x => 1 < b.val.val x), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => 1 < b.val.val x), (b.val.val x-1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hp := (Finset.mem_filter.mp hx).2
        omega
      _ = n-k := raw_excess_sum L n k i b
  exact ⟨hkn, hik, hin⟩

theorem raw_positive_excess (L n k i : ℕ) (b : FussBlocks.RawVectors L n k i)
    (hnk : k < n) : 0 < i := by
  classical
  by_contra h
  have hi : i = 0 := by omega
  have hcard : (Finset.univ.filter (fun x => 1 < b.val.val x)).card = 0 := by rw [b.property.2, hi]
  have hempty := Finset.card_eq_zero.mp hcard
  have hs := raw_excess_sum L n k i b
  rw [hempty, Finset.sum_empty] at hs
  omega

noncomputable def pathCount (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) : ℕ :=
  @Fintype.card (FussWords.DyckPaths m n k i)
    (Fintype.ofEquiv (FussWords.GoodBlocks m n k i)
      (FussWords.goodBlocksEquivPaths m n k i hm hn))

theorem pathCount_mul_length (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : k ≤ n) (hi0 : 0 < i) (hi : i ≤ n-k) :
    pathCount m n k i hm hn * (m*n+1) =
      (m*n+1).choose k * k.choose i * (n-k-1).choose (i-1) := by
  have h := FussBlocks.raw_path_rotation_count m n k i hm hn
  rw [rawBlocks_card (m*n+1) n k i hk hi0 hi] at h
  exact h.symm

theorem pathCount_formula (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : k ≤ n) (hi0 : 0 < i) (hi : i ≤ n-k) :
    (pathCount m n k i hm hn : ℝ) =
      ((m*n+1).choose k : ℝ) / (m*n+1) *
        ((k.choose i : ℝ) * ((n-k-1).choose (i-1) : ℝ)) := by
  have h := pathCount_mul_length m n k i hm hn hk hi0 hi
  have hr : (pathCount m n k i hm hn : ℝ) * (m*n+1) =
      ((m*n+1).choose k : ℝ) * (k.choose i : ℝ) * ((n-k-1).choose (i-1) : ℝ) := by
    exact_mod_cast h
  have hpos : (m*n+1 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination hr

theorem pathCount_zero_of_noRaw (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hno : IsEmpty (FussBlocks.RawVectors (m*n+1) n k i)) : pathCount m n k i hm hn = 0 := by
  let : IsEmpty (FussBlocks.RawVectors (m*n+1) n k i) := hno
  have hv : Fintype.card (FussBlocks.RawVectors (m*n+1) n k i) = 0 := Fintype.card_of_isEmpty
  have hc := Fintype.card_congr (FussBlocks.rawVectorsEquiv (m*n+1) n k i)
  have hr := FussBlocks.raw_path_rotation_count m n k i hm hn
  change _ = pathCount m n k i hm hn * (m*n+1) at hr
  have hz : pathCount m n k i hm hn * (m*n+1) = 0 := by omega
  exact (mul_eq_zero.mp hz).resolve_right (by omega)

theorem pathCount_zero_of_outside (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hout : k > n ∨ i > k ∨ i > n-k ∨ (k < n ∧ i = 0)) :
    pathCount m n k i hm hn = 0 := by
  apply pathCount_zero_of_noRaw m n k i hm hn
  constructor
  intro b
  have hb := rawBounds (m*n+1) n k i b
  rcases hout with h | h | h | ⟨h,hi⟩
  · omega
  · omega
  · omega
  · have hp := raw_positive_excess (m*n+1) n k i b h
    omega

theorem pathCount_boundary (m n i : ℕ) (hm : 0 < m) (hn : 0 < n) :
    pathCount m n n i hm hn = if i = 0 then (m*n+1).choose n / (m*n+1) else 0 := by
  by_cases hi : i = 0
  · subst i
    have hc := Fintype.card_congr (FussBlocks.rawVectorsEquiv (m*n+1) n n 0)
    have hd := Fintype.card_congr (slotDataEquivRaw (m*n+1) n n 0 (by omega) (by omega))
    have hb := FussCounting.blockData_card (m*n+1) n 0 0
    have hr := FussBlocks.raw_path_rotation_count m n n 0 hm hn
    change _ = pathCount m n n 0 hm hn * (m*n+1) at hr
    have heq : pathCount m n n 0 hm hn * (m*n+1) = (m*n+1).choose n := by
      simp at hb
      simp only [Nat.sub_self] at hd
      omega
    simp only [ite_true]
    exact Nat.eq_div_of_mul_eq_right (by omega) (by simpa [Nat.mul_comm] using heq)
  · have hz := pathCount_zero_of_outside m n n i hm hn (Or.inr (Or.inr (Or.inl (by omega))))
    simp [hi, hz]

theorem pathCount_boundary_real (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (pathCount m n n 0 hm hn : ℝ) = ((m*n+1).choose n : ℝ) / (m*n+1) := by
  have hc := Fintype.card_congr (FussBlocks.rawVectorsEquiv (m*n+1) n n 0)
  have hd := Fintype.card_congr (slotDataEquivRaw (m*n+1) n n 0 (by omega) (by omega))
  have hb := FussCounting.blockData_card (m*n+1) n 0 0
  have hr := FussBlocks.raw_path_rotation_count m n n 0 hm hn
  change _ = pathCount m n n 0 hm hn * (m*n+1) at hr
  simp at hb
  simp only [Nat.sub_self] at hd
  have heq : pathCount m n n 0 hm hn * (m*n+1) = (m*n+1).choose n := by omega
  have heqR : (pathCount m n n 0 hm hn : ℝ) * (m*n+1) = ((m*n+1).choose n : ℝ) := by exact_mod_cast heq
  have hpos : (m*n+1 : ℝ) ≠ 0 := by positivity
  field_simp
  exact heqR

theorem enumeratorFactor_coeff (a b i : ℕ) :
    (FussCatalan.enumeratorFactor a b).coeff i =
      if 0 < i ∧ i ≤ min a b+1 then
        ((a+1).choose i : ℝ) * (b.choose (i-1) : ℝ) else 0 := by
  classical
  unfold FussCatalan.enumeratorFactor
  cases i with
  | zero => simp
  | succ j =>
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j ≤ min a b
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro x hx hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (by simpa using hj))
    · have hzero : ∀ x ∈ Finset.range (min a b+1), j+1 ≠ x+1 := by
        intro x hx
        have hx' : x ≤ min a b := by simpa using hx
        omega
      rw [Finset.sum_eq_zero (by
        intro x hx
        have hne := hzero x hx
        have hne' : j ≠ x := by omega
        simp [hne'])]
      simp [hj]

noncomputable def pathPolynomial (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) : ℝ[X] :=
  ∑ i ∈ Finset.range (n+1), Polynomial.C (pathCount m n k i hm hn : ℝ) * Polynomial.X^i

theorem pathPolynomial_coeff (m n k i : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (pathPolynomial m n k hm hn).coeff i =
      if i ≤ n then (pathCount m n k i hm hn : ℝ) else 0 := by
  classical
  simp [pathPolynomial]

theorem pathPolynomial_eq_closedForm (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) :
    pathPolynomial m n k hm hn = FussCatalan.closedForm m n k := by
  classical
  ext i
  rw [pathPolynomial_coeff]
  by_cases hkn' : n = k
  · subst k
    simp only [FussCatalan.closedForm, ↓reduceIte, coeff_C]
    by_cases hi : i = 0
    · subst i
      simp [pathCount_boundary_real]
    · have hz := pathCount_zero_of_outside m n n i hm hn (Or.inr (Or.inr (Or.inl (by omega))))
      simp [hi, hz]
  · have hlt : k < n := by omega
    simp only [FussCatalan.closedForm, hkn', ↓reduceIte, coeff_C_mul, enumeratorFactor_coeff]
    have hcond : (0 < i ∧ i ≤ min (k-1) (n-k-1)+1) ↔ (0 < i ∧ i ≤ k ∧ i ≤ n-k) := by omega
    simp only [hcond]
    by_cases hi : 0 < i ∧ i ≤ k ∧ i ≤ n-k
    · have hin : i ≤ n := by omega
      simp only [hi, hin, ↓reduceIte]
      have hf := pathCount_formula m n k i hm hn hkn hi.1 hi.2.2
      have hsub : k-1+1 = k := by omega
      simp only [hsub]
      exact hf
    · have hz : pathCount m n k i hm hn = 0 := by
        apply pathCount_zero_of_outside m n k i hm hn
        omega
      simp [hi, hz]

/-- Alexandersson's Fuss--Catalan real-rootedness conjecture for literal path words. -/
theorem fuss_catalan_real_rooted (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) : (pathPolynomial m n k hm hn).Splits := by
  rw [pathPolynomial_eq_closedForm m n k hm hn hk hkn]
  exact FussCatalan.closedForm_splits m n k

end FussSlot
-- from Conjectures.FussFinal.lean

namespace FussFinal
open Polynomial
open scoped BigOperators

noncomputable instance (m n k : ℕ) [Fact (0 < m)] [Fact (0 < n)] :
    Fintype (FussWords.PathsByNE m n k) :=
  Fintype.ofEquiv (Σ i : Fin (n+1), FussWords.DyckPaths m n k i.val)
    (FussWords.pathsByCountEquiv m n k).symm

/-- The literal sum over every Fuss--Dyck word with exactly k occurrences of NE. -/
noncomputable def actualEnumerator (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) : ℝ[X] := by
  let : Fact (0 < m) := ⟨hm⟩
  let : Fact (0 < n) := ⟨hn⟩
  exact ∑ w : FussWords.PathsByNE m n k, X^(FussWords.countNNE w.val)

set_option backward.isDefEq.respectTransparency false in
theorem actualEnumerator_eq_pathPolynomial (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) :
    actualEnumerator m n k hm hn = FussSlot.pathPolynomial m n k hm hn := by
  let : Fact (0 < m) := ⟨hm⟩
  let : Fact (0 < n) := ⟨hn⟩
  unfold actualEnumerator
  rw [← (FussWords.pathsByCountEquiv m n k).symm.sum_comp]
  rw [Fintype.sum_sigma]
  unfold FussSlot.pathPolynomial
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hconst : ∀ w : FussWords.DyckPaths m n k i.val, FussWords.countNNE w.val = i.val :=
    fun w => w.property.2.2.2.2.2
  change (∑ w : FussWords.DyckPaths m n k i.val, X^(FussWords.countNNE w.val)) = _
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Polynomial.C_eq_natCast]
  rfl

theorem actualEnumerator_eq_closedForm (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) :
    actualEnumerator m n k hm hn = FussCatalan.closedForm m n k := by
  rw [actualEnumerator_eq_pathPolynomial, FussSlot.pathPolynomial_eq_closedForm m n k hm hn hk hkn]

theorem fussCatalan_conjecture (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) : (actualEnumerator m n k hm hn).Splits := by
  rw [actualEnumerator_eq_closedForm m n k hm hn hk hkn]
  exact FussCatalan.closedForm_splits m n k

/-- The Fuss parameter changes the enumerator only by a positive scalar. -/
theorem actualEnumerator_scalar_reduction (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) :
    actualEnumerator m n k hm hn =
      C (((n+1 : ℝ) * ((m*n+1).choose k : ℝ)) /
        ((m*n+1 : ℝ) * ((n+1).choose k : ℝ))) *
      actualEnumerator 1 n k (by omega) hn := by
  rw [actualEnumerator_eq_closedForm m n k hm hn hk hkn,
    actualEnumerator_eq_closedForm 1 n k (by omega) hn hk hkn]
  have hp : (0 : ℝ) < ((n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n+1)
  have hp' : ((n+1).choose k : ℝ) ≠ 0 := ne_of_gt hp
  have hn' : (n+1 : ℝ) ≠ 0 := by positivity
  have hm' : (m*n+1 : ℝ) ≠ 0 := by positivity
  unfold FussCatalan.closedForm
  by_cases h : n = k
  · subst k
    simp only [↓reduceIte, one_mul, Nat.cast_one]
    rw [← Polynomial.C_mul]
    congr 1
    field_simp
  · simp only [h, ↓reduceIte, one_mul, Nat.cast_one]
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    field_simp

end FussFinal
-- from Conjectures.FussRoots.lean

/-! Root-count refinements for the Fuss--Catalan polynomial. -/
namespace FussRoots
open Polynomial Filter
open scoped Topology

theorem binomial_nonzero (d e : ℕ) : FussCatalan.binomialPolynomial d e ≠ 0 := by
  intro h
  have hp := FussCatalan.binomialPolynomial_pos d e (x := 0) (by norm_num)
  simp [h] at hp

theorem binomial_roots_card (d e : ℕ) (hde : d ≤ e) :
    (FussCatalan.binomialPolynomial d e).roots.card = d := by
  exact (splits_iff_card_roots.mp (FussCatalan.binomialPolynomial_splits d e hde)).trans
    (FussCatalan.binomialPolynomial_natDegree d e hde)

theorem binomial_roots_negative (d e : ℕ) (x : ℝ)
    (hx : x ∈ (FussCatalan.binomialPolynomial d e).roots) : x < 0 := by
  exact FussCatalan.binomialPolynomial_real_root_negative d e x
    ((mem_roots (binomial_nonzero d e)).mp hx)

/-- The logarithmic-derivative summands have strictly negative derivatives away from roots. -/
theorem reciprocalSum_hasDeriv (s : Multiset ℝ) (x : ℝ) (hx : ∀ r ∈ s, x ≠ r) :
    HasDerivAt (fun t => (s.map (fun r => 1 / (t-r))).sum)
      (-(s.map (fun r => 1 / (x-r)^2)).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using (hasDerivAt_const x (0 : ℝ))
  | @cons a s ih =>
    have ha : x ≠ a := hx a (by simp)
    have hs : ∀ r ∈ s, x ≠ r := by intro r hr; exact hx r (by simp [hr])
    have hterm := ((hasDerivAt_id x).sub_const a).inv (sub_ne_zero.mpr ha)
    have hsum := ih hs
    have h2 := hterm.fun_add hsum
    have hf : (fun t => ((a ::ₘ s).map (fun r => 1 / (t - r))).sum) =
        fun t => (fun x => id x - a)⁻¹ t + (s.map (fun r => 1 / (t - r))).sum := by
      funext t; simp [Multiset.map_cons, Multiset.sum_cons]
    rw [hf]
    refine h2.congr_deriv ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, id]
    ring

theorem reciprocalSquare_sum_pos (s : Multiset ℝ) (x : ℝ) (hne : s ≠ 0)
    (hx : ∀ r ∈ s, x ≠ r) : 0 < (s.map (fun r => 1/(x-r)^2)).sum := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons a s ih =>
    have ha : x ≠ a := hx a (by simp)
    have hfirst : 0 < 1/(x-a)^2 := by positivity
    have hrest : 0 ≤ (s.map (fun r => 1/(x-r)^2)).sum := by
      apply Multiset.sum_nonneg
      intro y hy
      obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hy
      positivity
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith

/-- Away from roots of a split real polynomial, all critical points are simple. -/
theorem derivative_simple_away (p : ℝ[X]) (hp : p.Splits) (hp' : p.derivative ≠ 0)
    (x : ℝ) (hx : p.eval x ≠ 0) (hcrit : p.derivative.eval x = 0) :
    p.derivative.derivative.eval x ≠ 0 := by
  have hdeg : p.natDegree ≠ 0 := by
    intro h
    exact hp' (Polynomial.derivative_eq_zero.mpr h)
  have hroots : p.roots ≠ 0 := hp.roots_ne_zero hdeg
  have haway : ∀ r ∈ p.roots, x ≠ r := by
    intro r hr he
    subst r
    apply hx
    exact (mem_roots'.mp hr).2
  have hrecip := reciprocalSum_hasDeriv p.roots x haway
  have hpos := reciprocalSquare_sum_pos p.roots x hroots haway
  have hquot := (p.derivative.hasDerivAt x).div (p.hasDerivAt x) hx
  have hevent : (fun t => (p.roots.map (fun r => 1/(t-r))).sum) =ᶠ[𝓝 x]
      (fun t => p.derivative.eval t / p.eval t) := by
    filter_upwards [(p.hasDerivAt x).continuousAt.eventually_ne hx] with t ht
    exact (hp.eval_derivative_div_eval_of_ne_zero ht).symm
  have heq := (hquot.congr_of_eventuallyEq hevent).unique hrecip
  intro hsecond
  simp [hcrit, hsecond] at heq
  simp only [one_div] at hpos
  linarith

/-- Iterated derivatives of the two-endpoint polynomial have simple interior roots. -/
theorem base_iterate_simple_away (d e r : ℕ) :
    let p : ℝ[X] := derivative^[r] (X^(d+1) * (1-X)^e)
    p ≠ 0 → ∀ x : ℝ, x ≠ 0 → x ≠ 1 → p.IsRoot x → ¬p.derivative.IsRoot x := by
  induction r with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    intro hp x hx0 hx1 hroot
    exfalso
    have he : (X^(d+1) * (1-X)^e : ℝ[X]).eval x ≠ 0 := by
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one]
      exact mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hx1)))
    exact he hroot
  | succ r ih =>
    dsimp only at ih ⊢
    simp only [Function.iterate_succ_apply']
    let p : ℝ[X] := derivative^[r] (X^(d+1) * (1-X)^e)
    change p.derivative ≠ 0 → ∀ x : ℝ, x ≠ 0 → x ≠ 1 →
      p.derivative.IsRoot x → ¬p.derivative.derivative.IsRoot x
    intro hpd x hx0 hx1 hroot
    have hp : p ≠ 0 := by intro h; simp [h] at hpd
    by_cases hpx : p.IsRoot x
    · exact False.elim ((ih hp x hx0 hx1 hpx) hroot)
    · exact derivative_simple_away p (FussCatalan.splits_iterate_derivative _ (by
        apply Splits.mul (Splits.X_pow _)
        apply Splits.pow _ e
        have heq : (1-X : ℝ[X]) = -(X + C (-1)) := by simp; ring
        rw [heq]
        exact (Splits.X_add_C (-1)).neg) r) hpd x hpx hroot

theorem core_simple_away (d e : ℕ) (hde : d ≤ e) (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hx : (FussCatalan.derivativeCore d e).IsRoot x) :
    ¬(FussCatalan.derivativeCore d e).derivative.IsRoot x := by
  intro hdx
  change (FussCatalan.derivativeCore d e).eval x = 0 at hx
  change (FussCatalan.derivativeCore d e).derivative.eval x = 0 at hdx
  let p : ℝ[X] := derivative^[d] (X^(d+1) * (1-X)^e)
  have hp : p ≠ 0 := by
    intro h
    have hd := FussCatalan.base_derivative_natDegree d e
    change p.natDegree = e+1 at hd
    rw [h, natDegree_zero] at hd
    omega
  have hf := FussCatalan.base_derivative_factorization d e hde
  change p = _ at hf
  have hroot : p.IsRoot x := by
    rw [hf]
    simp only [IsRoot, eval_mul, hx, mul_zero]
  have hdroot : p.derivative.IsRoot x := by
    rw [hf]
    simp only [derivative_mul, IsRoot, eval_add, eval_mul, hx, hdx, mul_zero, zero_add]
  exact (base_iterate_simple_away d e d hp x hx0 hx1 hroot) hdroot

theorem fractional_power_identity_real (y : ℝ) (hy : y ≠ 1) (d j : ℕ) (hj : j ≤ d) :
    (-y)^j * (1-y)^(d-j) = (1-y)^d * (y/(y-1))^j := by
  have heq : (1-y) * (y/(y-1)) = -y := by field_simp; ring
  calc
    _ = ((1-y) * (y/(y-1)))^j * (1-y)^(d-j) := by rw [heq]
    _ = (1-y)^(j+(d-j)) * (y/(y-1))^j := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [Nat.add_sub_of_le hj]

theorem core_eval_substitution_real (d e : ℕ) (y : ℝ) (hy : y ≠ 1) :
    (FussCatalan.derivativeCore d e).eval y =
      (1-y)^d * (FussCatalan.binomialPolynomial d e).eval (y/(y-1)) := by
  simp only [FussCatalan.derivativeCore, FussCatalan.binomialPolynomial, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_neg, eval_sub, eval_one, eval_X]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa using hj
  rw [mul_assoc, fractional_power_identity_real y hy d j hjd]
  ring

/-- Every real zero of the binomial polynomial is simple. -/
theorem binomial_real_root_simple (d e : ℕ) (hde : d ≤ e) (x : ℝ)
    (hx : (FussCatalan.binomialPolynomial d e).IsRoot x) :
    ¬(FussCatalan.binomialPolynomial d e).derivative.IsRoot x := by
  intro hdx
  have hxneg : x < 0 := FussCatalan.binomialPolynomial_real_root_negative d e x hx
  change (FussCatalan.binomialPolynomial d e).eval x = 0 at hx
  change (FussCatalan.binomialPolynomial d e).derivative.eval x = 0 at hdx
  -- The fractional-linear map sends a negative zero into the open unit interval.
  have hx1 : x ≠ 1 := by linarith
  have hx0 : x ≠ 0 := ne_of_lt hxneg
  let y : ℝ := x/(x-1)
  have hy1 : y ≠ 1 := by
    dsimp [y]
    intro heq
    have : x = x-1 := (div_eq_one_iff_eq (sub_ne_zero.mpr hx1)).mp heq
    linarith
  have hy0 : y ≠ 0 := by dsimp [y]; exact div_ne_zero hx0 (sub_ne_zero.mpr hx1)
  have hyx : y/(y-1) = x := by dsimp [y]; field_simp; ring
  have hQ : (FussCatalan.derivativeCore d e).IsRoot y := by
    change (FussCatalan.derivativeCore d e).eval y = 0
    rw [core_eval_substitution_real d e y hy1, hyx, hx, mul_zero]
  have hphi := (hasDerivAt_id y).div ((hasDerivAt_id y).sub_const 1) (sub_ne_zero.mpr hy1)
  have hH := ((FussCatalan.binomialPolynomial d e).hasDerivAt (y/(y-1))).comp y hphi
  have hpow := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).pow d
  have hprod := hpow.fun_mul hH
  have hprod0 : HasDerivAt (fun t : ℝ => (1-t)^d *
      (FussCatalan.binomialPolynomial d e).eval (t/(t-1))) 0 y := by
    refine hprod.congr_deriv ?_
    · change ((d : ℝ) * (1-y)^(d-1) * (0-1)) *
        (FussCatalan.binomialPolynomial d e).eval (y/(y-1)) +
      (1-y)^d * ((FussCatalan.binomialPolynomial d e).derivative.eval (y/(y-1)) *
        ((1*(y-1)-y*1)/(y-1)^2)) = 0
      simp [hyx, hx, hdx]
  have hevent : (fun t : ℝ => (1-t)^d *
      (FussCatalan.binomialPolynomial d e).eval (t/(t-1))) =ᶠ[𝓝 y]
      (fun t => (FussCatalan.derivativeCore d e).eval t) := by
    filter_upwards [(continuousAt_id.eventually_ne hy1)] with t ht
    exact (core_eval_substitution_real d e t ht).symm
  have hQ' : (FussCatalan.derivativeCore d e).derivative.IsRoot y := by
    have huniq := ((FussCatalan.derivativeCore d e).hasDerivAt y |>.congr_of_eventuallyEq hevent).unique hprod0
    exact huniq
  exact (core_simple_away d e hde y hy0 hy1 hQ) hQ'

theorem binomial_roots_nodup (d e : ℕ) (hde : d ≤ e) :
    (FussCatalan.binomialPolynomial d e).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra h
  have hmul : 1 < (FussCatalan.binomialPolynomial d e).rootMultiplicity x := by omega
  have ⟨hx,hdx⟩ := (one_lt_rootMultiplicity_iff_isRoot (binomial_nonzero d e)).mp hmul
  exact (binomial_real_root_simple d e hde x hx) hdx

theorem binomial_distinct_negative_roots (d e : ℕ) (hde : d ≤ e) :
    (FussCatalan.binomialPolynomial d e).roots.toFinset.card = d ∧
      ∀ x ∈ (FussCatalan.binomialPolynomial d e).roots.toFinset, x < 0 := by
  classical
  constructor
  · rw [Multiset.toFinset_card_of_nodup (binomial_roots_nodup d e hde)]
    exact binomial_roots_card d e hde
  · intro x hx
    exact binomial_roots_negative d e x (Multiset.mem_toFinset.mp hx)

theorem actual_roots_nonboundary (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k < n) :
    (FussFinal.actualEnumerator m n k hm hn).roots =
      0 ::ₘ (FussCatalan.binomialPolynomial (min (k-1) (n-k-1)) (max (k-1) (n-k-1))).roots := by
  have hL : k ≤ m*n+1 := by nlinarith
  have hc : (0 : ℝ) < ((m*n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hL
  have hs : ((m*n+1).choose k : ℝ) / (m*n+1) ≠ 0 := div_ne_zero (ne_of_gt hc) (by positivity)
  have hk' : ((k-1+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k-1+1 ≠ 0)
  rw [FussFinal.actualEnumerator_eq_closedForm m n k hm hn hk (by omega)]
  simp only [FussCatalan.closedForm, show n ≠ k by omega, ↓reduceIte]
  rw [FussCatalan.enumeratorFactor_identity]
  rw [roots_C_mul _ hs, mul_assoc, roots_C_mul _ hk']
  rw [roots_mul (mul_ne_zero X_ne_zero (binomial_nonzero _ _)), roots_X]
  rfl

/-- The nonconstant path polynomial has a simple zero at 0 and exactly the stated
number of simple negative zeros. -/
theorem actual_roots_simple_and_count (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k < n) :
    (FussFinal.actualEnumerator m n k hm hn).roots.Nodup ∧
    ((FussFinal.actualEnumerator m n k hm hn).roots.filter (fun x => x < 0)).card =
      min (k-1) (n-k-1) ∧
    (FussFinal.actualEnumerator m n k hm hn).roots.count 0 = 1 := by
  classical
  let d := min (k-1) (n-k-1)
  let e := max (k-1) (n-k-1)
  have hde : d ≤ e := min_le_max
  have hnzero : (0 : ℝ) ∉ (FussCatalan.binomialPolynomial d e).roots := by
    intro h
    have hh := binomial_roots_negative d e 0 h
    linarith
  have hfilter : (FussCatalan.binomialPolynomial d e).roots.filter (fun x => x < 0) =
      (FussCatalan.binomialPolynomial d e).roots := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    exact binomial_roots_negative d e x hx
  rw [actual_roots_nonboundary m n k hm hn hk hkn]
  change (0 ::ₘ (FussCatalan.binomialPolynomial d e).roots).Nodup ∧
    ((0 ::ₘ (FussCatalan.binomialPolynomial d e).roots).filter (fun x => x < 0)).card = d ∧
    (0 ::ₘ (FussCatalan.binomialPolynomial d e).roots).count 0 = 1
  simp [hnzero, binomial_roots_nodup d e hde, hfilter, binomial_roots_card d e hde]

/-- The scalar reduction transfers every statement depending only on the root multiset. -/
theorem actual_roots_independent_of_fuss (m n k : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hkn : k ≤ n) :
    (FussFinal.actualEnumerator m n k hm hn).roots =
      (FussFinal.actualEnumerator 1 n k (by omega) hn).roots := by
  have hL : k ≤ m*n+1 := by nlinarith
  have hp : (0 : ℝ) < ((m*n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hL
  have hq : (0 : ℝ) < ((n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n+1)
  have hs : ((n+1 : ℝ) * ((m*n+1).choose k : ℝ)) /
      ((m*n+1 : ℝ) * ((n+1).choose k : ℝ)) ≠ 0 := by positivity
  rw [FussFinal.actualEnumerator_scalar_reduction m n k hm hn hk hkn, roots_C_mul _ hs]

theorem transfer_root_relation (m n k n' k' : ℕ) (hm : 0 < m) (hn : 0 < n) (hn' : 0 < n')
    (hk : 0 < k) (hkn : k ≤ n) (hk' : 0 < k') (hk'n : k' ≤ n')
    (R : Multiset ℝ → Multiset ℝ → Prop)
    (h : R (FussFinal.actualEnumerator 1 n k (by omega) hn).roots
      (FussFinal.actualEnumerator 1 n' k' (by omega) hn').roots) :
    R (FussFinal.actualEnumerator m n k hm hn).roots
      (FussFinal.actualEnumerator m n' k' hm hn').roots := by
  rwa [actual_roots_independent_of_fuss m n k hm hn hk hkn,
    actual_roots_independent_of_fuss m n' k' hm hn' hk' hk'n]

end FussRoots

/-! ## Bridge to the platform definitions (added for this submission) -/

namespace FussBridge

open Polynomial

theorem count_tf (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases x <;> simp <;> omega

theorem endHeight_eq (m : ℕ) (w : List Bool) (h : ℤ) :
    FussWords.endHeight m h w = h + m * (w.count true : ℤ) - w.count false := by
  induction w generalizing h with
  | nil => simp [FussWords.endHeight]
  | cons x xs ih =>
    cases x <;> simp [FussWords.endHeight, ih] <;> ring

theorem safeWord_iff (m : ℕ) (w : List Bool) (h : ℤ) :
    FussWords.safeWord m h w ↔ ∀ j < w.length,
      0 ≤ h + m * ((w.take j).count true : ℤ) - (w.take j).count false := by
  induction w generalizing h with
  | nil => simp [FussWords.safeWord]
  | cons x xs ih =>
    simp only [FussWords.safeWord, ih, List.length_cons]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := hrest j (by omega)
        cases x <;> simp [List.take_succ_cons] at this ⊢ <;> push_cast at this ⊢ <;> linarith
    · intro H
      refine ⟨by simpa using H 0 (by omega), fun j hj => ?_⟩
      have := H (j+1) (by omega)
      cases x <;> simp [List.take_succ_cons] at this ⊢ <;> push_cast at this ⊢ <;> linarith

theorem isDyck_iff (m n : ℕ) (w : List Bool) :
    Prove2MeAlexanderssonFussCatalanSimpleRoots.IsDyck m n w ↔
      (w.count true = n ∧ w.count false = m*n ∧ FussWords.safeWord m 0 w ∧
        FussWords.endHeight m 0 w = 0) := by
  unfold Prove2MeAlexanderssonFussCatalanSimpleRoots.IsDyck
  rw [safeWord_iff, endHeight_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j _ => ?_, ?_⟩
    · have := h3 j (by omega)
      have : ((w.take j).count false : ℤ) ≤ m * ((w.take j).count true : ℤ) := by exact_mod_cast this
      linarith
    · rw [h1, h2]; push_cast; ring
  · rintro ⟨h1, h2, h3, _⟩
    refine ⟨h1, h2, fun j hj => ?_⟩
    rcases lt_or_ge j w.length with hlt | hge
    · have := h3 j hlt
      have : ((w.take j).count false : ℤ) ≤ m * ((w.take j).count true : ℤ) := by linarith
      exact_mod_cast this
    · rw [List.take_of_length_le hge, h1, h2]

theorem occ_cons (p : List Bool) (x : Bool) (xs : List Bool) :
    Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences p (x :: xs) =
      (if (x :: xs).take p.length = p then 1 else 0) +
        Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences p xs := by
  unfold Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences
  simp only [List.length_cons]
  rcases le_or_gt p.length (xs.length + 1) with hle | hgt
  · rw [show xs.length + 1 + 1 - p.length = (xs.length + 1 - p.length) + 1 by omega,
      List.range_succ_eq_map, List.filter_cons, List.filter_map, List.drop_zero]
    simp only [Function.comp_def, List.drop_succ_cons]
    by_cases hp : List.take p.length (x :: xs) = p <;> simp [hp] <;> omega
  · have hne : (x :: xs).take p.length ≠ p := by
      intro h
      have := congrArg List.length h
      simp at this; omega
    rw [show xs.length + 1 + 1 - p.length = 0 by omega, show xs.length + 1 - p.length = 0 by omega]
    simp [hne]

theorem occ_nil (p : List Bool) (hp : p ≠ []) :
    Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences p [] = 0 := by
  unfold Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences
  have : 0 < p.length := List.length_pos_iff.mpr hp
  simp [show 0 + 1 - p.length = 0 by omega]

theorem countNE_eq (w : List Bool) :
    FussWords.countNE w = Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences [true, false] w := by
  induction w with
  | nil => rw [occ_nil _ (by simp)]; rfl
  | cons x xs ih =>
    rw [occ_cons, ← ih]
    simp only [FussWords.countNE]
    congr 1
    cases xs with
    | nil => cases x <;> simp
    | cons y ys => cases x <;> cases y <;> simp

theorem countNNE_eq (w : List Bool) :
    FussWords.countNNE w =
      Prove2MeAlexanderssonFussCatalanSimpleRoots.occurrences [true, true, false] w := by
  induction w with
  | nil => rw [occ_nil _ (by simp)]; rfl
  | cons x xs ih =>
    rw [occ_cons, ← ih]
    simp only [FussWords.countNNE]
    congr 1
    have : (x :: xs).take [true, true, false].length = x :: xs.take 2 := rfl
    rw [this]
    cases x <;> simp

theorem enumerator_eq (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Prove2MeAlexanderssonFussCatalanSimpleRoots.enumerator m n k =
      FussFinal.actualEnumerator m n k hm hn := by
  classical
  let : Fact (0 < m) := ⟨hm⟩
  let : Fact (0 < n) := ⟨hn⟩
  unfold Prove2MeAlexanderssonFussCatalanSimpleRoots.enumerator FussFinal.actualEnumerator
  simp only
  rw [← Finset.sum_filter]
  have hlen : ∀ w : FussWords.PathsByNE m n k, w.val.length = n + m*n := by
    intro w
    rw [← count_tf, w.property.1, w.property.2.1]
  refine Finset.sum_bij'
    (fun a ha => (⟨List.ofFn a, ?_⟩ : FussWords.PathsByNE m n k))
    (fun w _ => fun i => w.val.get ⟨i.val, by rw [hlen]; exact i.isLt⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨hd, hk⟩ := ha
    obtain ⟨h1, h2, h3, h4⟩ := (isDyck_iff m n _).mp hd
    exact ⟨h1, h2, h3, h4, (countNE_eq _).trans hk⟩
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hw : List.ofFn (fun i : Fin (n + m*n) => w.val.get ⟨i.val, by rw [hlen]; exact i.isLt⟩) = w.val := by
      apply List.ext_get
      · simp [hlen]
      · intro i h1 h2; simp
    rw [hw]
    obtain ⟨h1, h2, h3, h4, h5⟩ := w.property
    exact ⟨(isDyck_iff m n _).mpr ⟨h1, h2, h3, h4⟩, (countNE_eq _).symm.trans h5⟩
  · intro a _
    funext i
    simp
  · intro w _
    apply Subtype.ext
    apply List.ext_get
    · simp [hlen]
    · intro i h1 h2; simp
  · intro a _
    simp only
    rw [countNNE_eq]

end FussBridge

open Polynomial in
theorem solution (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : Fin (min (k-1) (n-k-1)) → ℝ,
      StrictMono r ∧ (∀ i, r i < 0) ∧
      Prove2MeAlexanderssonFussCatalanSimpleRoots.enumerator m n k =
        Polynomial.C c*Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) := by
  classical
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  rw [FussBridge.enumerator_eq m n k hm0 hn0]
  set dd := min (k-1) (n-k-1)
  set ee := max (k-1) (n-k-1)
  set B := FussCatalan.binomialPolynomial dd ee
  have hde : dd ≤ ee := min_le_max
  have hL : k ≤ m*n+1 := by nlinarith
  have hc : (0 : ℝ) < ((m*n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hL
  set s : ℝ := ((m*n+1).choose k : ℝ) / (m*n+1)
  have hs : 0 < s := by positivity
  have hE : FussFinal.actualEnumerator m n k hm0 hn0 =
      C (s * ((k-1+1 : ℕ) : ℝ)) * X * B := by
    rw [FussFinal.actualEnumerator_eq_closedForm m n k hm0 hn0 (by omega) (by omega)]
    simp only [FussCatalan.closedForm, show n ≠ k by omega, ↓reduceIte]
    rw [FussCatalan.enumeratorFactor_identity, C_mul]
    ring
  have hcard : Multiset.card B.roots = B.natDegree := by
    rw [FussRoots.binomial_roots_card dd ee hde, FussCatalan.binomialPolynomial_natDegree dd ee hde]
  have hBprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hlc : 0 < B.leadingCoeff := by
    rw [leadingCoeff, FussCatalan.binomialPolynomial_natDegree dd ee hde,
      FussCatalan.binomialPolynomial_coeff, if_pos le_rfl]
    have h1 : 0 < (ee.choose dd : ℝ) := by exact_mod_cast Nat.choose_pos hde
    have h2 : 0 < (dd.choose dd : ℝ) := by exact_mod_cast Nat.choose_pos le_rfl
    apply div_pos (mul_pos h2 h1)
    positivity
  have hnodup := FussRoots.binomial_roots_nodup dd ee hde
  set S := B.roots.toFinset
  have hS : S.card = dd := by
    rw [Multiset.toFinset_card_of_nodup hnodup, FussRoots.binomial_roots_card dd ee hde]
  let r : Fin dd → ℝ := fun i => S.orderEmbOfFin hS i
  have hk' : (0:ℝ) < ((k-1+1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < k-1+1)
  refine ⟨s * ((k-1+1 : ℕ) : ℝ) * B.leadingCoeff, mul_pos (mul_pos hs hk') hlc, r,
    (S.orderEmbOfFin hS).strictMono, ?_, ?_⟩
  · intro i
    exact FussRoots.binomial_roots_negative dd ee _ (Multiset.mem_toFinset.mp (S.orderEmbOfFin_mem hS i))
  · have hprod : (B.roots.map fun a => X - C a).prod = ∏ i, (X - C (r i)) := by
      have h1 : (B.roots.map fun a => X - C a).prod = ∏ x ∈ S, (X - C x) := by
        rw [Finset.prod_eq_multiset_prod]
        congr 2
        exact (Multiset.dedup_eq_self.mpr hnodup).symm
      rw [h1]
      symm
      apply Finset.prod_nbij (fun i => S.orderEmbOfFin hS i)
      · intro i _; exact S.orderEmbOfFin_mem hS i
      · intro i _ j _ hij; exact (S.orderEmbOfFin hS).injective hij
      · intro x hx
        have : x ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, hi⟩ := this
        exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), hi⟩
      · intro i _; rfl
    rw [hE]
    conv_lhs => rw [← hBprod]
    rw [hprod]
    simp only [C_mul]
    ring
