-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.decode_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:42.298492+00:00
-- url     : https://prove2.me/submissions/b6faa569-01ec-4588-b623-9000c38f1c81

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.MemL.BRB
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL
theorem bitsNat_map (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    bitsNat (L.map fun d => decide (d = 1)) = Nat.ofDigits 2 L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have hd := hL d (by simp)
    have h2 := ih (fun x hx => hL x (by simp [hx]))
    unfold bitsNat at h2 ⊢
    simp only [List.map_cons, List.foldr_cons, Nat.ofDigits_cons] at h2 ⊢
    rw [h2]
    interval_cases d <;> simp
theorem bitsNat_natBits (n : ℕ) : bitsNat (natBits n) = n := by
  unfold natBits
  rw [bitsNat_map _ (fun d hd => Nat.digits_lt_base (by norm_num) hd), Nat.ofDigits_digits]
theorem prefixLength_replicate (m : ℕ) (t : Bits) :
    prefixLength (List.replicate m true ++ false :: t) = some (m, t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, prefixLength, ih]
theorem readNat_encodeNat (n : ℕ) (rest : Bits) :
    readNat (encodeNat n ++ rest) = some (n, rest) := by
  simp only [readNat, encodeNat, List.append_assoc, List.cons_append, prefixLength_replicate]
  simp [List.take_left', List.drop_left', bitsNat_natBits]
theorem encodeNat_ne_nil (n : ℕ) : encodeNat n ≠ [] := by
  simp [encodeNat]
theorem length_le_length_pack (ns : List ℕ) : ns.length ≤ (pack ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h1 : 1 ≤ (encodeNat n).length := List.length_pos_iff.mpr (encodeNat_ne_nil n)
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega
theorem unpackAux_pack (ns : List ℕ) : ∀ fuel, ns.length ≤ fuel →
    unpackAux fuel (pack ns) = some ns := by
  induction ns with
  | nil => intro fuel _; cases fuel <;> simp [unpackAux, pack]
  | cons n ns ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hp : pack (n :: ns) = encodeNat n ++ pack ns := by simp [pack]
    have hne : encodeNat n ++ pack ns ≠ [] := by simp [encodeNat_ne_nil]
    rw [hp]
    simp only [unpackAux, hne, if_false, readNat_encodeNat]
    simp only [List.length_cons] at hf
    simp [ih f (by omega)]
theorem unpack_pack (ns : List ℕ) : unpack (pack ns) = some ns :=
  unpackAux_pack ns _ (length_le_length_pack ns)
theorem intDecode_intCode (z : ℤ) : intDecode (intCode z) = z := by
  unfold intDecode intCode
  by_cases hz : z < 0
  · simp only [hz, if_true]
    have h1 : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    simp only [h1, if_false, h2]
    omega
  · simp only [hz, if_false]
    have h1 : (2 * z.natAbs) % 2 = 0 := by omega
    have h2 : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [h1, if_true, h2]
    omega
theorem ratAt_of (L : List ℕ) (j : ℕ) (q : ℚ) (h0 : L.getD j 0 = intCode q.num)
    (h1 : L.getD (j + 1) 0 = q.den - 1) : ratAt L j = q := by
  unfold ratAt
  rw [h0, h1, intDecode_intCode, Nat.sub_add_cancel q.den_pos]
  exact Rat.num_div_den q
theorem ratAt_ratCode (q : ℚ) : ratAt (ratCode q) 0 = q :=
  ratAt_of _ _ _ (by simp [ratCode]) (by simp [ratCode])
theorem length_ratCode (q : ℚ) : (ratCode q).length = 2 := rfl
theorem ratAt_append_left (M post : List ℕ) (k : ℕ) (hk : k + 1 < M.length) :
    ratAt (M ++ post) k = ratAt M k := by
  unfold ratAt
  rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hk]
theorem ratAt_append_right (pre M : List ℕ) (k : ℕ) :
    ratAt (pre ++ M) (pre.length + k) = ratAt M k := by
  unfold ratAt
  rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
  simp only [show pre.length + k + 1 - pre.length = k + 1 by omega,
    show pre.length + k - pre.length = k by omega]
theorem getD_flatMap_const {α β : Type} (f : α → List β) (c : ℕ) (x : β) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → ∀ (d j : ℕ) (hd : d < l.length), j < c →
      (l.flatMap f).getD (d * c + j) x = (f l[d]).getD j x
  | [], _, d, j, hd, _ => absurd hd (by simp)
  | a :: l, hf, 0, j, _, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    exact List.getD_append _ _ _ _ (by rw [hf a (by simp)]; exact hj)
  | a :: l, hf, d + 1, j, hd, hj => by
    have ha := hf a (by simp)
    rw [List.flatMap_cons, show (d + 1) * c + j = (f a).length + (d * c + j) by rw [ha]; ring,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      getD_flatMap_const f c x l (fun b hb => hf b (by simp [hb])) d j
        (by simpa using hd) hj]
    simp
theorem length_flatMap_const {α β : Type} (f : α → List β) (c : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | a :: l, hf => by
    rw [List.flatMap_cons, List.length_append, hf a (by simp),
      length_flatMap_const f c l (fun b hb => hf b (by simp [hb]))]
    simp; ring
theorem ratAt_flatMap_const {α : Type} (f : α → List ℕ) (c : ℕ) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = c) (d j : ℕ) (hd : d < l.length) (hj : j + 1 < c) :
    ratAt (l.flatMap f) (d * c + j) = ratAt (f l[d]) j := by
  unfold ratAt
  rw [getD_flatMap_const f c 0 l hf d j hd (by omega), show d * c + j + 1 = d * c + (j + 1) by ring,
    getD_flatMap_const f c 0 l hf d (j + 1) hd hj]
theorem ratAt_flatMap_ratCode (σ : List ℚ) (j : ℕ) :
    ratAt (σ.flatMap ratCode) (2 * j) = σ.getD j 0 := by
  by_cases hj : j < σ.length
  · rw [show 2 * j = j * 2 + 0 by ring,
      ratAt_flatMap_const ratCode 2 σ (fun a _ => rfl) j 0 hj (by norm_num), ratAt_ratCode,
      List.getD_eq_getElem _ _ hj]
  · have hl := length_flatMap_const ratCode 2 σ (fun a _ => rfl)
    unfold ratAt
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp [intDecode]
theorem ordered_map_val (S : Finset ℚ) : (ordered S).map Subtype.val = S.sort (· ≤ ·) := by
  unfold ordered
  have := Finset.map_sort (Function.Embedding.subtype (· ∈ S)) S.attach (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => Iff.rfl)
  simpa [Finset.attach_map_val] using this
theorem mergeSort_dedup_eq (l : List ℚ) :
    (l.dedup.mergeSort fun a b => decide (a ≤ b)) = l.toFinset.sort (· ≤ ·) := by
  have hp := List.mergeSort_perm l.dedup (fun a b => decide (a ≤ b))
  have hnd : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Nodup :=
    hp.nodup_iff.2 (List.nodup_dedup l)
  have hpw : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simpa using le_total a b) l.dedup
    exact this.imp (fun h => by simpa using h)
  have h := (List.toFinset_sort (· ≤ ·) hnd).2 hpw
  have hfs : (l.dedup.mergeSort fun a b => decide (a ≤ b)).toFinset = l.toFinset := by
    ext x; simp [hp.mem_iff]
  rw [hfs] at h
  exact h.symm
def encL {n : ℕ} (A : DFPA (Fin n)) : List ℕ :=
  [n, A.bids.card, A.prior.length] ++ ((A.bids.sort (· ≤ ·)).flatMap ratCode) ++
  (A.prior.flatMap fun d => ((List.finRange n).flatMap fun i => ratCode (d.value i)) ++ ratCode d.mass)
theorem encodeD_eq {n : ℕ} (A : DFPA (Fin n)) : encodeD A = pack (encL A) := rfl
theorem encodeD_of_decodeD {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
    (h : decodeD s = some ⟨n, A⟩) : encodeD A = s := by
  unfold decodeD at h
  cases hu : unpack s with
  | none => simp [hu] at h
  | some ns =>
    simp only [hu, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with h1 h2
    · simp only [Option.pure_def, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨hn, hA⟩ := h
      subst hn
      rw [← eq_of_heq hA]; exact h2
theorem nsOf_eq {s : List Bool} {n : ℕ} {A : DFPA (Fin n)}
    (h : decodeD s = some ⟨n, A⟩) : nsOf s = encL A := by
  rw [← encodeD_of_decodeD h, encodeD_eq]
  simp [nsOf, unpack_pack]
def encHead {n : ℕ} (A : DFPA (Fin n)) : List ℕ :=
  [n, A.bids.card, A.prior.length] ++ ((A.bids.sort (· ≤ ·)).flatMap ratCode)
def encQ (n : ℕ) (d : PriorAtom (Fin n)) : List ℕ := (List.finRange n).flatMap fun i => ratCode (d.value i)
def encG (n : ℕ) (d : PriorAtom (Fin n)) : List ℕ := encQ n d ++ ratCode d.mass
theorem encL_eq {n : ℕ} (A : DFPA (Fin n)) : encL A = encHead A ++ A.prior.flatMap (encG n) := rfl
theorem encHead_len {n : ℕ} (A : DFPA (Fin n)) : (encHead A).length = 3 + 2 * A.bids.card := by
  unfold encHead
  rw [List.length_append, length_flatMap_const ratCode 2 _ (fun _ _ => rfl), Finset.length_sort]
  simp; ring
theorem encQ_len (n : ℕ) (d : PriorAtom (Fin n)) : (encQ n d).length = 2 * n := by
  unfold encQ; rw [length_flatMap_const _ 2 _ (fun _ _ => rfl)]; simp; ring
theorem encG_len (n : ℕ) (d : PriorAtom (Fin n)) : (encG n d).length = 2 * n + 2 := by
  unfold encG; rw [List.length_append, encQ_len]; rfl
theorem encL_len {n : ℕ} (A : DFPA (Fin n)) :
    (encL A).length = 3 + 2 * A.bids.card + A.prior.length * (2 * n + 2) := by
  rw [encL_eq, List.length_append, encHead_len, length_flatMap_const _ _ _ (fun d _ => encG_len n d)]
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp); intro i h1 h2; simp
theorem bridge (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    nOf (nsOf s) = n ∧ kOf (nsOf s) = A.bids.card ∧ mOf (nsOf s) = A.prior.length ∧
    (List.range (kOf (nsOf s))).map (bidAt (nsOf s)) = (ordered A.bids).map Subtype.val ∧
    (∀ (d : Fin A.prior.length) (i : Fin n),
      valAt (nsOf s) d.val i.val = A.prior[d].value i ∧ massAt (nsOf s) d.val = A.prior[d].mass) ∧
    clonesL (nsOf s) = clonesA A := by
  rw [nsOf_eq hdec]
  obtain ⟨_, _, _, _, _, hsum⟩ := hwf
  have hm : 0 < A.prior.length := by
    rcases hp : A.prior with _ | ⟨a, l⟩
    · rw [hp] at hsum; simp at hsum
    · simp
  have hlen := encL_len A
  have hn : nOf (encL A) = n := by
    unfold nOf
    rw [show (encL A).getD 0 0 = n from rfl, hlen]
    apply Nat.min_eq_left; nlinarith
  have hk : kOf (encL A) = A.bids.card := by
    unfold kOf
    rw [show (encL A).getD 1 0 = A.bids.card from rfl, hlen]
    apply Nat.min_eq_left; omega
  have hmO : mOf (encL A) = A.prior.length := by
    unfold mOf
    rw [show (encL A).getD 2 0 = A.prior.length from rfl, hlen]
    apply Nat.min_eq_left; nlinarith
  have hbid : ∀ a (ha : a < (A.bids.sort (· ≤ ·)).length),
      bidAt (encL A) a = (A.bids.sort (· ≤ ·))[a] := by
    intro a ha
    rw [Finset.length_sort] at ha
    unfold bidAt
    rw [encL_eq, ratAt_append_left _ _ _ (by rw [encHead_len]; omega), encHead,
      show 3 + 2 * a = [n, A.bids.card, A.prior.length].length + (a * 2 + 0) by simp; ring,
      ratAt_append_right, ratAt_flatMap_const ratCode 2 _ (fun _ _ => rfl) a 0
        (by rw [Finset.length_sort]; exact ha) (by norm_num), ratAt_ratCode]
  have hval : ∀ d (hd : d < A.prior.length) (i : ℕ) (hi : i < n),
      valAt (encL A) d i = A.prior[d].value ⟨i, hi⟩ := by
    intro d hd i hi
    unfold valAt
    rw [hk, hn, encL_eq,
      show 3 + 2 * A.bids.card + d * (2 * n + 2) + 2 * i =
        (encHead A).length + (d * (2 * n + 2) + (i * 2 + 0)) by rw [encHead_len]; ring,
      ratAt_append_right, ratAt_flatMap_const _ _ _ (fun d _ => encG_len n d) d _ hd (by omega),
      encG, ratAt_append_left _ _ _ (by rw [encQ_len]; omega), encQ,
      ratAt_flatMap_const _ 2 _ (fun _ _ => rfl) i 0 (by simpa using hi) (by norm_num),
      ratAt_ratCode]
    simp
  have hmass : ∀ d (hd : d < A.prior.length), massAt (encL A) d = A.prior[d].mass := by
    intro d hd
    unfold massAt
    rw [hk, hn, encL_eq,
      show 3 + 2 * A.bids.card + d * (2 * n + 2) + 2 * n =
        (encHead A).length + (d * (2 * n + 2) + 2 * n) by rw [encHead_len]; ring,
      ratAt_append_right, ratAt_flatMap_const _ _ _ (fun d _ => encG_len n d) d _ hd (by omega),
      encG, show 2 * n = (encQ n A.prior[d]).length + 0 by rw [encQ_len]; rfl,
      ratAt_append_right, ratAt_ratCode]
  refine ⟨hn, hk, hmO, ?_, ?_, ?_⟩
  · rw [hk, ordered_map_val]
    apply List.ext_getElem (by simp)
    intro a h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact hbid a h2
  · intro d i
    exact ⟨by rw [hval d.val d.isLt i.val i.isLt]; rfl, hmass d.val d.isLt⟩
  · have htyp : ∀ i : Fin n, (ordered (A.types i)).map (fun v => (i.val, v.val)) =
        (typesL (encL A) i.val).map (fun v => (i.val, v)) := by
      intro i
      rw [show (fun v : {q // q ∈ A.types i} => (i.val, v.val)) =
          (fun v => (i.val, v)) ∘ Subtype.val from rfl, ← List.map_map, ordered_map_val]
      congr 1
      unfold typesL
      rw [hmO, mergeSort_dedup_eq]
      unfold DFPA.types
      congr 2
      apply List.ext_getElem (by simp)
      intro d h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [hval d (by simpa using h1) i.val i.isLt]
    unfold clonesL clonesA
    rw [hn]
    simp only [htyp]
    rw [← map_val_finRange, List.flatMap_map]
end CorrelatedAuctionComplexity.Main.MemL.BRB
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL
theorem solution (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) :
    nOf (nsOf s) = n ∧ kOf (nsOf s) = A.bids.card ∧ mOf (nsOf s) = A.prior.length ∧
    (List.range (kOf (nsOf s))).map (bidAt (nsOf s)) = (ordered A.bids).map Subtype.val ∧
    (∀ (d : Fin A.prior.length) (i : Fin n),
      valAt (nsOf s) d.val i.val = A.prior[d].value i ∧ massAt (nsOf s) d.val = A.prior[d].mass) ∧
    clonesL (nsOf s) = clonesA A :=
  CorrelatedAuctionComplexity.Main.MemL.BRB.bridge s n A hdec hwf
