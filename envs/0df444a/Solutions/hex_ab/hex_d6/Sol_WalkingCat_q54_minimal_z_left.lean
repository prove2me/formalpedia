-- Prove2me | solution 1 for WalkingCat.q54_minimal_z_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:29:27.294551+00:00
-- url     : https://prove2.me/submissions/a7a6219c-2451-4f50-ade0-3f4079d74529

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkCertificate

inductive Tree where
  | z
  | d (checks : List Nat)
  | p (check : Nat) (steps : List Tree)

def eligible (row : Nat → List Nat) (blocked k : Nat) : List Nat :=
  (row k).filter (fun q => !(blocked.testBit q))

def availableMask (mask banned : Nat) : Nat := mask ^^^ (mask &&& banned)

def checkDisjoint (masks : Nat → Nat) (blocked : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | used, r :: rs =>
    let remain := availableMask (masks r) blocked
    (used &&& remain) == 0 && checkDisjoint masks blocked (used ||| remain) rs

def checkBranches {α : Type} (test : Nat → Nat → α → Bool) :
    List Nat → List α → Nat → Bool
  | [], [], _ => true
  | q :: qs, c :: cs, blocked =>
    let banned := blocked ||| (1 <<< q)
    test q banned c && checkBranches test qs cs banned
  | _, _, _ => false

def check (rows : Nat → List Nat) (masks syndrome logical : Nat → Nat) :
    Nat → Nat → Nat → Nat → Tree → Bool
  | 0, s, l, _, _ => s != 0 || l == 0
  | fuel+1, s, l, blocked, t =>
    match t with
    | .z => s == 0 && l == 0
    | .d rs =>
      decide (fuel + 1 < rs.length) &&
        rs.all (fun r => s.testBit r) &&
        checkDisjoint masks blocked 0 rs
    | .p r ts =>
      s.testBit r && checkBranches
        (fun q banned c => check rows masks syndrome logical fuel
          (s ^^^ syndrome q) (l ^^^ logical q) banned c)
        (eligible rows blocked r) ts blocked

end WalkCertificate

namespace WalkCertificate

local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

def foldBits (f : Nat → Nat) (s : Finset Nat) : Nat := s.fold Nat.xor 0 f

@[simp] theorem foldBits_empty (f : Nat → Nat) : foldBits f ∅ = 0 := rfl

theorem foldBits_insert {f : Nat → Nat} {s : Finset Nat} {q : Nat} (h : q ∉ s) :
    foldBits f (insert q s) = foldBits f s ^^^ f q := by
  rw [foldBits, Finset.fold_insert h, Nat.xor_comm]
  rfl

theorem foldBits_split {f : Nat → Nat} {u t : Finset Nat} (h : u ⊆ t) :
    foldBits f u ^^^ foldBits f (t \ u) = foldBits f t := by
  have hd : Disjoint u (t \ u) := Finset.disjoint_sdiff
  have he : u.disjUnion (t \ u) hd = t := by
    ext i
    simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun k => k.elim (fun hi => h hi) And.left,
      fun ht => if hu : i ∈ u then Or.inl hu else Or.inr ⟨ht, hu⟩⟩
  have hf := @Finset.fold_disjUnion Nat Nat Nat.xor _ _ f u (t \ u) 0 0 hd
  rw [he] at hf
  simpa [foldBits, show Nat.xor 0 0 = 0 by rfl] using hf.symm

theorem bitZeroOfAll {f : Nat → Nat} {s : Finset Nat} {r : Nat}
    (h : ∀ q ∈ s, (f q).testBit r = false) : (foldBits f s).testBit r = false := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [foldBits_insert ha, Nat.testBit_xor,
      h a (Finset.mem_insert_self _ _),
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
    rfl

theorem oddHit {rows : Nat → List Nat} {syn : Nat → Nat} {u t : Finset Nat} {r b : Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hu : u ⊆ t) (hp : (foldBits syn u).testBit r = true) (hs : foldBits syn t = 0)
    (hb : ∀ q ∈ t \ u, b.testBit q = false) :
    ∃ q ∈ eligible rows b r, q ∈ t \ u := by
  by_contra h
  push_neg at h
  have hn : ∀ q ∈ t \ u, (syn q).testBit r = false := by
    intro q hq
    cases hbit : (syn q).testBit r
    · rfl
    · have hr : q ∈ rows r := (hm q (Finset.mem_sdiff.mp hq).1 r).mpr hbit
      have hh : q ∈ eligible rows b r := by simp [eligible, hr, hb q hq]
      exact (h q hh hq).elim
  have he := congrArg (fun x => Nat.testBit x r) (foldBits_split (f := syn) hu)
  rw [Nat.testBit_xor, hp, bitZeroOfAll hn, hs] at he
  simp at he

theorem mem_available {row : List Nat} {m b q : Nat}
    (hm : (m.testBit q = true) ↔ q ∈ row) :
    (availableMask m b).testBit q = true ↔ q ∈ row.filter (fun j => !(b.testBit j)) := by
  rw [availableMask, Nat.testBit_xor, Nat.testBit_and, List.mem_filter, ← hm]
  cases m.testBit q <;> cases b.testBit q <;> decide

theorem packedAvoid {masks : Nat → Nat} {blocked used q : Nat} {rs : List Nat}
    (h : checkDisjoint masks blocked used rs = true)
    (hq : used.testBit q = true) :
    ∀ r ∈ rs, (availableMask (masks r) blocked).testBit q = false := by
  induction rs generalizing used with
  | nil => simp
  | cons r rs ih =>
    have hh : (used &&& availableMask (masks r) blocked) = 0 ∧
      checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      simpa only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have h0 := congrArg (fun n => Nat.testBit n q) hh.1
      simpa [Nat.testBit_and, hq] using h0
    · exact ih hh.2 (by simp [Nat.testBit_or, hq]) v hv

theorem countGroups {R : Finset Nat} {rows : Nat → List Nat} {masks : Nat → Nat}
    {blocked used : Nat} {rs : List Nat}
    (hm : ∀ q ∈ R, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hc : checkDisjoint masks blocked used rs = true)
    (h : ∀ r ∈ rs, ∃ q ∈ eligible rows blocked r, q ∈ R) : rs.length ≤ R.card := by
  induction rs generalizing R used with
  | nil => simp
  | cons r rs ih =>
    have hc' : checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      exact (by simpa only [checkDisjoint, Bool.and_eq_true] using hc : _ ∧ _).2
    obtain ⟨q, hq, hRq⟩ := h r List.mem_cons_self
    have hbit : (used ||| availableMask (masks r) blocked).testBit q = true := by
      rw [Nat.testBit_or, (mem_available (hm q hRq r)).mpr hq]
      simp
    have hp : ∀ l ∈ rs, ∃ j ∈ eligible rows blocked l, j ∈ R.erase q := by
      intro l hl
      obtain ⟨j, hj, hRj⟩ := h l (List.mem_cons_of_mem _ hl)
      refine ⟨j, hj, Finset.mem_erase.mpr ⟨?_, hRj⟩⟩
      rintro rfl
      have no := packedAvoid hc' hbit l hl
      rw [(mem_available (hm j hRj l)).mpr hj] at no
      contradiction
    have hB := ih (fun j hj => hm j (Finset.mem_of_mem_erase hj)) hc' hp
    have hN := Finset.card_erase_lt_of_mem hRq
    simp only [List.length_cons]
    omega

theorem branchesSound {α : Type} {test : Nat → Nat → α → Bool}
    {qs : List Nat} {cs : List α} {b : Nat} {R : Finset Nat}
    (hc : checkBranches test qs cs b = true)
    (hR : ∀ j ∈ R, b.testBit j = false)
    (hex : ∃ j ∈ qs, j ∈ R) :
    ∃ q ∈ R, ∃ c b', test q b' c = true ∧
      (∀ j ∈ R.erase q, b'.testBit j = false) := by
  induction qs generalizing cs b with
  | nil => simp at hex
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkBranches] at hc
    | cons c cs =>
      simp only [checkBranches, Bool.and_eq_true] at hc
      have hb' (j : Nat) (hj : j ∈ R) (hne : j ≠ q) :
          (b ||| (1 <<< q)).testBit j = false := by
        rw [Nat.testBit_or, hR j hj, Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [Ne.symm hne]
      by_cases hq : q ∈ R
      · refine ⟨q, hq, c, b ||| (1 <<< q), hc.1, ?_⟩
        intro j hj
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
        exact hb' j hm hn
      · apply ih hc.2 (fun j hj => hb' j hj (fun e => hq (e ▸ hj)))
        obtain ⟨j, hj, hjR⟩ := hex
        exact ⟨j, (List.mem_cons.mp hj).resolve_left (fun e => hq (e ▸ hjR)), hjR⟩

def IsBad (syn log : Nat → Nat) (S : Finset Nat) :=
  foldBits syn S = 0 ∧ foldBits log S ≠ 0

theorem checkSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t)
    (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    (fuel : Nat) :
    ∀ (u : Finset Nat) (b : Nat) (tree : Tree),
      u ⊆ t → u.Nonempty → (t \ u).card ≤ fuel →
      (∀ q ∈ t \ u, b.testBit q = false) →
      check rows masks syn log fuel (foldBits syn u) (foldBits log u) b tree = false := by
  have noZero (u : Finset Nat) (hu : u ⊆ t) (hne : u.Nonempty) :
      foldBits syn u = 0 → foldBits log u = 0 → False := by
    intro hs hl
    obtain ⟨q, hq⟩ := hne
    have hlt : (t \ u) ⊂ t := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro eq
      have hh : q ∈ t \ u := by rw [eq]; exact hu hq
      exact (Finset.mem_sdiff.mp hh).2 hq
    apply hmin (t \ u) hlt
    obtain ⟨hbs, hbl⟩ := hbad
    have eS := foldBits_split (f := syn) hu
    have eL := foldBits_split (f := log) hu
    rw [hs, Nat.zero_xor, hbs] at eS
    rw [hl, Nat.zero_xor] at eL
    exact ⟨eS, eL ▸ hbl⟩
  induction fuel with
  | zero =>
    intro u b tree hu hne hcard hb
    have he : u = t := by
      apply Finset.eq_of_subset_of_card_le hu
      have hh := Finset.card_sdiff_add_card_eq_card hu
      omega
    subst u
    simp [check, hbad.1, hbad.2]
  | succ fuel ih =>
    intro u b tree hu hne hcard hb
    apply Bool.eq_false_iff.mpr
    intro hc
    cases tree with
    | z =>
      simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
      exact noZero u hu hne hc.1 hc.2
    | d rs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hB := countGroups (R := t \ u) (rows := rows)
        (fun q hq => hmasks q (Finset.mem_sdiff.mp hq).1) hc.2 fun r hr =>
          oddHit hm hu ((List.all_eq_true.mp hc.1.2) r hr) hbad.1 hb
      omega
    | p r cs =>
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨q, hq, c, b', hcheck, hb'⟩ := branchesSound hc.2 hb (oddHit hm hu hc.1 hbad.1 hb)
      have hq' := Finset.mem_sdiff.mp hq
      have hsubset : insert q u ⊆ t := Finset.insert_subset hq'.1 hu
      have hrest : t \ insert q u = (t \ u).erase q := by
        ext j
        simp [Finset.mem_sdiff, Finset.mem_erase, and_assoc, and_left_comm]
      have hcd : (t \ insert q u).card ≤ fuel := by
        rw [hrest, Finset.card_erase_of_mem hq]
        omega
      have hf := ih (insert q u) b' c hsubset (Finset.insert_nonempty _ _) hcd (hrest ▸ hb')
      rw [foldBits_insert hq'.2, foldBits_insert hq'.2, hcheck] at hf
      contradiction

end WalkCertificate

namespace WalkCertificate

theorem checkRootSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t) (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    {q fuel : Nat} (hq : q ∈ t) (hcard : t.card ≤ fuel + 1) (tree : Tree)
    (hcheck : check rows masks syn log fuel (syn q) (log q) (1 <<< q) tree = true) : False := by
  have hsub : ({q} : Finset Nat) ⊆ t := Finset.singleton_subset_iff.mpr hq
  have hc : (t \ {q}).card ≤ fuel := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    omega
  have hb (j : Nat) (hj : j ∈ t \ {q}) : (1 <<< q).testBit j = false := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    have hn : j ≠ q := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [Ne.symm hn]
  have hf := checkSound hm hmasks hbad hmin fuel {q} (1 <<< q) tree
    hsub (Finset.singleton_nonempty _) hc hb
  have hSyn : foldBits syn {q} = syn q := by
    change Nat.xor (syn q) 0 = syn q
    exact Nat.xor_zero _
  have hLog : foldBits log {q} = log q := by
    change Nat.xor (log q) 0 = log q
    exact Nat.xor_zero _
  rw [hSyn, hLog] at hf
  rw [hcheck] at hf
  contradiction

end WalkCertificate

namespace WalkCertificate

def pickParity (picks : List Nat) (v : Nat) : Bool :=
  picks.foldr (fun j u => v.testBit j ^^ u) false

@[simp] theorem pickParity_zero (p : List Nat) : pickParity p 0 = false := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change (Nat.testBit 0 r ^^ pickParity rs 0) = false
    simp [ih]

theorem pickParity_xor (p : List Nat) (a b : Nat) :
    pickParity p (a ^^^ b) = (pickParity p a ^^ pickParity p b) := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change ((a ^^^ b).testBit r ^^ pickParity rs (a ^^^ b)) =
      ((a.testBit r ^^ pickParity rs a) ^^ (b.testBit r ^^ pickParity rs b))
    rw [Nat.testBit_xor, ih]
    cases a.testBit r <;> cases b.testBit r <;>
      cases pickParity rs a <;> cases pickParity rs b <;> rfl

theorem parityTransfer {q f : Nat → Nat} {U : Finset Nat} {r : Nat} {p : List Nat}
    (he : ∀ i ∈ U, (f i).testBit r = pickParity p (q i)) :
    (foldBits f U).testBit r = pickParity p (foldBits q U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [foldBits_insert hi, foldBits_insert hi, Nat.testBit_xor, pickParity_xor,
      he i (Finset.mem_insert_self _ _), ih (fun j hj => he j (Finset.mem_insert_of_mem hj))]

theorem zeroEquivalent {n c : Nat} (base full : Nat → Nat) (picks : Nat → List Nat)
    (bound : ∀ q : Fin n, base q.val < 2 ^ c)
    (lookup : ∀ q : Fin n, ∀ r, (full q.val).testBit r = pickParity (picks r) (base q.val))
    (hprefix : ∀ r : Fin c, picks r.val = [r.val])
    (U : Finset Nat) (hu : ∀ q ∈ U, q < n) :
    foldBits full U = 0 ↔ foldBits base U = 0 := by
  have hh (r : Nat) := parityTransfer (q := base) (f := full) (U := U) (r := r) (p := picks r)
    fun j h => lookup ⟨j, hu j h⟩ r
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < c
    · have h' := hh r
      rw [h, show picks r = [r] from hprefix ⟨r, hr⟩] at h'
      simpa [pickParity] using h'.symm
    · simp only [Nat.zero_testBit]
      exact bitZeroOfAll (fun q hq => Nat.testBit_lt_two_pow
        ((bound ⟨q, hu q hq⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [hh r, h, pickParity_zero]
    simp

end WalkCertificate

namespace WalkCertificate

def gatherBits (is : List Nat) (f : Nat → Bool) : Nat :=
  is.foldr (fun q a => if f q then (1 <<< q) ||| a else a) 0

theorem gatherBits_test {is : List Nat} {f : Nat → Bool} {i : Nat} :
    (gatherBits is f).testBit i = true ↔ i ∈ is ∧ f i = true := by
  induction is with
  | nil => simp [gatherBits]
  | cons j js ih =>
    change (if f j then (1 <<< j) ||| gatherBits js f else gatherBits js f).testBit i = true ↔ _
    by_cases hj : i = j
    · subst j
      cases h : f i
      · simp [h, ih]
      · simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · have hh : (1 <<< j).testBit i = false := by
        simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, Ne.symm hj]
      cases h : f j <;> simp [h, Nat.testBit_or, hh, ih, hj]

end WalkCertificate

namespace BBCode

open Matrix

private def negGrp (l m : ℕ) : Grp l m ≃ Grp l m where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private def dualQubit (l m : ℕ) : Qubit l m ≃ Qubit l m :=
  (Equiv.sumCongr (negGrp l m) (negGrp l m)).trans (Equiv.sumComm _ _)

private theorem dualQubit_involutive {l m : ℕ} : Function.Involutive (dualQubit l m) := by
  intro q
  rcases q with x | x <;> simp [dualQubit, negGrp]

private theorem hz_from_hx {l m : ℕ} (A B : Poly l m) :
    (HX A B).submatrix (negGrp l m) (dualQubit l m) = HZ A B := by
  ext g q
  rcases q with x | x <;>
    simp [HX, HZ, circulant, Matrix.submatrix, dualQubit, negGrp, sub_eq_add_neg, add_comm]

private theorem hx_from_hz {l m : ℕ} (A B : Poly l m) :
    (HZ A B).submatrix (negGrp l m) (dualQubit l m) = HX A B := by
  rw [← hz_from_hx A B]
  ext g q
  simp only [Matrix.submatrix_apply, (dualQubit_involutive q)]
  change HX A B (-(-g)) q = HX A B g q
  rw [neg_neg]

private theorem ker_equiv {R R' C C' : Type} [Fintype C] [Fintype C'] (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) (v : C → ZMod 2) :
    (M.submatrix er ec) *ᵥ (v ∘ ec) = (M *ᵥ v) ∘ er := by
  funext i
  exact ec.sum_comp (fun j => M (er i) j * v j)

private theorem rows_equiv {R R' C C' : Type} (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) :
    rowSpace (M.submatrix er ec) =
      (rowSpace M).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ec).toLinearMap := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M (er i), ⟨er i, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    refine ⟨er.symm i, ?_⟩
    funext j
    change M (er (er.symm i)) (ec j) = M i (ec j)
    rw [er.apply_symm_apply]

private theorem dual_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsXLogical A B v) :
    IsZLogical A B (v ∘ dualQubit l m) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_from_hz A B, ker_equiv, hker]
    rfl
  · rw [← hz_from_hx A B, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (dualQubit l m)).injective he
    exact he' ▸ hw

private theorem weight_equiv {C C' : Type} [Fintype C] [Fintype C'] (ec : C' ≃ C) (v : C → ZMod 2) :
    weight (v ∘ ec) = weight v := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact ec.sum_comp (fun x => if v x ≠ 0 then 1 else 0)

end BBCode

namespace BBCode

open Matrix

private def shiftEquiv {G : Type} [AddGroup G] (g : G) : G ≃ G where
  toFun x := x + g
  invFun x := x - g
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

private def shiftQubit {l m : ℕ} (g : Grp l m) : Qubit l m ≃ Qubit l m :=
  Equiv.sumCongr (shiftEquiv g) (shiftEquiv g)

private theorem hx_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HX A B).submatrix (shiftEquiv g) (shiftQubit g) = HX A B := by
  ext i q
  rcases q with a | b <;>
    simp [HX, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem hz_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HZ A B).submatrix (shiftEquiv g) (shiftQubit g) = HZ A B := by
  ext i q
  rcases q with a | b <;>
    simp [HZ, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem shift_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) (g : Grp l m) :
    IsZLogical A B (v ∘ shiftQubit g) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_shift A B g, ker_equiv, hker]
    rfl
  · rw [← hz_shift A B g, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (shiftQubit g)).injective he
    exact he' ▸ hw

private theorem anchored {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) :
    ∃ w, IsZLogical A B w ∧ weight w = weight v ∧
      (w (Sum.inl 0) ≠ 0 ∨ w (Sum.inr 0) ≠ 0) := by
  classical
  have hn : v ≠ 0 := fun h => hv.2 (h ▸ Submodule.zero_mem _)
  obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  rcases q with a | b
  · refine ⟨v ∘ shiftQubit a, shift_logical A B v hv a, weight_equiv _ _, Or.inl ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq
  · refine ⟨v ∘ shiftQubit b, shift_logical A B v hv b, weight_equiv _ _, Or.inr ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq

end BBCode

namespace BBCode
open Matrix

private def grpIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m) ≃ Grp l m :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (ZMod.finEquiv l).toEquiv (ZMod.finEquiv m).toEquiv)

private def qubitIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m+l*m) ≃ Qubit l m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (grpIndex l m) (grpIndex l m))

private def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

private theorem bitZ_eq_zero (b : Bool) : bitZ b = 0 ↔ ¬ b := by cases b <;> decide

private theorem nonzero_bitZ (b : Bool) : bitZ b ≠ 0 ↔ b = true := by cases b <;> decide

private def packBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i ≠ 0)))).cast List.length_ofFn

private theorem get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    (packBits f).getLsbD i = decide (f i ≠ 0) := by
  unfold packBits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]

private theorem bitZ_get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    bitZ ((packBits f).getLsbD i) = f i := by
  rw [get_pack]
  have hz : ∀ x : ZMod 2, bitZ (decide (x ≠ 0)) = x := by decide
  exact hz _

private theorem cpop_sum {n k : ℕ} (b : BitVec n) :
    b.cpopNatRec k 0 = ∑ i : Fin k, (b.getLsbD i).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih, Fin.sum_univ_castSucc]
    simp [Nat.add_comm]

private theorem cpop_weight {n : ℕ} (v : Fin n → ZMod 2) :
    (packBits v).cpop.toNat = weight v := by
  rw [BitVec.toNat_cpop, cpop_sum]
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, get_pack]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v i ≠ 0 <;> simp [h]

private def parity {n : ℕ} (b : BitVec n) (s : List (Fin n)) : Bool :=
  s.foldr (fun i acc => b.getLsbD i ^^ acc) false

private def maskRow {n : ℕ} (s : List (Fin n)) (j : Fin n) : ZMod 2 :=
  (s.map (fun i => if j = i then (1 : ZMod 2) else 0)).sum

private theorem dot_mask {n : ℕ} (s : List (Fin n)) (v : Fin n → ZMod 2) :
    maskRow s ⬝ᵥ v = bitZ (parity (packBits v) s) := by
  induction s with
  | nil => simp [maskRow, parity, bitZ, dotProduct]
  | cons i rest ih =>
    have hs : maskRow (i :: rest) = (fun j => if j = i then 1 else 0) + maskRow rest := rfl
    rw [hs, add_dotProduct, ih]
    have hi : (fun j => if j = i then 1 else 0) ⬝ᵥ v = v i := by
      simp [dotProduct, ite_mul]
    rw [hi]
    change v i + bitZ (parity (packBits v) rest) =
      bitZ ((packBits v).getLsbD i ^^ parity (packBits v) rest)
    rw [bitZ_xor, bitZ_get_pack]

end BBCode

namespace BBCode

open Matrix Module

private def matrixEntriesDecidable {r c : Type} [Fintype r] [Fintype c]
    (A B : Matrix r c (ZMod 2)) : Decidable (∀ i j, A i j = B i j) :=
  @Fintype.decidableForallFintype r _
    (fun i => @Fintype.decidableForallFintype c _
      (fun j => let d : DecidableEq (ZMod 2) := inferInstance; d (A i j) (B i j)) _) _

private theorem matrixByEntries {r c : Type} [Fintype r] [Fintype c]
    {A B : Matrix r c (ZMod 2)}
    (h : @decide _ (matrixEntriesDecidable A B) = true) : A = B :=
  Matrix.ext (@of_decide_eq_true _ (matrixEntriesDecidable A B) h)

private theorem rankCertificate {r c : Type} [Fintype r] [Fintype c] {k : ℕ}
    (M : Matrix r c (ZMod 2)) (s : Fin k → r) (t : Fin k → c)
    (I : Matrix (Fin k) (Fin k) (ZMod 2)) (U : Matrix r (Fin k) (ZMod 2))
    (hinv : M.submatrix s t * I = 1) (hfac : U * M.submatrix s id = M) :
    M.rank = k := by
  apply le_antisymm
  · calc
      M.rank = (U * M.submatrix s id).rank := congrArg Matrix.rank hfac.symm
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := by simpa only [Fintype.card_fin] using U.rank_le_card_width
  · calc
      k = (M.submatrix s t * I).rank := by rw [hinv, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (M.submatrix s t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := M.rank_submatrix_le _ _

private theorem rowEqualsKernel {r s c : Type} [Fintype r] [Fintype s] [Fintype c]
    (H : Matrix r c (ZMod 2)) (M : Matrix s c (ZMod 2))
    (ho : M * Hᵀ = 0) (hr : M.rank + H.rank = Fintype.card c) :
    rowSpace H = LinearMap.ker M.mulVecLin := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change Submodule.span (ZMod 2) (Set.range (Matrix.row H)) = _
  rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ho, Matrix.mulVecLin_zero]
  · change _ ≤ Hᵀ.rank
    rw [Matrix.rank_transpose]
    omega

private def binaryRow {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 2 :=
  bitZ (m.testBit i)

end BBCode

namespace BBCode

open Matrix

private theorem indexZ {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (v : Qubit l m → ZMod 2) :
    let e := qubitIndex l m
    let f := grpIndex l m
    IsZLogical A B v ↔
      (HX A B).submatrix f e *ᵥ (v ∘ e) = 0 ∧
      (v ∘ e) ∉ rowSpace ((HZ A B).submatrix f e) := by
  dsimp only
  rw [IsZLogical, ker_equiv, rows_equiv]
  constructor
  · rintro ⟨hker, hrow⟩
    refine ⟨by rw [hker]; rfl, ?_⟩
    rintro ⟨w, hw, he⟩
    apply hrow
    have hv : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (qubitIndex l m)).injective he
    exact hv ▸ hw
  · rintro ⟨hker, hrow⟩
    refine ⟨?_, fun hv => hrow ⟨v, hv, rfl⟩⟩
    funext j
    obtain ⟨i, rfl⟩ := (grpIndex l m).surjective j
    exact congrFun hker i

set_option maxHeartbeats 2000000 in
private theorem distanceCertificate {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (n k d x : ℕ)
    (hn : n = 2 * (l * m)) (hk : x + x + k = 2 * (l * m))
    (e0 : qubitIndex l m ⟨0, by have := NeZero.ne (l*m); omega⟩ = Sum.inl 0)
    (e1 : qubitIndex l m ⟨l*m, by have := NeZero.ne (l*m); omega⟩ = Sum.inr 0)
    (checks : Fin (l*m) → List (Fin (l*m+l*m))) {s : ℕ}
    (logs : Fin s → List (Fin (l*m+l*m)))
    (hrX : ((HX A B).submatrix (grpIndex l m) (qubitIndex l m)).rank = x)
    (hX : (HX A B).submatrix (grpIndex l m) (qubitIndex l m) = fun i => maskRow (checks i))
    (horth : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
      ((HZ A B).submatrix (grpIndex l m) (qubitIndex l m))ᵀ = 0)
    (hrC : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i)) :
        Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2)).rank + x = l*m+l*m)
    (lower : ∀ w : Fin (l*m+l*m) → ZMod 2,
      (w ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
        w ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0) →
      weight w < d →
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) →
      (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) →
      (∀ v, weight v < weight w →
        (∀ i, maskRow (checks i) ⬝ᵥ v = 0) → ¬ (∃ j, maskRow (logs j) ⬝ᵥ v ≠ 0)) →
      False)
    (upper : ∃ w : Fin (l*m+l*m) → ZMod 2,
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) ∧ weight w = d) :
    WalkingCat.HasParameters A B n k d := by
  let e := qubitIndex l m
  let f := grpIndex l m
  let X := (HX A B).submatrix f e
  let Z := (HZ A B).submatrix f e
  let M : Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrHX : (HX A B).rank = x := by simpa only [Matrix.rank_submatrix] using hrX
  have hrHZ : (HZ A B).rank = x := by
    rw [← hz_from_hx A B, Matrix.rank_submatrix, hrHX]
  have hrZ : Z.rank = x := by simpa [Z] using hrHZ
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M horth
    rw [hrZ, Fintype.card_fin]
    exact hrC
  have characterize (w : Fin (l*m+l*m) → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      change _ at hX
      rw [show X = _ from hX]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  have ofIndexed (z : Fin (l*m+l*m) → ZMod 2)
      (hz : (∀ i, maskRow (checks i) ⬝ᵥ z = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ z ≠ 0)) :
      IsZLogical A B (z ∘ e.symm) := by
    apply (indexZ A B _).mpr
    have he : (z ∘ e.symm) ∘ e = z := funext fun i => congrArg z (e.symm_apply_apply i)
    change X *ᵥ ((z ∘ e.symm) ∘ e) = 0 ∧ ((z ∘ e.symm) ∘ e) ∉ rowSpace Z
    rw [he]
    exact (characterize z).mpr hz
  have hdist : ∀ v, IsZLogical A B v → d ≤ weight v := by
    have aux : ∀ N : ℕ, ∀ v, weight v = N → IsZLogical A B v → d ≤ N := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro v hvn hv
        obtain ⟨w, hw, hweight, hanchor⟩ := anchored A B v hv
        let z := w ∘ e
        have hzW : weight z = N := (weight_equiv e w).trans (hweight.trans hvn)
        obtain ⟨hc, hj⟩ := (characterize z).mp ((indexZ A B w).mp hw)
        by_contra! hlt
        have ha : z ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
            z ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0 := by
          change w (e ⟨0, by have := NeZero.ne (l*m); omega⟩) ≠ 0 ∨
            w (e ⟨l*m, by have := NeZero.ne (l*m); omega⟩) ≠ 0
          rw [show e ⟨0, _⟩ = _ from e0, show e ⟨l*m, _⟩ = _ from e1]
          exact hanchor
        apply lower z ha (hzW ▸ hlt) hc hj
        intro z' hz' hzc hzl
        have hweight' := weight_equiv e.symm z'
        exact (not_lt_of_ge (ih _ (by omega) _ rfl (ofIndexed z' ⟨hzc, hzl⟩))) (by omega)
    intro v hv
    exact aux _ v rfl hv
  refine ⟨hn, by unfold NumLogical; rw [hrHX, hrHZ]; exact hk, ?_, ?_⟩
  · obtain ⟨w, hs⟩ := upper
    let v := w ∘ e.symm
    have he : v ∘ e = w := funext fun i => congrArg w (e.symm_apply_apply i)
    refine ⟨v, Or.inr ((indexZ A B v).mpr ?_), ?_⟩
    · change X *ᵥ (v ∘ e) = 0 ∧ (v ∘ e) ∉ rowSpace Z
      rw [he]
      exact (characterize w).mpr ⟨hs.1, hs.2.1⟩
    · exact (weight_equiv e.symm w).trans hs.2.2
  · intro v hv
    rcases hv with h | h
    · simpa only [weight_equiv] using hdist _ (dual_logical A B v h)
    · exact hdist v h

end BBCode

namespace BBCode
open Matrix

private def mulRowBits : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    mulRowBits n a (fun i => b i.castSucc) ^^^ (if a.testBit n then b (Fin.last n) else 0)

private theorem binaryRow_xor {n : ℕ} (a b : ℕ) (i : Fin n) :
    binaryRow (a ^^^ b) i = binaryRow a i + binaryRow b i := by
  simp only [binaryRow, Nat.testBit_xor, bitZ_xor]

private theorem binary_mulRow {k n : ℕ} (a : ℕ) (b : Fin k → ℕ) (j : Fin n) :
    binaryRow (mulRowBits k a b) j = ∑ i, binaryRow a i * binaryRow (b i) j := by
  induction k with
  | zero => simp [mulRowBits, binaryRow, bitZ]
  | succ k ih =>
    rw [mulRowBits, binaryRow_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    change binaryRow (if a.testBit k then b (Fin.last k) else 0) j =
      bitZ (a.testBit k) * binaryRow (b (Fin.last k)) j
    cases a.testBit k <;> simp [binaryRow, bitZ]

private def binaryMatrix {r c : ℕ} (data : Fin r → ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  fun i => binaryRow (data i)

private theorem mulBinaryMatrix {r k c : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (out : Fin r → ℕ)
    (h : @decide _ (@Fintype.decidableForallFintype (Fin r)
      (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) = true) :
    binaryMatrix (c := k) a * binaryMatrix (c := c) b = binaryMatrix out := by
  have ho := @of_decide_eq_true _ (@Fintype.decidableForallFintype (Fin r)
    (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) h
  ext i j
  change (∑ i', binaryRow (a i) i' * binaryRow (b i') j) = binaryRow (out i) j
  rw [← binary_mulRow, ho]

end BBCode

namespace BBCode
open Matrix WalkCertificate

private def valSupport {n : ℕ} (v : Fin n → ZMod 2) : Finset Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).map Fin.valEmbedding

private theorem mem_valSupport {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i.val ∈ valSupport v ↔ v i ≠ 0 := by
  simp [valSupport, Finset.mem_map, Fin.valEmbedding]

private theorem mem_valSupport_lt {n : ℕ} {v : Fin n → ZMod 2} {q : Nat}
    (h : q ∈ valSupport v) : q < n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
  exact i.isLt

private theorem valSupport_card {n : ℕ} (v : Fin n → ZMod 2) :
    (valSupport v).card = weight v := by
  simp [valSupport, weight]

private def indicator {n : ℕ} (s : Finset Nat) (i : Fin n) : ZMod 2 :=
  if i.val ∈ s then 1 else 0

private theorem valSupport_indicator {n : ℕ} (s : Finset Nat) (h : ∀ q ∈ s, q < n) :
    valSupport (indicator (n := n) s) = s := by
  ext q
  constructor
  · intro hq
    let i : Fin n := ⟨q, mem_valSupport_lt hq⟩
    have h1 := (mem_valSupport (indicator s) i).mp hq
    simpa [indicator, i] using h1
  · intro hq
    let i : Fin n := ⟨q, h q hq⟩
    exact (mem_valSupport (indicator s) i).mpr (by simp [indicator, i, hq])

private theorem bitZ_foldBits (col : Nat → Nat) (S : Finset Nat) (r : Nat) :
    bitZ ((foldBits col S).testBit r) = ∑ q ∈ S, bitZ ((col q).testBit r) := by
  induction S using Finset.induction_on with
  | empty => simp [bitZ]
  | insert q S hq ih =>
    rw [foldBits_insert hq, Nat.testBit_xor, bitZ_xor, ih, Finset.sum_insert hq, add_comm]

private theorem bitZ_col_dot {n : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat) (r : Nat)
    (c : Fin n → ZMod 2) (hc : ∀ i : Fin n, c i = bitZ ((col i.val).testBit r)) :
    bitZ ((foldBits col (valSupport v)).testBit r) = c ⬝ᵥ v := by
  rw [bitZ_foldBits, valSupport, Finset.sum_map, Finset.sum_filter, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (if v i ≠ 0 then bitZ ((col i.val).testBit r) else 0) = c i * v i
  have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hv (v i) with h | h <;> simp [h, hc i]

private theorem foldZero_iff {n k : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat)
    (c : Fin k → Fin n → ZMod 2) (hc : ∀ r : Fin k, ∀ i : Fin n,
      c r i = bitZ ((col i.val).testBit r.val))
    (hbound : ∀ i : Fin n, col i.val < 2 ^ k) :
    foldBits col (valSupport v) = 0 ↔ ∀ r : Fin k, c r ⬝ᵥ v = 0 := by
  constructor
  · intro h r
    rw [← bitZ_col_dot v col r.val (c r) (hc r), h]
    simp [bitZ]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    have hz : Nat.testBit 0 r = false := by simp
    rw [hz]
    by_cases hr : r < k
    · let a : Fin k := ⟨r, hr⟩
      have he := bitZ_col_dot v col r (c a) (hc a)
      rw [h a] at he
      cases hb : (foldBits col (valSupport v)).testBit r
      · rfl
      · simp [hb, bitZ] at he
    · apply bitZeroOfAll
      intro q hq
      let a : Fin n := ⟨q, mem_valSupport_lt hq⟩
      change (col a.val).testBit r = false
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound a) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem reducedLower {n c b : Nat} (checks : Fin c → List (Fin n)) (logs : Fin b → List (Fin n))
    (rows : Nat → List Nat) (masks fullSyn syn log : Nat → Nat)
    (hrow : ∀ i : Fin n, ∀ r, i.val ∈ rows r ↔ (fullSyn i.val).testBit r = true)
    (hmask : ∀ i : Fin n, ∀ r, (masks r).testBit i.val = true ↔ i.val ∈ rows r)
    (hsame : ∀ u : Finset Nat, (∀ j ∈ u, j < n) → (foldBits fullSyn u = 0 ↔ foldBits syn u = 0))
    (hcheck : ∀ r : Fin c, ∀ i : Fin n, maskRow (checks r) i = bitZ ((syn i.val).testBit r.val))
    (hlog : ∀ r : Fin b, ∀ i : Fin n, maskRow (logs r) i = bitZ ((log i.val).testBit r.val))
    (hbSyn : ∀ i : Fin n, syn i.val < 2 ^ c)
    (hbLog : ∀ i : Fin n, log i.val < 2 ^ b)
    (q : Fin n) (fuel : Nat) (tree : Tree)
    (hcert : check rows masks fullSyn log fuel (fullSyn q) (log q) (1 <<< q.val) tree = true)
    (v : Fin n → ZMod 2) (hanchor : v q ≠ 0) (hw : weight v ≤ fuel + 1)
    (hS : ∀ r, maskRow (checks r) ⬝ᵥ v = 0) (hL : ∃ r, maskRow (logs r) ⬝ᵥ v ≠ 0)
    (hmin : ∀ w : Fin n → ZMod 2, weight w < weight v →
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) → ¬ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0)) :
    False := by
  have hBad (w : Fin n → ZMod 2) : IsBad fullSyn log (valSupport w) ↔
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) ∧ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0) := by
    unfold IsBad
    rw [hsame _ (fun _ => mem_valSupport_lt), foldZero_iff w syn (fun r => maskRow (checks r)) hcheck hbSyn,
      show (foldBits log (valSupport w) ≠ 0) ↔ ¬ (∀ r, maskRow (logs r) ⬝ᵥ w = 0) from
        not_congr (foldZero_iff w log (fun r => maskRow (logs r)) hlog hbLog)]
    push Not
    rfl
  have hmin' (s : Finset Nat) (hs : s ⊂ valSupport v) : ¬ IsBad fullSyn log s := by
    have ht : ∀ q ∈ s, q < n := fun q hq => mem_valSupport_lt (hs.le hq)
    let w := indicator (n := n) s
    have he : valSupport w = s := valSupport_indicator s ht
    have hlt : weight w < weight v := by
      rw [← valSupport_card w, ← valSupport_card v, he]
      exact Finset.card_lt_card hs
    rw [← he, hBad]
    exact fun h => hmin w hlt h.1 h.2
  apply checkRootSound (t := valSupport v) _ _ ((hBad v).mpr ⟨hS, hL⟩) hmin'
    (q := q.val) ((mem_valSupport v q).mpr hanchor) _ tree hcert
  · intro j hj r
    exact hrow ⟨j, mem_valSupport_lt hj⟩ r
  · intro j hj r
    exact hmask ⟨j, mem_valSupport_lt hj⟩ r
  · simpa only [valSupport_card] using hw

end BBCode

namespace BBCode
open Matrix
open WalkingCat

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def checks : Fin 27 → List (Fin 54) := ![[8, 13, 15, 16, 34, 35, 37, 42], [9, 14, 16, 17, 35, 36, 38, 43], [10, 15, 17, 18, 36, 37, 39, 44], [11, 16, 18, 19, 37, 38, 40, 45], [12, 17, 19, 20, 38, 39, 41, 46], [13, 18, 20, 21, 39, 40, 42, 47], [14, 19, 21, 22, 40, 41, 43, 48], [15, 20, 22, 23, 41, 42, 44, 49], [16, 21, 23, 24, 42, 43, 45, 50], [17, 22, 24, 25, 43, 44, 46, 51], [18, 23, 25, 26, 44, 45, 47, 52], [0, 19, 24, 26, 45, 46, 48, 53], [0, 1, 20, 25, 27, 46, 47, 49], [1, 2, 21, 26, 28, 47, 48, 50], [0, 2, 3, 22, 29, 48, 49, 51], [1, 3, 4, 23, 30, 49, 50, 52], [2, 4, 5, 24, 31, 50, 51, 53], [3, 5, 6, 25, 27, 32, 51, 52], [4, 6, 7, 26, 28, 33, 52, 53], [0, 5, 7, 8, 27, 29, 34, 53], [1, 6, 8, 9, 27, 28, 30, 35], [2, 7, 9, 10, 28, 29, 31, 36], [3, 8, 10, 11, 29, 30, 32, 37], [4, 9, 11, 12, 30, 31, 33, 38], [5, 10, 12, 13, 31, 32, 34, 39], [6, 11, 13, 14, 32, 33, 35, 40], [7, 12, 14, 15, 33, 34, 36, 41]]
private def logs : Fin 2 → List (Fin 54) := ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 6, 7, 8, 9, 11, 15, 17, 19, 22, 27]]
private def matXBits : Fin 27 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440]
private def matX : Matrix (Fin 27) (Fin 54) (ZMod 2) := binaryMatrix matXBits
private def matZ : Matrix (Fin 27) (Fin 54) (ZMod 2) :=
  fun i => binaryRow (![73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 4587025178880, 9174050357760, 18348100715520, 36696201431040] i)
private def matFullBits : Fin 29 → ℕ := ![4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 134217727, 139103169]
private def matFull : Matrix (Fin 29) (Fin 54) (ZMod 2) := binaryMatrix matFullBits

private theorem matchX : (HX q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matX := by
  apply matrixByEntries
  decide +kernel

private theorem matchZ : (HZ q54A q54B).submatrix (grpIndex 27 1) (qubitIndex 27 1) = matZ := by
  apply matrixByEntries
  decide +kernel

private theorem matchChecks : matX = fun i => maskRow (checks i) := by
  apply matrixByEntries
  decide +kernel

private theorem matchFull : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
    finSumFinEquiv.symm (Equiv.refl (Fin 54)) = matFull := by
  apply matrixByEntries
  decide +kernel

private theorem rank_matX : matX.rank = 26 := by
  let minor : Fin 26 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 42205184, 17301505, 34603011, 2097158, 4194317, 8388634, 16777268, 33554536, 208, 417, 834, 1668, 3336, 6672, 13344, 26688]
  let inverse : Fin 26 → ℕ := ![45685686, 3461925, 47234556, 15179697, 58074324, 61517281, 34848651, 23173983, 8006920, 38617510, 31221509, 16897468, 12234958, 63732266, 48107549, 16434291, 55350096, 64996073, 49897883, 11806591, 64050504, 48516825, 9337339, 61204544, 34419913, 22842843]
  let selected : Fin 26 → ℕ := fun i => matXBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] i)
  let coefficients : Fin 27 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matX.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 26) (Fin 26) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matXBits
    apply mulBinaryMatrix
    decide +kernel

private theorem rank_matFull : matFull.rank = 28 := by
  let minor : Fin 28 → ℕ := ![106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 168820739, 69206022, 4194317, 8388634, 16777268, 167772264, 67109072, 134218145, 134218562, 1668, 3336, 6672, 13344, 26688, 134217727, 139103169]
  let inverse : Fin 28 → ℕ := ![208037407, 118059234, 99425851, 131742838, 72058643, 77008422, 214745634, 264169206, 245715105, 210910223, 115459266, 266250261, 126292745, 82958829, 98808794, 237353434, 74526871, 218152768, 96780892, 241916630, 82638479, 98168094, 240190546, 77089671, 87070478, 107032092, 121480135, 165863022]
  let selected : Fin 28 → ℕ := fun i => matFullBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] i)
  let coefficients : Fin 29 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108863, 67108864, 134217728]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matFull.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 28) (Fin 28) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matFullBits
    apply mulBinaryMatrix
    decide +kernel

private theorem orthogonal :
    (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) * matZᵀ = 0 := by
  have hz : matZᵀ = binaryMatrix ![34176, 68352, 136704, 273408, 546816, 1093632, 2187264, 4374528, 8749056, 17498112, 34996224, 69992448, 5767169, 11534338, 23068676, 46137352, 92274704, 50331681, 100663362, 67108997, 267, 534, 1068, 2136, 4272, 8544, 17088, 106752, 213504, 427008, 854016, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 34603011, 69206022, 4194317, 8388634, 16777268, 33554536, 67109072, 417, 834, 1668, 3336, 6672, 13344, 26688, 53376] := by
    apply matrixByEntries
    decide +kernel
  have he : (matFull * matZᵀ) = 0 := by
    rw [hz, show (0 : Matrix (Fin 29) (Fin 27) (ZMod 2)) = binaryMatrix (fun _ => 0) by
      ext i j
      simp [binaryMatrix, binaryRow, bitZ]]
    apply mulBinaryMatrix
    decide +kernel
  ext i j
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.symm : Fin (27+2) ≃ _).surjective i
  have hh := congrFun (congrFun (matchFull) p)
  have hc := congrFun (congrFun he p) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hc ⊢
  simp_rw [← hh] at hc
  exact hc


open WalkCertificate
private def rowsData : Array (List Nat) := #[[8, 13, 15, 16, 34, 35, 37, 42], [9, 14, 16, 17, 35, 36, 38, 43], [10, 15, 17, 18, 36, 37, 39, 44], [11, 16, 18, 19, 37, 38, 40, 45], [12, 17, 19, 20, 38, 39, 41, 46], [13, 18, 20, 21, 39, 40, 42, 47], [14, 19, 21, 22, 40, 41, 43, 48], [15, 20, 22, 23, 41, 42, 44, 49], [16, 21, 23, 24, 42, 43, 45, 50], [17, 22, 24, 25, 43, 44, 46, 51], [18, 23, 25, 26, 44, 45, 47, 52], [0, 19, 24, 26, 45, 46, 48, 53], [0, 1, 20, 25, 27, 46, 47, 49], [1, 2, 21, 26, 28, 47, 48, 50], [0, 2, 3, 22, 29, 48, 49, 51], [1, 3, 4, 23, 30, 49, 50, 52], [2, 4, 5, 24, 31, 50, 51, 53], [3, 5, 6, 25, 27, 32, 51, 52], [4, 6, 7, 26, 28, 33, 52, 53], [0, 5, 7, 8, 27, 29, 34, 53], [1, 6, 8, 9, 27, 28, 30, 35], [2, 7, 9, 10, 28, 29, 31, 36], [3, 8, 10, 11, 29, 30, 32, 37], [4, 9, 11, 12, 30, 31, 33, 38], [5, 10, 12, 13, 31, 32, 34, 39], [6, 11, 13, 14, 32, 33, 35, 40], [7, 12, 14, 15, 33, 34, 36, 41], [8, 9, 13, 14, 15, 17, 34, 36, 37, 38, 42, 43], [8, 10, 13, 16, 17, 18, 34, 35, 36, 39, 42, 44], [8, 11, 13, 15, 18, 19, 34, 35, 38, 40, 42, 45], [8, 15, 16, 18, 20, 21, 34, 35, 37, 39, 40, 47], [8, 13, 16, 20, 22, 23, 34, 35, 37, 41, 44, 49], [8, 13, 15, 21, 23, 24, 34, 35, 37, 43, 45, 50], [0, 5, 7, 13, 15, 16, 27, 29, 35, 37, 42, 53], [1, 6, 9, 13, 15, 16, 27, 28, 30, 34, 37, 42], [3, 10, 11, 13, 15, 16, 29, 30, 32, 34, 35, 42], [5, 8, 10, 12, 15, 16, 31, 32, 35, 37, 39, 42], [6, 8, 11, 14, 15, 16, 32, 33, 34, 37, 40, 42], [7, 8, 12, 13, 14, 16, 33, 35, 36, 37, 41, 42], [9, 10, 14, 15, 16, 18, 35, 37, 38, 39, 43, 44], [9, 11, 14, 17, 18, 19, 35, 36, 37, 40, 43, 45], [9, 12, 14, 16, 19, 20, 35, 36, 39, 41, 43, 46], [9, 16, 17, 19, 21, 22, 35, 36, 38, 40, 41, 48], [9, 14, 17, 21, 23, 24, 35, 36, 38, 42, 45, 50], [9, 14, 16, 22, 24, 25, 35, 36, 38, 44, 46, 51], [1, 6, 8, 14, 16, 17, 27, 28, 30, 36, 38, 43], [2, 7, 10, 14, 16, 17, 28, 29, 31, 35, 38, 43], [4, 11, 12, 14, 16, 17, 30, 31, 33, 35, 36, 43], [6, 9, 11, 13, 16, 17, 32, 33, 36, 38, 40, 43], [7, 9, 12, 15, 16, 17, 33, 34, 35, 38, 41, 43], [10, 11, 15, 16, 17, 19, 36, 38, 39, 40, 44, 45], [10, 12, 15, 18, 19, 20, 36, 37, 38, 41, 44, 46], [10, 13, 15, 17, 20, 21, 36, 37, 40, 42, 44, 47], [10, 17, 18, 20, 22, 23, 36, 37, 39, 41, 42, 49], [10, 15, 18, 22, 24, 25, 36, 37, 39, 43, 46, 51], [10, 15, 17, 23, 25, 26, 36, 37, 39, 45, 47, 52], [2, 7, 9, 15, 17, 18, 28, 29, 31, 37, 39, 44], [3, 8, 11, 15, 17, 18, 29, 30, 32, 36, 39, 44], [5, 12, 13, 15, 17, 18, 31, 32, 34, 36, 37, 44], [7, 10, 12, 14, 17, 18, 33, 34, 37, 39, 41, 44], [11, 12, 16, 17, 18, 20, 37, 39, 40, 41, 45, 46], [11, 13, 16, 19, 20, 21, 37, 38, 39, 42, 45, 47], [11, 14, 16, 18, 21, 22, 37, 38, 41, 43, 45, 48], [11, 18, 19, 21, 23, 24, 37, 38, 40, 42, 43, 50], [11, 16, 19, 23, 25, 26, 37, 38, 40, 44, 47, 52], [0, 11, 16, 18, 24, 26, 37, 38, 40, 46, 48, 53], [3, 8, 10, 16, 18, 19, 29, 30, 32, 38, 40, 45], [4, 9, 12, 16, 18, 19, 30, 31, 33, 37, 40, 45], [6, 13, 14, 16, 18, 19, 32, 33, 35, 37, 38, 45], [12, 13, 17, 18, 19, 21, 38, 40, 41, 42, 46, 47], [12, 14, 17, 20, 21, 22, 38, 39, 40, 43, 46, 48], [12, 15, 17, 19, 22, 23, 38, 39, 42, 44, 46, 49], [12, 19, 20, 22, 24, 25, 38, 39, 41, 43, 44, 51], [0, 12, 17, 20, 24, 26, 38, 39, 41, 45, 48, 53], [0, 1, 12, 17, 19, 25, 27, 38, 39, 41, 47, 49], [4, 9, 11, 17, 19, 20, 30, 31, 33, 39, 41, 46], [5, 10, 13, 17, 19, 20, 31, 32, 34, 38, 41, 46], [7, 14, 15, 17, 19, 20, 33, 34, 36, 38, 39, 46], [13, 14, 18, 19, 20, 22, 39, 41, 42, 43, 47, 48], [13, 15, 18, 21, 22, 23, 39, 40, 41, 44, 47, 49], [13, 16, 18, 20, 23, 24, 39, 40, 43, 45, 47, 50], [13, 20, 21, 23, 25, 26, 39, 40, 42, 44, 45, 52], [0, 1, 13, 18, 21, 25, 27, 39, 40, 42, 46, 49], [1, 2, 13, 18, 20, 26, 28, 39, 40, 42, 48, 50], [5, 10, 12, 18, 20, 21, 31, 32, 34, 40, 42, 47], [6, 11, 14, 18, 20, 21, 32, 33, 35, 39, 42, 47], [14, 15, 19, 20, 21, 23, 40, 42, 43, 44, 48, 49], [14, 16, 19, 22, 23, 24, 40, 41, 42, 45, 48, 50], [14, 17, 19, 21, 24, 25, 40, 41, 44, 46, 48, 51], [0, 14, 21, 22, 24, 26, 40, 41, 43, 45, 46, 53], [1, 2, 14, 19, 22, 26, 28, 40, 41, 43, 47, 50], [0, 2, 3, 14, 19, 21, 29, 40, 41, 43, 49, 51], [6, 11, 13, 19, 21, 22, 32, 33, 35, 41, 43, 48], [7, 12, 15, 19, 21, 22, 33, 34, 36, 40, 43, 48], [15, 16, 20, 21, 22, 24, 41, 43, 44, 45, 49, 50], [15, 17, 20, 23, 24, 25, 41, 42, 43, 46, 49, 51], [15, 18, 20, 22, 25, 26, 41, 42, 45, 47, 49, 52], [0, 1, 15, 22, 23, 25, 27, 41, 42, 44, 46, 47], [0, 2, 3, 15, 20, 23, 29, 41, 42, 44, 48, 51], [1, 3, 4, 15, 20, 22, 30, 41, 42, 44, 50, 52], [7, 12, 14, 20, 22, 23, 33, 34, 36, 42, 44, 49], [16, 17, 21, 22, 23, 25, 42, 44, 45, 46, 50, 51], [16, 18, 21, 24, 25, 26, 42, 43, 44, 47, 50, 52], [0, 16, 19, 21, 23, 26, 42, 43, 46, 48, 50, 53], [1, 2, 16, 23, 24, 26, 28, 42, 43, 45, 47, 48], [1, 3, 4, 16, 21, 24, 30, 42, 43, 45, 49, 52], [2, 4, 5, 16, 21, 23, 31, 42, 43, 45, 51, 53], [17, 18, 22, 23, 24, 26, 43, 45, 46, 47, 51, 52], [0, 17, 19, 22, 25, 26, 43, 44, 45, 48, 51, 53], [0, 1, 17, 20, 22, 24, 27, 43, 44, 47, 49, 51], [0, 2, 3, 17, 24, 25, 29, 43, 44, 46, 48, 49], [2, 4, 5, 17, 22, 25, 31, 43, 44, 46, 50, 53], [3, 5, 6, 17, 22, 24, 27, 32, 43, 44, 46, 52], [0, 18, 19, 23, 24, 25, 44, 46, 47, 48, 52, 53], [0, 1, 18, 20, 23, 26, 27, 44, 45, 46, 49, 52], [1, 2, 18, 21, 23, 25, 28, 44, 45, 48, 50, 52], [1, 3, 4, 18, 25, 26, 30, 44, 45, 47, 49, 50], [3, 5, 6, 18, 23, 26, 27, 32, 44, 45, 47, 51], [4, 6, 7, 18, 23, 25, 28, 33, 44, 45, 47, 53], [1, 19, 20, 24, 25, 26, 27, 45, 47, 48, 49, 53], [0, 1, 2, 19, 21, 24, 28, 45, 46, 47, 50, 53], [2, 3, 19, 22, 24, 26, 29, 45, 46, 49, 51, 53], [0, 2, 4, 5, 19, 26, 31, 45, 46, 48, 50, 51], [0, 4, 6, 7, 19, 24, 28, 33, 45, 46, 48, 52], [5, 7, 8, 19, 24, 26, 27, 29, 34, 45, 46, 48], [0, 2, 20, 21, 25, 26, 27, 28, 46, 48, 49, 50], [1, 2, 3, 20, 22, 25, 27, 29, 46, 47, 48, 51], [0, 3, 4, 20, 23, 25, 27, 30, 46, 47, 50, 52], [0, 1, 3, 5, 6, 20, 32, 46, 47, 49, 51, 52], [1, 5, 7, 8, 20, 25, 29, 34, 46, 47, 49, 53], [0, 6, 8, 9, 20, 25, 28, 30, 35, 46, 47, 49], [0, 1, 3, 21, 22, 26, 28, 29, 47, 49, 50, 51], [2, 3, 4, 21, 23, 26, 28, 30, 47, 48, 49, 52], [1, 4, 5, 21, 24, 26, 28, 31, 47, 48, 51, 53], [1, 2, 4, 6, 7, 21, 33, 47, 48, 50, 52, 53], [2, 6, 8, 9, 21, 26, 27, 30, 35, 47, 48, 50], [1, 7, 9, 10, 21, 26, 29, 31, 36, 47, 48, 50], [0, 1, 2, 4, 22, 23, 29, 30, 48, 50, 51, 52], [0, 3, 4, 5, 22, 24, 29, 31, 48, 49, 50, 53], [0, 2, 5, 6, 22, 25, 27, 29, 32, 48, 49, 52], [2, 3, 5, 7, 8, 22, 27, 34, 48, 49, 51, 53], [0, 3, 7, 9, 10, 22, 28, 31, 36, 48, 49, 51], [0, 2, 8, 10, 11, 22, 30, 32, 37, 48, 49, 51], [1, 2, 3, 5, 23, 24, 30, 31, 49, 51, 52, 53], [1, 4, 5, 6, 23, 25, 27, 30, 32, 49, 50, 51], [1, 3, 6, 7, 23, 26, 28, 30, 33, 49, 50, 53], [3, 4, 6, 8, 9, 23, 27, 28, 35, 49, 50, 52], [1, 4, 8, 10, 11, 23, 29, 32, 37, 49, 50, 52], [1, 3, 9, 11, 12, 23, 31, 33, 38, 49, 50, 52], [2, 3, 4, 6, 24, 25, 27, 31, 32, 50, 52, 53], [2, 5, 6, 7, 24, 26, 28, 31, 33, 50, 51, 52], [0, 2, 4, 7, 8, 24, 27, 29, 31, 34, 50, 51], [4, 5, 7, 9, 10, 24, 28, 29, 36, 50, 51, 53], [2, 5, 9, 11, 12, 24, 30, 33, 38, 50, 51, 53], [2, 4, 10, 12, 13, 24, 32, 34, 39, 50, 51, 53], [3, 4, 5, 7, 25, 26, 27, 28, 32, 33, 51, 53], [0, 3, 6, 7, 8, 25, 29, 32, 34, 51, 52, 53], [1, 3, 5, 8, 9, 25, 28, 30, 32, 35, 51, 52], [5, 6, 8, 10, 11, 25, 27, 29, 30, 37, 51, 52], [3, 6, 10, 12, 13, 25, 27, 31, 34, 39, 51, 52], [3, 5, 11, 13, 14, 25, 27, 33, 35, 40, 51, 52], [0, 4, 5, 6, 8, 26, 27, 28, 29, 33, 34, 52], [1, 4, 7, 8, 9, 26, 27, 30, 33, 35, 52, 53], [2, 4, 6, 9, 10, 26, 29, 31, 33, 36, 52, 53], [6, 7, 9, 11, 12, 26, 28, 30, 31, 38, 52, 53], [4, 7, 11, 13, 14, 26, 28, 32, 35, 40, 52, 53], [4, 6, 12, 14, 15, 26, 28, 34, 36, 41, 52, 53], [0, 1, 5, 6, 7, 9, 28, 29, 30, 34, 35, 53], [0, 2, 5, 8, 9, 10, 27, 28, 31, 34, 36, 53], [0, 3, 5, 7, 10, 11, 27, 30, 32, 34, 37, 53], [0, 7, 8, 10, 12, 13, 27, 29, 31, 32, 39, 53], [0, 5, 8, 12, 14, 15, 27, 29, 33, 36, 41, 53], [1, 2, 6, 7, 8, 10, 27, 29, 30, 31, 35, 36], [1, 3, 6, 9, 10, 11, 27, 28, 29, 32, 35, 37], [1, 4, 6, 8, 11, 12, 27, 28, 31, 33, 35, 38], [1, 8, 9, 11, 13, 14, 27, 28, 30, 32, 33, 40], [2, 3, 7, 8, 9, 11, 28, 30, 31, 32, 36, 37], [2, 4, 7, 10, 11, 12, 28, 29, 30, 33, 36, 38], [2, 5, 7, 9, 12, 13, 28, 29, 32, 34, 36, 39], [2, 9, 10, 12, 14, 15, 28, 29, 31, 33, 34, 41], [3, 4, 8, 9, 10, 12, 29, 31, 32, 33, 37, 38], [3, 5, 8, 11, 12, 13, 29, 30, 31, 34, 37, 39], [3, 6, 8, 10, 13, 14, 29, 30, 33, 35, 37, 40], [4, 5, 9, 10, 11, 13, 30, 32, 33, 34, 38, 39], [4, 6, 9, 12, 13, 14, 30, 31, 32, 35, 38, 40], [4, 7, 9, 11, 14, 15, 30, 31, 34, 36, 38, 41], [5, 6, 10, 11, 12, 14, 31, 33, 34, 35, 39, 40], [5, 7, 10, 13, 14, 15, 31, 32, 33, 36, 39, 41], [6, 7, 11, 12, 13, 15, 32, 34, 35, 36, 40, 41], [8, 9, 10, 13, 14, 18, 34, 38, 39, 42, 43, 44], [7, 8, 9, 12, 13, 17, 33, 37, 38, 41, 42, 43], [8, 10, 16, 17, 20, 21, 34, 35, 36, 40, 44, 47], [5, 8, 12, 16, 17, 18, 31, 32, 35, 36, 42, 44], [8, 11, 15, 19, 20, 21, 34, 35, 38, 39, 45, 47], [6, 8, 14, 15, 18, 19, 32, 33, 34, 38, 42, 45], [3, 5, 11, 12, 15, 16, 29, 30, 31, 35, 39, 42], [3, 6, 10, 14, 15, 16, 29, 30, 33, 34, 40, 42], [6, 7, 8, 11, 12, 16, 32, 36, 37, 40, 41, 42], [9, 10, 11, 14, 15, 19, 35, 39, 40, 43, 44, 45], [9, 11, 17, 18, 21, 22, 35, 36, 37, 41, 45, 48], [6, 9, 13, 17, 18, 19, 32, 33, 36, 37, 43, 45], [9, 12, 16, 20, 21, 22, 35, 36, 39, 40, 46, 48], [7, 9, 15, 16, 19, 20, 33, 34, 35, 39, 43, 46], [4, 6, 12, 13, 16, 17, 30, 31, 32, 36, 40, 43], [4, 7, 11, 15, 16, 17, 30, 31, 34, 35, 41, 43], [10, 11, 12, 15, 16, 20, 36, 40, 41, 44, 45, 46], [10, 12, 18, 19, 22, 23, 36, 37, 38, 42, 46, 49], [7, 10, 14, 18, 19, 20, 33, 34, 37, 38, 44, 46], [10, 13, 17, 21, 22, 23, 36, 37, 40, 41, 47, 49], [5, 7, 13, 14, 17, 18, 31, 32, 33, 37, 41, 44], [11, 12, 13, 16, 17, 21, 37, 41, 42, 45, 46, 47], [11, 13, 19, 20, 23, 24, 37, 38, 39, 43, 47, 50], [11, 14, 18, 22, 23, 24, 37, 38, 41, 42, 48, 50], [12, 13, 14, 17, 18, 22, 38, 42, 43, 46, 47, 48], [12, 14, 20, 21, 24, 25, 38, 39, 40, 44, 48, 51], [12, 15, 19, 23, 24, 25, 38, 39, 42, 43, 49, 51], [13, 14, 15, 18, 19, 23, 39, 43, 44, 47, 48, 49], [13, 15, 21, 22, 25, 26, 39, 40, 41, 45, 49, 52], [13, 16, 20, 24, 25, 26, 39, 40, 43, 44, 50, 52], [14, 15, 16, 19, 20, 24, 40, 44, 45, 48, 49, 50], [0, 14, 16, 22, 23, 26, 40, 41, 42, 46, 50, 53], [0, 14, 17, 21, 25, 26, 40, 41, 44, 45, 51, 53], [15, 16, 17, 20, 21, 25, 41, 45, 46, 49, 50, 51], [0, 1, 15, 17, 23, 24, 27, 41, 42, 43, 47, 51], [0, 1, 15, 18, 22, 26, 27, 41, 42, 45, 46, 52], [16, 17, 18, 21, 22, 26, 42, 46, 47, 50, 51, 52], [1, 2, 16, 18, 24, 25, 28, 42, 43, 44, 48, 52], [0, 1, 2, 16, 19, 23, 28, 42, 43, 46, 47, 53], [0, 17, 18, 19, 22, 23, 43, 47, 48, 51, 52, 53], [2, 3, 17, 19, 25, 26, 29, 43, 44, 45, 49, 53], [1, 2, 3, 17, 20, 24, 27, 29, 43, 44, 47, 48], [1, 18, 19, 20, 23, 24, 27, 44, 48, 49, 52, 53], [0, 3, 4, 18, 20, 26, 27, 30, 44, 45, 46, 50], [2, 3, 4, 18, 21, 25, 28, 30, 44, 45, 48, 49], [2, 19, 20, 21, 24, 25, 27, 28, 45, 49, 50, 53], [0, 1, 4, 5, 19, 21, 28, 31, 45, 46, 47, 51], [3, 4, 5, 19, 22, 26, 29, 31, 45, 46, 49, 50], [3, 20, 21, 22, 25, 26, 27, 28, 29, 46, 50, 51], [1, 2, 5, 6, 20, 22, 29, 32, 46, 47, 48, 52], [0, 4, 5, 6, 20, 23, 30, 32, 46, 47, 50, 51], [0, 4, 21, 22, 23, 26, 28, 29, 30, 47, 51, 52], [2, 3, 6, 7, 21, 23, 30, 33, 47, 48, 49, 53], [1, 5, 6, 7, 21, 24, 31, 33, 47, 48, 51, 52], [0, 1, 5, 22, 23, 24, 29, 30, 31, 48, 52, 53], [3, 4, 7, 8, 22, 24, 27, 31, 34, 48, 49, 50], [2, 6, 7, 8, 22, 25, 32, 34, 48, 49, 52, 53], [1, 2, 6, 23, 24, 25, 27, 30, 31, 32, 49, 53], [4, 5, 8, 9, 23, 25, 28, 32, 35, 49, 50, 51], [3, 7, 8, 9, 23, 26, 27, 33, 35, 49, 50, 53], [2, 3, 7, 24, 25, 26, 27, 28, 31, 32, 33, 50], [5, 6, 9, 10, 24, 26, 29, 33, 36, 50, 51, 52], [0, 4, 8, 9, 10, 24, 27, 28, 34, 36, 50, 51], [0, 3, 4, 8, 25, 26, 28, 29, 32, 33, 34, 51], [0, 6, 7, 10, 11, 25, 30, 34, 37, 51, 52, 53], [1, 5, 9, 10, 11, 25, 28, 29, 35, 37, 51, 52], [0, 1, 4, 5, 9, 26, 29, 30, 33, 34, 35, 52], [1, 7, 8, 11, 12, 26, 27, 31, 35, 38, 52, 53], [2, 6, 10, 11, 12, 26, 29, 30, 36, 38, 52, 53], [0, 1, 2, 5, 6, 10, 30, 31, 34, 35, 36, 53], [0, 2, 8, 9, 12, 13, 27, 28, 32, 36, 39, 53], [0, 3, 7, 11, 12, 13, 27, 30, 31, 37, 39, 53], [1, 2, 3, 6, 7, 11, 27, 31, 32, 35, 36, 37], [1, 3, 9, 10, 13, 14, 27, 28, 29, 33, 37, 40], [1, 4, 8, 12, 13, 14, 27, 28, 31, 32, 38, 40], [2, 3, 4, 7, 8, 12, 28, 32, 33, 36, 37, 38], [2, 4, 10, 11, 14, 15, 28, 29, 30, 34, 38, 41], [2, 5, 9, 13, 14, 15, 28, 29, 32, 33, 39, 41], [3, 4, 5, 8, 9, 13, 29, 33, 34, 37, 38, 39], [4, 5, 6, 9, 10, 14, 30, 34, 35, 38, 39, 40], [5, 6, 7, 10, 11, 15, 31, 35, 36, 39, 40, 41]]
private def masksData : Array Nat := #[4587025178880, 9174050357760, 18348100715520, 36696201431040, 73392402862080, 146784805724160, 293569611448320, 587139222896640, 1174278445793280, 2348556891586560, 4697113783173120, 9394227432128513, 774056354775043, 1548112709550086, 3096225284882445, 6192450569764890, 12384901139529780, 6755403903795304, 13510807807590608, 9007217105699233, 35836134210, 71672268420, 143344536840, 286689073680, 573378147360, 1146756294720, 2293512589440, 13692355928832, 22660247921920, 41008348571904, 142575737864448, 582930154987776, 1170069377818880, 9011769771139233, 4554141835842, 4455491808264, 5126043571488, 5665061980480, 6846177964416, 27384711857664, 45320495843840, 82016697143808, 285151475728896, 1165860309975552, 2340138755637760, 9141167014210, 9108283671684, 8910983616528, 10252087142976, 11330123960960, 54769423715328, 90640991687680, 164033394287616, 570302951457792, 2331720619951104, 4680277511275520, 18282334028420, 18216567343368, 17821967233056, 20504174285952, 109538847430656, 181281983375360, 328066788575232, 1140605902915584, 4663441239902208, 9360554888333313, 36564668056840, 36433134686736, 35643934466112, 219077694861312, 362563966750720, 656133577150464, 2281211805831168, 9326882345586689, 706711267184643, 73129336113680, 72866269373472, 71287868932224, 438155389722624, 725127933501440, 1312267154300928, 4562423611662336, 639366181691395, 1413422534369286, 146258672227360, 145732538746944, 876310779445248, 1450255867002880, 2624534308601856, 9124847089106945, 1278732363382790, 2826844934520845, 292517344454720, 291465077493888, 1752621558890496, 2900511734005760, 5249068617203712, 235295668731907, 2557464592547853, 5653689869041690, 585034688909440, 3505243117780992, 5801023468011520, 10498137100189697, 470591337463814, 5114929185095706, 11307379738083380, 7010486235561984, 11602046801805313, 2981875690897411, 941182540709901, 10229858370191412, 4600361100902504, 14020972336906241, 5189695094128643, 5963751381794822, 1882365081419802, 2445318365118568, 9200722201805008, 10027546298548226, 10379390054039559, 11927502763589644, 3764730028621877, 4890636596019409, 387046028345760, 2040694087614469, 2744381732814862, 5840607017697305, 7529459923026027, 9781273192038818, 774091922473793, 4081388041011211, 5488763465629724, 11681214035394610, 15058919846052054, 1548148008813380, 1548183844947586, 8162775947804695, 10977526797041721, 5348029561307237, 12103441316839852, 3096295883409033, 3096367555677445, 16325551895609390, 3940655218819186, 10696059122614474, 6192484258415448, 6192591766818066, 6192735111354890, 14636705415954524, 7881310437638372, 3377719735746965, 12384968516830896, 12385183533636132, 12385470222709780, 11259012456644792, 15762620741059017, 6755439471493930, 6755538658397536, 6755968692008008, 6756542070155304, 4503626403807601, 13510843106853778, 13510878942987860, 13511077316795072, 13511937384016016, 13513084140310608, 9007252673397475, 9007287704225573, 9007359376493737, 9007756124108161, 9009476258550049, 106971530694, 177033186890, 320377723218, 1113872952066, 213943061388, 354066373780, 640755446436, 2227745904132, 427886122776, 708132747560, 1281510892872, 855772245552, 1416265495120, 2563021785744, 1711544491104, 2832530990240, 3423088982208, 31628139456256, 15814069728128, 159549448455424, 22099754684704, 176798037477632, 39887362113856, 4985920264232, 5524938671176, 7907034864064, 63256278912512, 319098896910848, 44199509369408, 353596074955264, 79774724227712, 9971840528464, 11049877342352, 126512557825024, 638197793821696, 88399018738816, 707192149910528, 19943681056928, 253025115650048, 1276395587643392, 1414384299821056, 506050231300096, 2552791175286784, 2828768599642112, 1012100462600192, 5105582350573568, 5657537199284224, 2024200925200384, 10211164566929409, 11315074264350721, 4048401850400768, 2407930624376835, 4615750019219459, 8096803700801536, 4815861248753670, 9231499904221191, 16193607267385345, 9631722497507340, 448601433178126, 14372816159506434, 1249046485532697, 897202866356252, 10731233943748612, 2498092836847667, 1794405732712504, 3448069512232968, 4996185673695334, 3588811331207281, 6896138890248209, 9992371347390668, 7177622662414562, 13792277646278691, 1970344319517080, 14355245324829124, 9570156917293126, 3940688639034160, 10696092274393992, 1125915459321996, 7881377278068320, 3377786039306001, 2251830784426265, 15762754421918913, 6755572078612002, 4503661434634803, 13511110468573570, 13511144157224004, 9007322735051879, 9007822427665157, 9007889804966025, 247094839502, 1246480066058, 1381234667794, 494189679004, 2492960132116, 2762469335588, 988379358008, 1976758716016, 3953517432032]
private def masks (q : Nat) := masksData[q]?.getD 0
private def syndromeData : Array Nat := #[3325420910639540633099316419485080330066451859966099618442093890764105088260096, 26603367285116325064794531399450359090435696629298090659763728178576089865564160, 212826938280930600518356251918787531772301273234631208420609830491369961009799168, 279762313699303394782160401296471655857045415313203109637115410325705888935100416, 815245317046285748929804256994166170766946259790624099014179116404623203748904960, 1779118561209814627403242787484187962178277174373312397962065110434126531530522624, 1427269756745244328374696638349951086623444977238710047493385354207389108361625600, 983901308608917625931211707401498845919228906154182214183041586921556077410254848, 282660108614586815684538424508215697942332539323481763014340902888790980151476225, 838427676368553116121920861991841383268157230775800048285966389401800834334851074, 1490293038271906428643139563782831148152588331634352016327632454604790341354651652, 1013803163306167296103782137184752539838310490630967168919815246918383015292829704, 47590548676537050283442326170827415892341045092638142625810046283942638531903504, 380724389412296407087887058330239254417756602474937846900233267826424411112603681, 674373127718135572050598913699437666244232578595813031433656136074939190640377922, 1126425444100660340162671708343876965351066023613308163542128980365530414706589829, 387129729669265633349720052256562683701029467352151341859411154960651, 3097039958046268684812463086727656004216659993062480038812097303282198, 24776317179184754754069686776397830169591883139470561845249192356742188, 198210531971677661546575761386204764028623034421070534555738650728990808, 1585684256795148280392363812359573819897672705268796871856848726701117616, 12685474054287960712844757174426214260606689822013933046471718596492927328, 101483792438080668033754106304465425855384232023507063874510884386459632320, 811870339510886691633934768666543209259088484052315038625399827789393200512, 6494962716092852799022102370519236651770798086344872400783441278643136957184, 51959701728742822392176818966672202689951312257943292445746239553715390518784, 415677613829942579137414551894549427969845862349061006018007393408294662188032, 28837347269772695372832157527497677747408655074796599959505421878706996566953984, 230698778158181562982657260977886781869341146753494431602711109268880688319569920, 422737032717311094496568474399031862542798942688454136488552675044204954239123456, 536189876642205937280379226217894458533182765316677524773252448096614132489420800, 969528230525317543610044115616588969623281343572107493316350428915748460633849856, 167675483945786159547647181128456202418207681104264883804935131605161877243559936, 392835076534194997808305595648879869986873230910574336532977290244864861012230144, 771258624693324292136860677692874442291948233641220382475063398987603854179696641, 1427225022386122970678293176724553640995391994145113647338721620379661491256688643, 983543433735946763708805326748066434163710123842515472765326847442014287960211462, 279797109630819934780436617070766941988018514862294986248912366370422831718596621, 815523684498418066698065209920029182203517301846197345966271767120707021636108314, 1781345500826873169867592807714673718343659654412552175725380798197805064642363444, 1445085273681712675055896492824129748711771735397371720574589009692631878319734888, 1126425444100664404141540258205432984084640917309640701912193084593449074142740688, 419638320941903237661137562470953568977199341019323727862972784050593, 3357109079715296638749539042066859412142939032419700084473920810386242, 26856873341954339991612643906749488636463780135597029445234391305422468, 214854979793216694510850706578487366329602263094329805955816318671260936, 1718839839926659290754353523084527892457066404854669606669238983395908112, 13750718721804413828646544181384724696860629267438327399036394385956680736, 110005749777730211546890705277471066086363000158212905977315293685090379840, 880045998222323773788403339303055242561542327419325377101096436969779548288, 7040367985784349456257850935611928348179191660578795169724472933219228033280, 56322943886274795650062807487451843780499282026082927596419883156669991174656, 450583551090198365200502460063225437928202175348164531988293615154678100034560, 3604668408721586921604019684990576808707545874609910160694559173418626382104576]
private def syndrome (q : Nat) := syndromeData[q]?.getD 0
private def logicalData : Array Nat := #[3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def logical (q : Nat) := logicalData[q]?.getD 0
private def rows (r : Nat) : List Nat := rowsData[r]?.getD []
private def baseSynData : Array Nat := #[546816, 1093632, 2187264, 4374528, 8749056, 17498112, 34996224, 69992448, 5767169, 11534338, 23068676, 46137352, 92274704, 50331681, 100663362, 67108997, 267, 534, 1068, 2136, 4272, 8544, 17088, 34176, 68352, 136704, 273408, 1708032, 3416064, 6832128, 13664256, 27328512, 54657024, 109314048, 84410369, 34603011, 69206022, 4194317, 8388634, 16777268, 33554536, 67109072, 417, 834, 1668, 3336, 6672, 13344, 26688, 53376, 106752, 213504, 427008, 854016]
private def baseSyn (j : Nat) : Nat := baseSynData[j]?.getD 0
private def picksData : Array (List Nat) := #[[0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11], [12], [13], [14], [15], [16], [17], [18], [19], [20], [21], [22], [23], [24], [25], [26], [0, 1], [0, 2], [0, 3], [0, 5], [0, 7], [0, 8], [0, 19], [0, 20], [0, 22], [0, 24], [0, 25], [0, 26], [1, 2], [1, 3], [1, 4], [1, 6], [1, 8], [1, 9], [1, 20], [1, 21], [1, 23], [1, 25], [1, 26], [2, 3], [2, 4], [2, 5], [2, 7], [2, 9], [2, 10], [2, 21], [2, 22], [2, 24], [2, 26], [3, 4], [3, 5], [3, 6], [3, 8], [3, 10], [3, 11], [3, 22], [3, 23], [3, 25], [4, 5], [4, 6], [4, 7], [4, 9], [4, 11], [4, 12], [4, 23], [4, 24], [4, 26], [5, 6], [5, 7], [5, 8], [5, 10], [5, 12], [5, 13], [5, 24], [5, 25], [6, 7], [6, 8], [6, 9], [6, 11], [6, 13], [6, 14], [6, 25], [6, 26], [7, 8], [7, 9], [7, 10], [7, 12], [7, 14], [7, 15], [7, 26], [8, 9], [8, 10], [8, 11], [8, 13], [8, 15], [8, 16], [9, 10], [9, 11], [9, 12], [9, 14], [9, 16], [9, 17], [10, 11], [10, 12], [10, 13], [10, 15], [10, 17], [10, 18], [11, 12], [11, 13], [11, 14], [11, 16], [11, 18], [11, 19], [12, 13], [12, 14], [12, 15], [12, 17], [12, 19], [12, 20], [13, 14], [13, 15], [13, 16], [13, 18], [13, 20], [13, 21], [14, 15], [14, 16], [14, 17], [14, 19], [14, 21], [14, 22], [15, 16], [15, 17], [15, 18], [15, 20], [15, 22], [15, 23], [16, 17], [16, 18], [16, 19], [16, 21], [16, 23], [16, 24], [17, 18], [17, 19], [17, 20], [17, 22], [17, 24], [17, 25], [18, 19], [18, 20], [18, 21], [18, 23], [18, 25], [18, 26], [19, 20], [19, 21], [19, 22], [19, 24], [19, 26], [20, 21], [20, 22], [20, 23], [20, 25], [21, 22], [21, 23], [21, 24], [21, 26], [22, 23], [22, 24], [22, 25], [23, 24], [23, 25], [23, 26], [24, 25], [24, 26], [25, 26], [0, 1, 2], [0, 1, 26], [0, 2, 5], [0, 2, 24], [0, 3, 5], [0, 3, 25], [0, 22, 24], [0, 22, 25], [0, 25, 26], [1, 2, 3], [1, 3, 6], [1, 3, 25], [1, 4, 6], [1, 4, 26], [1, 23, 25], [1, 23, 26], [2, 3, 4], [2, 4, 7], [2, 4, 26], [2, 5, 7], [2, 24, 26], [3, 4, 5], [3, 5, 8], [3, 6, 8], [4, 5, 6], [4, 6, 9], [4, 7, 9], [5, 6, 7], [5, 7, 10], [5, 8, 10], [6, 7, 8], [6, 8, 11], [6, 9, 11], [7, 8, 9], [7, 9, 12], [7, 10, 12], [8, 9, 10], [8, 10, 13], [8, 11, 13], [9, 10, 11], [9, 11, 14], [9, 12, 14], [10, 11, 12], [10, 12, 15], [10, 13, 15], [11, 12, 13], [11, 13, 16], [11, 14, 16], [12, 13, 14], [12, 14, 17], [12, 15, 17], [13, 14, 15], [13, 15, 18], [13, 16, 18], [14, 15, 16], [14, 16, 19], [14, 17, 19], [15, 16, 17], [15, 17, 20], [15, 18, 20], [16, 17, 18], [16, 18, 21], [16, 19, 21], [17, 18, 19], [17, 19, 22], [17, 20, 22], [18, 19, 20], [18, 20, 23], [18, 21, 23], [19, 20, 21], [19, 21, 24], [19, 22, 24], [20, 21, 22], [20, 22, 25], [20, 23, 25], [21, 22, 23], [21, 23, 26], [21, 24, 26], [22, 23, 24], [23, 24, 25], [24, 25, 26]]
private def picks (r : Nat) : List Nat := picksData[r]?.getD []
private noncomputable def cert0part0 : Tree := .p 4 [.p 6 [.p 1 [.p 23 [.d [12,16,22],.d [15,265,192],.d [16,22,12],.d [25,26,12],.d [1,22,12]],.p 3 [.d [0,10,14],.d [2,8,12],.d [1,23,12],.d [6,25,12],.d [11,0,74]],.p 4 [.d [5,9,19],.d [1,3,23],.d [5,9,19],.d [6,26,74],.d [11,2,91]],.p 25 [.d [0,12,18],.d [20,5,14],.d [29,260,238],.d [23,0,12],.d [3,6,20]],.p 26 [.d [2,12,18],.d [0,21,12],.d [23,25,2],.d [0,21,12],.d [4,6,19]],.d [3,4,23,14],.p 6 [.d [9,5,19],.d [8,12,22],.d [3,25,9],.d [4,26,8],.d [8,74,22]]],.p 25 [.d [26,5,14,20],.d [26,8,12,22],.p 5 [.d [3,17,26],.d [4,17,8],.d [4,24,8],.d [25,3,6],.d [82,29,209],.d [8,17,26]],.d [23,5,14,32],.d [24,1,241,224],.d [6,3,24,12]],.p 25 [.p 26 [.d [7,17,21],.d [18,0,9],.d [25,23,7],.d [18,0,9],.d [18,100,1],.d [6,4,18]],.d [5,26,9,22],.p 17 [.d [14,26,112],.d [24,7,153],.d [19,206,218],.d [9,20,26],.d [14,26,235],.d [9,19,15]],.p 23 [.d [24,7,264],.d [18,24,1],.d [18,24,7],.d [18,22,7],.d [24,1,18]],.p 24 [.d [17,1,7],.d [26,20,9],.d [23,26,9],.d [22,1,7],.d [26,85,22]],.d [6,3,24,12]],.p 3 [.d [1,14,24,220],.d [26,22,82,228],.p 5 [.d [25,2,14],.d [0,4,14],.d [4,0,14],.d [2,8,82],.d [0,10,14]],.d [1,14,24,224],.d [5,11,22,26]],.p 4 [.d [42,59,223,236],.p 5 [.d [190,237,258],.d [3,25,14],.d [4,25,2],.d [7,25,19],.d [25,12,228]],.d [3,7,23,19],.d [5,198,243,264],.d [7,11,203,254]],.p 25 [.d [26,91,8,20],.d [5,26,9,22],.d [26,63,221,238],.d [24,48,91,18],.d [26,91,8,20]],.p 11 [.d [8,9,25,19],.d [25,228,125,185],.d [3,13,25,19],.d [4,13,25,124],.d [26,12,16,22]]],.p 23 [.p 1 [.d [23,2,6,12],.d [26,12,16,22],.d [3,9,15,19],.d [0,6,12,16],.d [25,21,9,15],.d [23,3,4,14],.d [25,2,8,12]],.p 2 [.p 24 [.d [16,6,12],.d [19,5,9],.d [23,16,6],.d [22,6,12],.d [25,243,222],.d [4,2,19]],.d [21,0,6,12],.d [5,9,265,248],.d [26,22,228,82],.d [3,21,9,85],.d [4,21,25,228],.d [21,199,12,48]],.p 1 [.d [20,26,214,236],.d [3,15,9,19],.d [6,15,2,19],.d [25,15,21,9],.d [23,3,4,20],.d [20,2,8,14]],.p 1 [.d [16,22,26,12],.d [3,24,130,137],.d [20,6,16,2],.d [25,185,16,12],.d [23,3,4,21],.d [184,21,8,12]],.p 47 [.p 25 [.d [20,2,14],.d [18,24,9],.d [24,18,9],.d [47,20,209],.d [67,6,18]],.d [67,26,130,137],.d [25,26,232,243],.d [6,18,22,12],.d [26,8,22,12]],.p 4 [.d [3,7,255,259],.d [3,24,12,98],.d [3,26,74,92],.d [61,269,252,231]]],.p 23 [.p 5 [.d [24,18,222,230],.d [3,15,19,78],.d [25,7,13,19],.d [4,2,25,14],.d [3,86,237,258],.d [6,0,235,257],.d [6,12,16,22]],.p 1 [.d [26,5,14,20],.d [14,20,205,211],.p 0 [.d [20,5,14],.d [25,19,7],.d [26,5,22],.d [26,24,14],.d [3,19,31],.d [19,43,78]],.d [25,2,14,256],.d [4,23,3,14],.d [25,8,14,256]],.p 15 [.d [12,255,203,212],.p 20 [.d [22,18,5],.d [17,0,6],.d [12,22,6],.d [22,18,5],.d [22,1,5]],.p 20 [.d [14,18,5],.d [22,5,244],.d [12,25,8],.d [18,14,263],.d [1,19,232]],.p 12 [.d [20,9,5],.d [17,262,193],.d [4,20,9],.d [20,10,260]],.d [7,20,153,136],.d [20,211,100,222]],.p 16 [.d [7,13,19,25],.d [21,17,193,220],.d [11,21,7,25],.d [15,19,88,200],.d [21,17,193,220],.d [11,21,7,25]],.p 18 [.d [20,26,5,14],.p 21 [.d [16,22,5],.d [24,14,51],.d [18,20,14],.d [19,199,215],.d [22,26,5]],.d [11,26,22,5],.d [20,21,209,215],.d [255,10,176,6],.d [11,26,260,240]],.p 4 [.d [1,260,84,137],.p 1 [.d [3,19,92],.d [26,25,8],.d [3,26,20],.d [3,21,92],.d [26,3,72]],.d [1,11,12,22]]],.p 3 [.p 12 [.d [15,19,214,200],.d [9,19,25,55],.p 17 [.d [15,0,6],.d [19,8,25],.d [14,0,18],.d [20,24,14],.d [9,22,25],.d [14,20,10]],.d [4,9,19,25],.d [19,25,222,226],.d [15,19,88,200]],.p 1 [.d [23,2,12,6],.d [2,213,234,255],.d [0,42,229,239],.d [25,12,21,199],.d [2,25,8,12]],.p 1 [.d [23,2,12,6],.p 2 [.d [22,207,74],.d [7,259,255],.d [1,21,12],.d [4,0,14],.d [26,71,214]],.d [2,6,256,239],.d [0,42,12,21],.d [2,25,8,12]],.p 1 [.d [14,20,84,218],.d [5,22,26,114],.d [12,186,165,98],.d [2,197,255,234],.p 6 [.d [9,22,13],.d [5,22,114],.d [4,26,63],.d [5,65,22]]],.p 1 [.d [23,6,10,19],.d [8,12,22,26],.p 0 [.p 6 [.d [5,11],.d [8,12],.d [4,7],.d [1,39],.d [8,12]],.d [25,5,11],.d [2,6,20],.d [26,11,20],.d [5,7,11]],.d [2,25,42,12],.d [25,10,195,251]]],.p 23 [.p 2 [.d [12,16,42,194],.d [24,12,6,18],.d [3,24,12,18],.d [1,5,22,16],.d [3,24,12,18],.d [5,22,9,18]],.p 1 [.d [5,26,14,20],.d [3,12,24,98],.d [0,6,12,21],.d [26,201,20,211],.d [2,25,8,12]],.p 2 [.d [15,21,268,61],.d [24,20,53,214],.d [3,24,12,98],.d [1,5,21,15],.d [3,24,12,98],.d [5,9,15,19]],.p 2 [.d [12,16,42,194],.d [21,12,0,6],.d [3,12,16,57],.d [1,5,22,16],.d [3,21,12,27],.d [21,7,193,203]],.p 24 [.d [16,2,12,6],.p 21 [.d [16,5,26],.d [14,193,218],.d [19,5,141],.d [18,22,179],.d [1,2,18]],.d [2,12,18,6],.d [25,61,252,231],.d [22,12,18,50]]],.p 23 [.p 74 [.d [7,13,19,25],.d [72,15,19,25],.d [20,16,59,217],.d [5,26,16,22],.p 19 [.d [17,190,265],.d [111,254,194],.d [20,26,16],.d [14,26,256],.d [24,193,161],.d [26,73,22]]],.p 1 [.d [214,53,266,256],.d [3,26,74,103],.p 26 [.d [74,0,18],.d [2,74,195],.d [23,25,7],.d [24,215,232],.d [1,0,42]],.d [2,25,14,256],.d [6,26,74,22]],.p 74 [.d [7,13,19,25],.d [15,20,72,26],.p 15 [.d [22,7,160],.d [17,26,211],.d [74,17,26],.d [7,144,211],.d [7,18,91]],.d [20,5,15,26],.p 20 [.d [17,190,265],.d [193,158,175],.d [13,19,175],.d [1,193,260]]],.p 24 [.d [21,184,215,232],.d [2,16,74,268],.d [5,16,22,185],.d [16,255,197,216],.d [22,184,16,74]],.p 74 [.p 15 [.d [20,7,136],.d [20,14,211],.d [74,22,18],.d [7,16,20],.d [7,20,91]],.p 72 [.d [6,18,22],.d [73,7,22],.d [1,7,18],.d [2,14,18],.d [7,16,22]],.p 20 [.d [25,7,158],.d [17,190,193],.d [17,21,7],.d [1,18,22]],.d [18,22,78,222],.p 15 [.d [260,17,230],.d [7,22,18],.d [211,13,19],.d [10,17,244]]]],.p 11 [.p 23 [.d [211,18,88,195],.p 1 [.d [26,16,20],.d [3,16,20],.d [6,0,16],.d [26,42,16],.d [9,25,21]],.d [15,19,88,200],.p 24 [.d [16,6,22],.d [2,268,8],.d [5,21,31],.d [21,211,17],.d [22,184,8]],.d [26,22,235,218]],.p 9 [.d [7,23,13,19],.d [12,6,18,22],.d [1,211,14,18],.d [6,7,23,19],.d [6,10,23,19]],.p 3 [.d [23,6,10,0],.d [2,5,23,14],.d [2,8,23,14],.d [5,9,23,19]],.p 9 [.d [6,7,23,124],.d [23,124,217,104],.d [6,23,211,124],.d [7,23,218,124],.p 14 [.p 23 [.d [122,123],.d [1,17],.d [232,21],.d [122,142],.d [123,142]],.d [122,92,104],.d [122,92,104],.d [7,12,122]]],.p 6 [.d [1,88,18,22],.d [88,8,23,193],.p 7 [.d [26,16,198],.d [8,10,23],.d [8,5,23],.d [9,2,23],.d [12,14,23]],.d [3,88,23,238],.d [1,14,63,18]]]]
private noncomputable def cert0part1 : Tree := .p 0 [.p 22 [.p 1 [.d [23,17,227,199],.d [25,8,12,185],.d [6,2,256,239],.d [0,4,157,248],.d [20,6,192,55],.d [3,23,17,103],.p 4 [.d [23,9,197],.d [20,9,193],.d [2,12,178],.d [6,26,20],.d [11,172,247]]],.p 14 [.d [1,24,241,224],.d [20,24,229,212],.d [22,19,6,71],.d [21,108,238,212],.d [6,2,256,239],.d [6,21,17,71]],.p 19 [.d [17,21,4,8],.d [4,8,172,252],.d [17,21,4,8],.d [0,21,12,6],.p 11 [.d [21,12,6],.d [16,12,1],.d [3,16,12],.d [16,20,89],.d [14,8,18]]],.p 14 [.d [21,6,12,154],.p 15 [.d [20,4,8],.d [12,16,1],.d [23,229,238],.d [14,23,8],.d [7,13,16],.d [7,23,17]],.d [177,198,225,246],.p 6 [.d [7,257,175],.d [13,1,7],.d [3,25,7],.d [42,219,227],.d [265,229,41]],.d [6,151,157,206]],.p 14 [.d [21,17,4,8],.d [20,24,229,212],.d [13,17,198,206],.d [6,15,24,130],.d [6,16,20,206]],.p 3 [.d [0,14,4,10],.d [0,14,23,45],.d [0,91,232,243],.d [0,14,4,10]]],.p 19 [.p 25 [.d [20,4,8,14],.p 17 [.d [22,4,8],.d [14,4,8],.d [19,20,4],.d [25,22,12],.d [12,8,26],.d [12,16,26]],.d [22,1,5,16],.d [17,8,183,209],.d [0,20,92,16],.d [3,17,47,220]],.p 24 [.d [22,1,5,18],.d [21,25,8,12],.d [4,25,8,14],.d [22,4,8,18],.d [19,0,76,150],.d [21,25,8,12]],.p 17 [.d [22,4,8,160],.d [14,18,24,1],.d [12,25,260,8],.d [22,1,5,140],.d [25,9,170,34],.d [25,14,24,10]],.p 22 [.d [14,25,181,8],.d [12,25,2,8],.d [20,170,8,207],.d [17,21,4,8],.d [0,3,170,12]],.p 0 [.d [12,25,2,8],.d [20,26,14,193],.d [3,22,26,12],.p 25 [.d [20,17,26],.d [77,91,243],.d [22,26,12],.d [161,1,7],.d [3,26,202]]],.p 11 [.d [24,12,18,1],.d [16,12,188,189],.d [3,18,24,12],.d [8,18,24,121],.d [8,12,18,24]]],.p 19 [.p 24 [.d [22,1,7,16],.d [2,23,6,12],.d [23,2,6,12],.d [22,25,4,16],.d [0,19,48,122],.d [26,5,247,112]],.p 1 [.d [20,2,8,14],.d [25,21,4,8],.p 6 [.d [5,21,9],.d [8,21,12],.d [3,25,7],.d [26,8,14],.d [1,7,266],.d [7,11,21]],.d [0,25,4,21],.d [26,8,12,165],.d [3,21,7,162],.p 2 [.d [4,22,18],.d [3,21,4],.d [0,3,21],.d [21,5,54],.d [4,21,10]]],.p 17 [.d [2,6,256,239],.d [25,14,2,8],.d [12,26,8,56],.d [22,25,4,8],.d [20,16,2,6],.d [14,18,188,8]],.p 22 [.d [17,21,4,8],.d [170,12,8,265],.d [2,12,23,6],.d [17,24,175,7],.d [0,3,21,12]],.p 0 [.d [20,24,14,8],.d [3,24,110,240],.p 24 [.d [22,21,5],.d [26,5,14],.d [21,256,5],.d [22,25,58],.d [202,244,221]]],.p 11 [.d [12,18,2,6],.d [16,12,2,6],.d [3,16,26,12],.d [8,18,121,2],.d [8,12,18,2]]],.p 24 [.p 19 [.d [4,8,14,18],.d [26,20,8,14],.d [22,26,12,151],.d [12,8,209,257]],.p 22 [.d [17,4,8,21],.d [19,2,6,252],.d [14,2,20,8],.d [24,14,25,8],.d [0,3,14,26]],.p 23 [.p 16 [.d [21,6,12],.d [11,1,15],.d [24,23,8],.d [14,204,120],.d [8,150,12],.d [19,11,258]],.p 20 [.d [15,21,6],.d [25,12,21],.d [19,17,6],.d [161,12,6],.d [23,22,251],.d [0,25,168]],.d [22,20,189,222],.d [24,16,204,12],.d [26,255,8,142],.d [4,194,14,64]],.p 23 [.d [4,8,14,18],.d [16,26,20,71],.d [22,16,20,26],.d [16,25,12,190],.d [3,26,16,12]],.p 22 [.p 25 [.d [17,26,8],.d [76,248,226],.d [23,6,12],.d [0,26,20],.d [26,3,12]],.d [19,25,76,8],.d [23,14,210,218],.d [0,3,14,26]],.p 2 [.p 4 [.d [26,8,14],.d [3,23,12],.d [193,72,83],.d [26,193,14]],.d [59,193,203,14],.p 5 [.d [4,21,8],.d [168,236,242],.d [3,25,21],.d [0,6,21],.d [6,21,10]],.d [0,3,22,26],.d [26,203,10,14]]],.p 19 [.p 24 [.d [22,28,6,12],.d [25,12,16,199],.d [23,188,8,12],.d [22,76,16,93],.d [25,2,193,16]],.p 25 [.d [26,17,8,56],.d [1,18,12,87],.d [24,17,6,167],.d [20,77,8,14],.d [26,3,18,12]],.p 25 [.d [20,4,8,14],.d [26,17,46,219],.d [22,202,192,245],.d [26,17,183,8],.d [3,17,191,220]],.p 20 [.d [25,21,4,8],.d [12,22,161,6],.d [25,12,181,8],.d [25,12,181,8],.d [21,25,12,8]],.p 11 [.d [25,4,138,254],.d [16,20,4,10],.d [3,18,14,41],.p 8 [.d [193,16,20],.d [10,16,20],.d [0,29,35],.d [106,202,188],.d [89,120,248]],.d [8,20,4,160]]],.p 3 [.p 19 [.d [22,30,1,16],.d [22,26,32,12],.d [20,32,4,14],.p 30 [.d [31,202,172],.d [12,21,73],.d [2,181,202],.d [3,25,12],.d [4,32,21]],.d [22,11,30,1]],.p 2 [.p 19 [.d [23,32,12],.d [24,207,32],.d [24,20,32],.d [22,12,32],.d [24,65,118]],.d [1,22,69,231],.d [1,22,12,269],.d [4,22,32,168],.d [22,10,42,174]],.p 25 [.d [30,1,22,18],.d [30,22,26,226],.d [1,30,19,142],.d [1,22,30,18]],.p 1 [.d [2,19,23,6],.d [25,39,11,185],.d [6,10,182,259],.d [26,22,219,227],.d [2,32,19,213]]],.p 19 [.p 24 [.d [22,2,6,12],.d [26,84,158,71],.d [1,5,253,236],.d [22,25,76,16],.d [2,16,202,217]],.p 26 [.d [24,1,7,18],.d [25,14,41,256],.d [25,12,21,62],.d [2,93,18,12],.d [1,5,18,14]],.p 20 [.d [1,5,158,244],.d [25,61,204,14],.d [17,202,21,87],.d [1,17,7,13],.d [22,1,7,67]],.p 22 [.d [17,1,5,244],.p 24 [.d [26,5,256],.d [21,256,5],.d [22,17,58],.d [1,82,98]],.p 20 [.d [172,267,7],.d [158,172,182],.d [15,202,42],.d [161,1,12]],.d [24,17,1,7]],.p 11 [.d [8,14,18,4],.p 16 [.d [21,12,6],.d [18,14,1],.d [21,181,7],.d [8,138,4],.d [204,13,17]],.d [3,8,18,12],.d [18,61,121,40],.d [61,243,40,155]]]]
private noncomputable def cert0part2 : Tree := .p 2 [.p 22 [.p 4 [.d [23,6,10,19],.d [2,6,15,19],.d [24,6,10,177],.d [3,1,12,24],.d [2,6,15,19],.d [5,26,232,254],.d [5,11,15,21]],.p 0 [.d [14,25,4,10],.d [2,6,256,239],.d [19,4,10,142],.d [24,1,14,10],.d [3,22,2,12],.d [24,8,14,20]],.p 4 [.p 23 [.d [15,5,26],.d [21,5,255],.d [22,15,195],.d [21,24,6],.d [18,6,12],.d [3,1,12]],.p 2 [.d [0,6,10],.d [21,171,5],.d [22,3,0],.d [4,55,47],.d [1,24,7]],.p 24 [.d [19,6,10],.d [0,6,10],.d [21,6,10],.d [22,17,6],.d [19,0,252],.d [4,2,5]],.d [3,1,12,24],.p 2 [.d [0,12,6],.d [1,12,177],.d [3,22,0],.d [42,229,239]],.d [59,195,259,107],.d [24,42,232,95]],.p 14 [.d [19,23,6,10],.d [19,15,5,9],.d [11,21,15,5],.d [6,19,23,10],.d [6,19,23,10]],.d [14,19,25,4,10],.d [3,2,14,127,167]],.p 0 [.p 22 [.p 4 [.d [23,5,17],.d [2,6,12],.d [26,10,20],.d [3,1,7],.d [2,24,12],.d [5,232,156],.d [5,11,26]],.p 19 [.d [17,21,4],.d [4,10,20],.d [17,21,4],.d [0,21,12],.d [11,21,5]],.p 14 [.d [21,15,4],.d [15,5,9],.d [11,7,23],.d [6,23,10],.d [6,15,130]],.d [14,20,24,10],.d [3,0,2,14]],.p 19 [.d [25,4,10,14],.d [24,6,10,152],.d [24,20,6,10],.d [22,21,12,6],.d [0,14,4,10],.d [24,11,7,160]],.p 24 [.d [19,4,10,142],.d [26,30,226,236],.d [23,6,10,261],.d [22,25,76,10],.p 2 [.d [4,203,10],.d [26,168,203],.d [0,3,22],.p 9 [.d [71,230],.d [11,211],.d [10,142],.d [1,203],.d [4,11],.d [16,17]]]],.p 19 [.d [24,1,7,158],.d [25,21,4,10],.d [25,193,244,254],.d [22,21,12,6],.d [11,20,26,5]],.p 3 [.d [2,22,6,12],.d [22,4,64,168],.d [2,22,32,12]],.p 19 [.d [24,8,12,265],.d [8,4,14,18],.d [20,26,8,14],.d [22,21,8,12],.d [8,12,209,257]]],.p 1 [.p 21 [.d [23,5,9,19],.d [14,26,5,20],.d [13,19,23,9],.d [265,5,9,248],.d [14,20,24,10],.d [2,1,14,19]],.p 25 [.d [20,26,5,9],.p 0 [.d [20,24,9],.p 9 [.d [6,10],.d [11,251],.d [253,110],.d [1,6],.d [2,7],.d [11,4],.d [10,251]],.d [1,25,20],.d [2,3,22],.d [5,19,9]],.d [22,5,26,9],.d [23,5,9,19],.d [1,0,266,10],.d [3,6,170,128]],.p 0 [.d [25,12,199,195],.d [20,6,24,10],.d [25,193,204,14],.d [2,3,22,12],.d [25,19,199,211]],.p 2 [.d [3,0,21,9],.d [4,55,33,142],.d [199,12,176,250]],.d [3,44,265,85,256],.p 8 [.p 6 [.d [9,13,19],.d [3,25,191],.d [4,91,185],.d [108,238,244]],.p 5 [.d [0,25,216],.d [4,15,19],.d [2,4,183],.d [3,6,25],.d [0,8,82],.d [86,55,223]],.p 9 [.d [6,206,10],.d [11,5,17],.d [2,7,11],.d [4,10,110],.d [10,247,260]],.d [0,86,107,195],.d [3,11,194,223],.p 5 [.d [0,25,10],.d [4,86,16],.d [2,4,13],.d [3,50,29],.p 15 [.d [223,13],.d [35,16],.d [23,91],.d [23,35],.d [86,12],.d [10,91]]]]],.p 1 [.p 4 [.d [24,6,10,20],.d [23,6,10,19],.d [1,3,12,98],.d [2,23,12,42],.d [23,19,78,222],.d [23,5,11,173]],.p 21 [.d [4,25,10,16],.d [4,14,25,10],.d [4,13,19,25],.p 22 [.d [14,4,25],.d [19,4,25],.d [20,177,5],.d [178,233,223],.d [2,3,0]],.d [14,19,23,5]],.p 0 [.d [21,25,4,10],.d [20,26,10,14],.d [25,21,4,10],.d [2,3,22,26],.d [25,19,199,211]],.p 3 [.d [2,0,21,42],.p 25 [.d [20,26,64],.d [0,21,64],.d [22,188,64],.d [21,82,228]],.d [42,21,268,12]],.p 4 [.d [23,9,5,19],.d [26,206,257,214],.d [2,26,8,12],.d [6,74,176,250],.d [26,78,222,257]]],.p 3 [.p 1 [.d [0,21,6,10],.d [0,23,10,14],.d [22,199,12,186],.d [0,23,9,173]],.p 0 [.d [4,25,64,14],.d [22,4,64,168],.d [22,26,82,228],.d [1,22,4,64],.d [5,22,168,212]],.p 0 [.d [4,8,14,20],.d [22,4,8,168],.d [22,4,43,108],.d [1,22,30,11],.d [22,77,208,168]]],.p 24 [.p 55 [.p 53 [.d [4,5,14],.d [17,219,227],.d [4,269,8],.d [0,6,12],.d [6,236,253]],.p 54 [.d [16,216,224],.p 8 [.d [5,11],.d [53,0],.d [54,1],.d [3,55],.d [6,16]],.d [1,8,14],.d [4,11,82],.d [6,253,247]],.p 11 [.d [54,18,74],.d [3,55,8],.d [54,4,13],.d [122,224,130],.d [19,199,104]],.d [3,11,200,240],.p 5 [.d [0,200,13],.d [4,13,17],.d [17,219,227],.d [3,60,40],.d [0,8,53]],.p 12 [.d [254,216,149],.d [4,5,15],.d [17,19,199],.d [4,11,127],.d [53,235,257]]],.p 4 [.d [26,55,14,203],.d [3,1,12,98],.d [53,23,19,218],.d [26,42,95,257]],.p 0 [.d [22,55,6,174],.d [24,26,5,14],.d [1,19,30,142],.d [19,25,199,211]],.p 21 [.d [23,19,55,6],.d [26,16,55,201],.d [1,16,55,34],.d [23,168,141,55],.d [22,16,55,6]],.p 22 [.d [260,200,147,88],.d [36,200,14,64],.d [21,203,12,212],.d [170,23,14,55]],.p 0 [.d [22,26,168,55],.d [1,258,55,244],.p 5 [.d [4,8,142],.d [26,206,13],.d [3,25,53],.d [188,201,8]]]],.p 4 [.p 24 [.d [26,5,9,257],.d [0,9,187,257],.d [5,26,9,257],.d [22,187,5,9],.d [0,23,6,12]],.p 9 [.p 7 [.d [10,19,63],.d [4,26,199],.d [0,212,227],.d [74,142,236]],.p 11 [.d [10,6,16],.d [3,10,14],.d [4,9,114],.d [80,124,233],.d [199,14,18]],.p 10 [.d [7,211,201],.d [11,74,250],.d [3,11,8],.d [5,229,239],.d [12,199,18]],.d [1,8,14,203],.d [4,11,12,202],.p 6 [.d [1,26,16],.d [5,94,17],.d [3,5,16],.d [4,60,41],.d [11,14,239]]],.p 3 [.d [7,23,214,19],.d [1,5,11,177]],.p 26 [.d [5,21,72,114],.d [1,5,253,236],.d [23,5,72,171],.d [24,72,196,114]],.p 7 [.p 9 [.d [5,253,236],.d [11,5,17],.d [1,11,5],.d [11,211,17]],.d [10,63,171,141],.d [0,220,110,235],.p 5 [.d [0,12,212],.d [8,260,238],.d [3,63,82],.d [6,64,33]]]]]
private noncomputable def cert0part3 : Tree := .p 0 [.p 2 [.p 22 [.p 4 [.d [23,6,12],.d [2,6,12],.d [5,15,21],.d [3,1,12],.d [2,5,15],.d [24,53,20],.d [11,24,15]],.p 19 [.d [17,4,138],.d [21,6,12],.d [17,181,6],.d [0,12,6],.d [11,24,20]],.p 14 [.d [15,181,6],.d [21,15,4],.d [11,21,15],.d [6,21,154],.d [6,15,21]],.d [21,25,232,215]],.p 0 [.d [5,14,20,26],.d [24,7,253,262],.p 25 [.d [20,26,14],.p 31 [.d [30,14],.d [6,207],.d [32,207],.d [6,26],.d [2,10],.d [51,15]],.d [22,24,1],.d [1,18,31],.d [3,26,30]],.d [5,20,26,14]],.p 1 [.d [21,6,12,183],.p 20 [.d [25,9,13],.d [12,26,137],.d [19,25,9],.d [12,21,25],.d [22,12,23],.d [0,1,12]],.d [0,228,269,232],.d [2,20,26,14],.d [3,4,20,14],.p 20 [.p 8 [.d [6,193],.d [206,10],.d [9,13],.d [0,206],.d [3,62],.d [251,110]],.d [25,8,12],.d [19,8,142],.d [21,12,251],.d [22,23,12]]],.p 1 [.p 4 [.d [24,199,12],.d [23,5,14],.d [3,1,12],.d [2,23,5],.d [53,183,256],.d [23,11,197]],.d [21,25,215,232],.d [0,21,199,12],.d [3,20,26,14],.d [4,20,8,14]],.p 5 [.p 0 [.d [24,77,14],.d [1,232,245],.d [5,20,206]],.d [24,20,212,229],.d [24,8,14,20],.d [3,24,12,182],.d [0,53,170,218],.d [6,24,55,20]],.p 4 [.d [24,10,6,20],.p 5 [.d [0,9,170],.d [8,14,20],.d [3,25,9],.d [0,7,45],.d [6,232,254]],.d [3,1,7,177],.d [26,10,14,20],.p 7 [.d [9,20,220],.d [6,232,254],.d [0,197,8],.d [12,6,121]]]],.p 22 [.p 2 [.d [22,213,269,234],.d [5,19,15,68],.d [1,5,19,15],.d [1,5,19,15],.d [19,200,15,88],.d [4,10,19,25]],.p 5 [.p 14 [.d [19,25,7],.d [19,25,9],.d [22,6,206],.d [11,21,7],.d [6,12,21],.d [6,19,206]],.d [4,8,14,25],.d [2,24,6,12],.d [3,14,169,41],.d [0,4,8,14],.d [4,25,10,14]],.p 2 [.d [0,21,6,12],.d [5,21,9,68],.d [1,24,208,232],.p 21 [.d [14,25,227],.d [19,200,212],.d [1,197,12],.d [20,6,252],.d [24,262,199]],.d [4,21,10,25]],.p 2 [.d [0,14,23,80],.d [14,19,182,61],.d [1,14,19,5],.d [19,15,200,88],.d [181,5,14,20]],.p 2 [.d [0,14,187,232],.d [14,19,1,5],.d [1,14,19,5],.p 24 [.d [6,12,16],.d [4,19,14],.d [170,23,14],.d [0,26,14]],.d [4,14,19,10]]],.p 22 [.p 19 [.d [6,12,267,192],.p 17 [.d [25,4,15],.d [10,4,21],.d [19,20,4],.d [22,25,12],.d [12,155,6],.d [10,261,4]],.p 20 [.d [26,82,230],.d [17,26,232],.d [261,15,4],.d [18,21,4],.d [22,260,6],.d [0,25,15]],.d [22,14,267,210],.d [0,181,17,6],.d [17,26,138,227]],.p 2 [.d [1,14,24,232],.d [1,14,24,232],.d [14,169,210,218],.d [4,10,14,169]],.p 21 [.p 14 [.d [4,233,250],.d [11,7,93],.d [6,138,206],.d [6,156,232]],.p 19 [.d [24,158,6],.d [17,262,4],.d [0,24,12],.d [16,12,6]],.p 1 [.d [25,265,12],.d [2,262,62],.d [0,25,4],.d [2,21,199],.d [3,26,20],.d [26,20,8]],.p 20 [.d [266,233,256],.d [262,13,254],.d [19,13,197],.d [22,262,158],.d [0,182,12]],.p 23 [.d [18,24,6],.d [16,6,12],.d [22,20,179],.d [181,18,262],.d [3,179,260]],.p 2 [.d [42,229,239],.d [1,24,5],.d [1,10,75]]],.p 14 [.d [19,23,7,13],.d [15,33,9,179],.d [11,7,20,93],.d [6,206,244,254],.d [7,19,23,54]],.p 14 [.d [19,25,4,13],.d [24,25,228,232],.d [11,24,25,7],.d [6,19,206,116],.d [6,36,156,232]]],.p 2 [.p 26 [.p 19 [.d [24,207,253],.d [17,207,199],.d [22,21,12],.d [12,16,6]],.p 24 [.d [19,23,6],.d [16,6,12],.d [22,25,168],.d [2,5,23]],.d [25,21,210,231],.d [25,207,21,223],.p 2 [.p 93 [.d [5,32],.d [206,230],.d [3,25],.d [1,8],.d [9,13]],.d [24,1,5],.d [77,40,14]],.p 21 [.d [151,227,217],.d [1,67,7],.d [18,175,7],.d [19,22,7],.d [23,24,14]]],.p 22 [.d [24,1,224,241],.d [181,1,252,231],.d [181,14,20,207],.p 14 [.d [21,25,9],.d [25,206,230],.d [11,25,74],.d [6,139,206],.d [6,12,16]]],.p 22 [.d [1,24,224,241],.d [19,1,60,252],.d [181,1,99,241],.d [1,14,197,232]],.p 22 [.p 5 [.d [4,254,241],.d [26,8,12],.d [3,25,12],.d [0,27,53],.d [6,64,120]],.d [19,30,252,212],.d [5,14,26,20],.d [24,5,14,200]],.p 22 [.d [24,9,265,248],.d [267,10,6,172],.d [181,14,10,20],.d [4,14,25,10]]],.p 2 [.p 19 [.d [25,21,210,231],.d [24,1,12,18],.d [25,204,254,206],.d [24,158,6,248],.d [24,11,20,160]],.p 22 [.d [19,25,9,15],.d [25,21,228,232],.d [19,182,15,9],.p 19 [.d [14,167,232],.d [24,14,20],.d [24,139,223],.d [24,17,11]]],.p 22 [.d [19,25,4,15],.d [25,204,206,254],.d [19,182,14,4],.d [24,20,229,212]],.d [24,30,20,212,229],.p 1 [.d [22,31,186,102],.d [22,26,216,44],.d [3,22,31,168],.d [4,22,216,168]]],.p 2 [.p 5 [.p 19 [.d [8,17,21],.d [24,207,8],.d [24,12,8],.d [22,8,254],.d [24,11,265]],.d [7,24,13,253],.d [2,8,19,142],.d [3,24,7,202],.d [24,6,64,120]],.p 22 [.d [1,5,19,15],.p 1 [.d [5,20,180],.d [25,21,7],.d [2,26,8],.d [3,21,267],.d [21,5,206]],.d [19,1,5,14],.d [19,25,14,8]],.p 1 [.d [22,5,26,168],.d [22,8,12,186],.d [3,22,26,12],.d [22,26,5,9]],.p 22 [.p 24 [.d [199,12,16],.d [4,19,8],.d [19,23,53],.d [22,25,53]],.d [24,8,12,265],.d [181,14,20,8],.d [19,25,14,8]],.p 5 [.d [22,10,6,168],.d [4,22,10,168],.d [3,22,82,269],.d [4,22,8,168]]]]
private noncomputable def cert0part4 : Tree := .p 1 [.p 6 [.p 1 [.d [2,25,19,225],.p 0 [.d [20,14,26],.d [25,19,61],.d [2,19,130],.d [58,12,265],.d [5,19,212]],.d [2,25,14,256],.d [6,68,21,12]],.p 5 [.d [0,12,209,257],.d [4,8,14,20],.d [4,39,13,19],.d [3,6,25,12],.d [0,83,53,260],.p 63 [.d [7,21,127],.d [64,227,244],.d [1,6,64],.d [64,227,244]]],.p 7 [.d [0,21,228,232],.d [5,9,265,256],.p 8 [.d [11,15,21],.d [7,0,21],.d [1,6,10],.d [3,62,61],.d [9,13,19]],.d [6,4,185,173],.d [212,0,12,21],.d [39,19,225,233],.p 14 [.d [9,13,19],.d [9,21,135],.d [22,9,148],.d [6,212,199],.d [15,21,117]]],.d [3,5,65,20,91],.p 4 [.p 23 [.d [7,16,20],.d [7,260,255],.d [7,16,20],.d [25,26,14]],.d [1,7,263,253],.d [5,26,14,20],.d [5,2,14,20],.d [65,26,91,20]],.p 1 [.d [4,63,91,20],.d [25,63,91,30],.d [2,63,91,20]],.p 65 [.d [63,9,265,256],.p 64 [.d [63,79,18],.d [9,241,263],.d [9,7,18],.d [5,13,19],.d [97,132,250]],.d [4,13,44,19],.p 13 [.d [256,116,266],.d [14,224,258],.d [12,243,154],.d [5,64,133],.d [63,12,18]]]],.p 23 [.p 25 [.p 20 [.d [13,17,26],.d [0,22,12],.d [15,26,235],.d [12,18,251],.d [23,22,12],.d [1,0,12]],.d [0,18,14,211],.d [22,18,12,58],.p 23 [.d [4,15,19],.d [22,34,153],.d [24,176,12]],.d [1,0,18,12],.d [3,5,18,14]],.p 4 [.d [1,14,59,263],.p 5 [.d [0,260,208],.d [6,68,19],.d [4,2,25],.d [3,6,24],.d [0,63,14],.d [25,12,181]],.d [2,78,255,234],.d [6,59,74,195],.p 11 [.d [211,14,197],.d [9,18,24],.d [3,61,9],.d [62,68,219],.d [9,18,24]]],.p 22 [.p 20 [.d [15,25,185],.d [12,257,49],.d [22,0,12],.p 25 [.d [0,260],.d [22,17],.d [23,183],.d [20,0],.d [3,38]],.d [175,12,19],.d [1,0,12]],.p 0 [.d [15,181,38],.d [2,15,25],.d [181,15,25],.d [1,20,14],.d [25,185,15]],.d [2,15,19,25],.p 15 [.d [182,185,13],.d [20,206,10],.d [14,20,26],.d [20,8,26],.d [20,10,26]],.d [14,36,207,45]],.p 184 [.p 20 [.d [15,268,190],.d [22,0,164],.d [164,24,14],.d [12,185,16],.d [1,184,164]],.d [0,260,122,208],.d [22,185,16,12],.d [1,0,16,173],.d [3,24,6,64]],.p 18 [.p 25 [.d [0,209,12],.d [22,209,34],.d [1,0,260],.d [3,20,5]],.d [207,190,261,240],.p 11 [.d [260,8,255],.d [3,68,8],.d [4,10,19],.d [62,10,124],.d [18,16,12]],.p 20 [.d [21,260,239],.d [21,0,12],.d [21,235,244],.d [1,25,19]],.d [10,255,260,142],.p 11 [.d [138,227,221],.d [3,68,10],.d [4,16,206],.d [16,62,12]]]],.p 2 [.p 4 [.d [22,26,213,234],.d [23,5,9,19],.d [2,23,5,14],.d [23,53,19,214],.d [22,78,186,234]],.p 0 [.d [22,26,228,82],.d [23,5,19,9],.d [24,207,265,228],.d [1,25,4,19],.d [4,19,8,142]],.d [1,21,12,212,183],.p 23 [.d [5,54,15,19],.d [26,206,259,214],.d [22,268,54,61],.d [21,42,215,232],.d [26,25,215,232]],.p 4 [.d [26,10,36,14],.d [23,6,10,19],.d [26,74,98,184],.d [7,23,19,218]]],.p 0 [.p 22 [.d [68,185,254,70],.d [2,23,6,12],.d [19,180,6,130],.p 20 [.d [182,199,227],.d [15,213,221],.d [182,19,14],.d [182,21,12]],.d [6,36,156,232]],.p 20 [.d [23,19,42,211],.d [25,12,62,167],.d [23,17,42,211],.d [174,12,19,6],.d [12,182,62,192]],.p 2 [.d [22,42,207,215],.d [1,25,21,43],.d [4,25,19,216],.d [25,44,216,19]],.p 25 [.d [6,24,12,18],.d [20,77,212,229],.d [20,24,42,229],.d [3,20,26,30]],.d [25,19,61,206,226]],.p 2 [.p 22 [.d [42,207,15,36],.d [0,20,42,180],.d [21,42,12,250],.d [20,14,192,77],.d [23,19,42,130]],.p 0 [.d [22,42,168,215],.d [25,21,199,12],.d [21,42,215,232],.d [5,19,23,226]],.p 4 [.d [42,12,176,250],.d [23,42,19,215],.d [23,53,193,218],.d [26,42,36,211]],.p 21 [.d [23,42,10,19],.p 23 [.d [42,10,16],.d [4,24,10],.d [22,42,10],.d [21,24,42],.d [26,25,44]],.d [26,20,44,165],.d [22,77,42,254],.d [26,14,33,10]]],.p 23 [.p 8 [.d [6,61,15,19],.p 9 [.d [6,10,16],.d [8,65,31],.d [206,18,230],.d [2,12,16],.d [4,10,110],.d [10,206,19]],.p 11 [.d [10,19,83],.d [3,8,62],.d [4,9,15],.d [62,13,86],.d [16,224,130]],.d [0,9,15,85],.d [3,62,61,105],.p 9 [.d [62,206,18],.d [10,247,260],.d [2,10,192],.d [11,206,75],.d [16,12,123]]],.p 4 [.p 26 [.d [21,5,9],.d [2,0,14],.d [23,25,7],.d [0,214,236],.d [4,6,19]],.d [2,8,259,255],.d [6,74,195,154],.d [26,11,192,91]],.p 20 [.p 22 [.d [15,9,260],.d [20,0,9],.d [2,21,206],.d [21,63,108],.d [25,192,14]],.d [25,15,9,167],.d [15,38,9,30],.p 22 [.p 8 [.d [6,61],.d [15,9],.d [11,251],.d [0,192],.d [3,62],.d [15,135]],.d [2,15,172],.d [172,15,171],.d [25,15,192]],.d [22,12,18,8]],.p 21 [.p 192 [.p 16 [.d [11,17],.d [9,15],.d [8,14],.d [8,9]],.d [0,20,22],.d [22,184,8],.d [0,197,206],.d [2,8,19]],.d [185,164,192,14],.d [2,22,16,206],.d [20,24,141,8],.d [22,268,8,12]],.p 25 [.d [20,26,8,14],.d [26,5,9,163],.d [22,26,8,12],.d [3,6,18,211]]]]
private noncomputable def cert0part5 : Tree := .p 4 [.p 23 [.p 5 [.d [0,12,209,257],.d [4,25,15,19],.d [6,12,24,18],.d [4,25,260,215],.d [0,63,82,18],.d [24,64,14,38]],.p 1 [.d [6,12,268,264],.d [4,25,21,228],.d [69,268,264,231],.d [2,25,14,256],.d [6,25,21,12]],.p 22 [.p 5 [.d [0,12,209],.d [4,25,19],.d [6,12,24],.d [4,260,25],.d [0,63,82],.d [24,64,20]],.p 0 [.p 15 [.d [20,14],.d [63,64],.d [206,216],.d [63,12],.d [64,14]],.d [2,15,25],.d [5,15,19],.d [1,20,30],.d [25,181,15]],.d [2,15,19,25],.d [196,211,233,256],.d [14,20,5,26]],.p 184 [.d [20,5,16,185],.p 0 [.d [20,22,16],.d [2,16,12],.d [265,232,242],.d [184,20,181],.d [5,185,16]],.d [1,5,169,137],.d [22,5,185,16],.d [1,0,260,239]],.p 5 [.d [25,190,232,243],.d [4,18,14,84],.d [6,24,12,18],.d [4,260,39,240],.d [0,63,82,18],.p 24 [.d [239,96,230],.d [2,22,235],.d [22,25,64],.d [0,207,13]]]],.p 1 [.p 23 [.d [2,25,12,16],.d [2,15,25,19],.d [2,184,16,12],.d [2,18,69,14]],.p 2 [.d [6,22,12,186],.p 0 [.d [22,6,12],.d [25,6,19],.d [24,26,9],.d [1,25,30],.d [6,19,130]],.d [1,21,69,219],.d [4,36,216,253],.d [26,64,70,259]],.p 0 [.d [39,69,264,243],.d [25,2,19,225],.d [5,20,26,9],.d [2,49,20,14],.d [2,19,63,96]],.p 25 [.d [20,26,5,44],.d [0,21,228,232],.d [188,5,22,44],.d [23,5,44,19]],.p 2 [.d [6,25,21,12],.d [0,6,229,239],.d [4,25,63,14],.d [6,25,64,19]]],.p 25 [.p 7 [.d [2,0,14,18],.p 6 [.d [1,37,214],.d [5,9,18],.d [4,7,26],.d [1,63,17],.d [65,14,45]],.d [63,64,14,20],.d [4,6,197,255],.d [0,63,14,18],.d [2,64,98,20],.p 12 [.p 227 [.d [14,18],.d [20,128],.d [6,9],.d [4,51],.d [12,69],.d [65,111]],.d [64,9,20],.p 15 [.d [14,112],.d [23,154],.d [23,22],.d [63,220],.d [64,17]],.d [4,51,9],.d [64,69,227]]],.p 5 [.d [0,211,14,209],.d [4,0,214,260],.p 63 [.d [7,24,127],.d [65,24,215],.d [1,215,24],.d [24,83,127]],.d [0,12,228,209]],.p 1 [.d [23,42,19,215],.d [25,0,6,260],.p 2 [.d [42,22,186],.d [0,42,21],.d [4,5,24],.d [42,21,64]],.d [38,216,258,237]],.p 22 [.p 24 [.d [53,156,232],.d [22,2,148],.d [23,19,206],.d [0,207,15],.d [4,2,5]],.d [0,14,45,209],.d [189,264,222,243],.p 24 [.d [19,206,266],.d [180,17,206],.d [0,19,128],.d [4,2,5]],.d [24,20,257,7]],.p 23 [.p 26 [.d [18,7,261],.d [37,2,14],.d [37,24,219],.d [48,2,264],.d [4,6,19]],.d [48,175,207,14],.d [175,26,239,229],.d [24,18,222,230]],.p 1 [.d [23,38,216,237],.p 0 [.d [38,2,14],.d [130,256,98],.d [2,20,14],.d [26,2,20]],.d [0,6,211,173]]],.p 2 [.p 22 [.p 12 [.d [25,13,19],.d [64,25,19],.d [15,25,21],.d [4,65,17],.d [5,64,19],.d [206,17,260]],.d [30,14,48,232],.p 12 [.d [197,13,160],.d [64,25,54],.d [20,171,151],.d [4,65,206],.d [5,64,186],.d [14,15,262]],.p 23 [.d [14,19,182],.d [1,14,19],.d [181,14,20],.d [21,236,223]],.p 24 [.p 14 [.d [232,241],.d [6,21],.d [6,65],.d [53,138],.d [17,21]],.d [5,19,25],.d [23,170,14],.d [0,14,59]]],.p 0 [.d [36,253,94,262],.d [5,19,142,218],.p 25 [.d [7,20,156],.d [1,59,12],.d [24,22,7],.d [26,23,12],.d [0,30,1]],.d [24,1,31,253],.d [5,24,26,83]],.p 1 [.d [26,12,36,257],.d [6,21,12,268],.p 0 [.d [22,26,12],.d [5,25,21],.d [12,176,250],.d [5,24,26]],.d [6,25,21,12]],.p 7 [.d [6,64,195,154],.d [9,25,15,19],.d [4,6,64,24],.d [0,63,64,98],.d [72,197,114,195]]],.p 5 [.p 0 [.d [22,74,190,166],.d [2,6,74,181],.p 6 [.d [26,7,263],.d [5,32,14],.p 72 [.d [63,65],.d [217,239],.d [6,1],.d [2,7],.d [74,16]],.d [1,63,74],.d [7,73,126]],.d [1,31,181,154],.d [5,24,26,83]],.p 25 [.d [63,74,209,257],.d [1,7,260,13],.d [24,197,211,14],.d [23,63,19,217],.d [1,0,209,74]],.p 0 [.d [6,22,222,174],.d [2,6,19,130],.d [6,197,74,181],.d [6,188,232,254]],.p 6 [.d [1,7,13,260],.d [25,64,120,185],.d [1,63,59,91],.d [7,25,225,260]]],.p 5 [.p 65 [.d [211,0,14,209],.d [9,24,13,38],.d [0,107,125,209],.d [0,88,260,238]],.p 6 [.d [1,65,209,265],.d [25,65,208,99],.d [1,65,91,37],.d [9,103,203,262]],.p 0 [.d [63,197,181,217],.d [2,63,25,19],.d [7,24,26,65],.d [1,7,65,174]],.p 12 [.d [25,9,15,19],.p 65 [.d [63,88,197],.d [64,25,260],.d [6,197,254],.d [13,197,255]],.p 64 [.d [63,97,25],.d [223,25,236],.d [97,65,25],.d [65,225,25]],.d [7,65,197,160]]]]
private noncomputable def cert0part6 : Tree := .p 11 [.p 4 [.p 23 [.d [6,10,195,251],.d [1,10,16,34],.d [22,6,10,16],.p 6 [.d [1,10,260],.d [8,185,214],.d [185,233,107],.d [4,10,14],.d [1,8,91],.d [11,185,72]],.d [16,25,10,93]],.p 1 [.d [23,2,6,12],.d [2,25,12,16],.d [25,2,6,12],.d [42,10,16,77],.d [8,9,259,255]],.p 5 [.d [0,6,10,16],.p 8 [.d [9,13,19],.d [5,0,9],.d [1,7,104],.d [9,15,19]],.d [4,2,267,246],.d [8,0,260,238],.p 6 [.d [1,214,37],.p 12 [.d [105,19],.d [214,96],.d [13,17],.d [4,70],.d [71,120]],.d [4,73,26],.d [8,1,74],.d [73,72,53]]],.p 2 [.d [22,6,10,16],.d [0,6,10,16],.d [1,5,257,244],.d [5,269,231,252]],.p 72 [.d [6,74,197,16],.p 7 [.d [2,0,14],.d [8,10,26],.d [5,87,36],.d [2,72,10],.d [74,26,16]],.d [6,74,48,16],.d [2,74,190,16],.d [7,218,59,230]],.p 11 [.p 6 [.d [1,59,13],.d [5,219,18],.d [9,53,13],.d [1,8,9],.p 11 [.z]],.p 10 [.d [80,7,124],.d [9,13,124],.d [2,9,13],.d [5,12,122],.d [148,158,165]],.p 6 [.d [1,10,14],.d [5,219,18],.d [88,53,18],.d [1,8,9]]]],.p 8 [.p 5 [.d [0,4,14,18],.p 219 [.d [6,25,19],.d [0,2,14],.d [2,10,232],.d [11,6,214],.p 12 [.d [13,19],.d [10,214],.d [116,139],.d [11,88],.d [5,10]],.d [8,13,217]],.d [2,12,18,181],.d [8,0,4,14],.d [4,10,13,19]],.p 10 [.d [42,215,207,149],.d [2,6,12,18],.d [5,6,116,19],.d [13,17,79,207]],.p 5 [.d [6,82,18,84],.d [0,6,235,257],.d [0,6,82,18],.d [10,0,4,14]],.p 1 [.d [23,104,9,19],.d [89,25,86,251],.p 2 [.d [22,104,186],.d [0,86,227],.d [1,27,21],.d [5,206,268],.d [10,86,19]],.d [0,4,104,250],.d [2,69,14,18]],.p 6 [.d [1,15,37,214],.p 7 [.d [0,2,224],.d [5,9,15],.d [6,89,90],.d [10,2,232],.d [4,91,18]],.p 7 [.d [0,224,2],.d [5,26,91],.d [10,2,91],.p 26 [.d [236,259],.d [4,23],.d [23,25],.d [0,18],.d [51,1]]],.p 11 [.d [9,13,124],.d [4,13,248]]]],.p 8 [.p 5 [.d [0,10,14,48],.d [4,10,33,142],.d [4,10,83,19],.d [8,0,88,260],.p 12 [.d [13,9,19],.d [10,33,142],.d [9,34,256],.d [96,116,19]]],.p 6 [.d [1,207,14,263],.p 15 [.p 12 [.d [4,13],.d [10,54],.d [13,17],.d [10,5],.d [7,13]],.p 14 [.d [13,22],.d [21,17],.d [11,6],.d [12,15],.d [9,22]],.p 23 [.d [1,235],.d [4,206],.d [15,22],.d [164,24],.d [25,235]],.d [22,47,34],.d [12,14,206],.d [8,236,13],.d [10,224,18]],.d [4,44,15,19],.d [8,1,79,19],.d [11,9,13,206]],.p 5 [.d [10,6,195,251],.d [0,4,10,14],.d [4,81,0,14],.d [0,12,6,239]],.p 10 [.p 9 [.d [4,110,251],.d [6,206,17],.d [10,1,7],.d [1,12,106]],.p 9 [.d [4,110,253],.d [6,2,19],.d [1,7,106]],.d [5,104,1,19],.p 1 [.d [110,256,183],.d [6,25,105],.d [9,69,2],.d [0,85,105],.d [2,105,192]]],.p 6 [.d [1,10,16,37],.d [10,206,19,83],.d [4,10,91,185],.d [11,224,110,239]]],.p 4 [.p 8 [.d [6,5,23,124],.d [13,23,206,124],.d [5,206,23,124],.d [6,10,23,124],.d [23,107,82,197]],.p 1 [.d [23,2,8,12],.d [6,2,25,12],.d [25,2,8,12],.d [43,44,26,257],.d [6,2,104,124]],.p 5 [.d [0,10,203,262],.p 6 [.d [1,219,124],.d [9,224,236],.d [4,69,51],.d [1,8,9]],.d [4,70,2,13],.d [0,81,83,260],.p 8 [.d [10,223,241],.d [70,12,48],.d [13,71,124]]],.p 2 [.p 5 [.d [24,80,82],.d [70,10,22],.d [0,81,83],.d [8,33,142]],.p 5 [.d [80,25,82],.d [70,0,10],.d [24,81,83],.d [0,8,96]],.d [1,5,257,244],.d [5,9,114,269]],.p 6 [.d [1,87,263,253],.p 5 [.d [25,219,107],.d [8,0,82],.d [13,7,38]],.d [87,88,204,259],.d [1,9,13,124]]],.p 4 [.p 6 [.d [1,10,14,24],.d [10,23,14,197],.d [8,23,88,238],.d [4,87,14,23],.d [1,10,14,24]],.p 1 [.d [23,2,6,12],.d [2,8,25,12],.d [6,25,2,12],.d [42,10,16,77],.d [2,12,153,165]],.p 5 [.d [0,6,10,16],.p 10 [.d [8,14,18],.d [9,12,18],.d [9,2,13],.d [5,12,118],.d [13,7,17]],.d [4,2,8,260],.d [70,0,81,16],.d [8,12,201,18]],.d [2,70,12,18,181],.p 8 [.d [5,6,222,18],.d [16,59,224,130],.d [5,14,18,36],.d [6,10,106,197],.d [7,190,133,257]]]]
private noncomputable def cert0part7 : Tree := .p 3 [.p 0 [.p 1 [.d [21,25,215,232],.d [6,20,16,77],.d [4,25,251,229],.p 0 [.d [25,9,61],.d [2,23,12],.d [19,9,23],.d [3,22,9],.d [8,23,12]],.d [20,14,38,50],.d [3,4,20,14],.d [6,20,211,229]],.p 19 [.d [22,5,9,174],.d [16,22,1,5],.d [16,22,1,5],.p 12 [.d [20,16,5],.d [4,16,86],.d [17,5,21],.d [11,4,21],.d [9,13,24],.d [5,9,15]],.d [0,151,12,66],.d [11,22,1,5]],.p 19 [.p 22 [.d [24,1,7],.d [14,25,127],.d [19,2,25],.d [14,24,20],.d [14,57,23],.d [0,3,14]],.d [16,22,1,7],.d [16,22,1,7],.d [12,16,25,2],.d [0,24,14,45],.d [11,22,1,7]],.p 22 [.d [24,1,224,241],.d [2,14,25,127],.d [24,196,12,199],.d [14,24,20,207],.d [14,188,189,127],.d [0,3,24,14]],.p 19 [.p 24 [.d [2,20,14],.d [22,26,9],.d [16,22,12],.d [25,204,12],.d [22,4,198]],.d [26,16,22,12],.p 16 [.d [17,204,13],.d [18,22,9],.d [24,244,223],.d [204,244,174],.p 204 [.d [1,22],.d [20,127],.d [23,22],.d [1,8]],.d [19,11,168]],.p 20 [.d [21,9,15],.d [25,12,151],.d [1,12,151],.d [161,120,215],.d [21,12,267]],.p 11 [.d [20,14,10],.d [3,8,18],.d [18,22,4],.d [12,18,22]]],.p 3 [.d [19,25,193,9],.d [2,25,12,16],.d [30,1,19,142],.d [11,25,32,2]],.p 8 [.d [19,25,7,13],.d [5,19,1,15],.d [6,19,211,200],.d [3,11,7,22],.d [61,19,25,9]]],.p 0 [.p 22 [.d [1,5,236,253],.d [14,1,10,24],.d [1,5,156,236],.d [14,10,202,263],.d [14,57,25,127],.d [3,0,14,127]],.p 19 [.d [10,14,202,263],.d [16,25,2,12],.d [16,20,207,217],.d [22,12,16,1],.d [0,151,10,175],.d [24,12,18,1]],.p 5 [.d [4,19,10,142],.d [7,19,1,13],.d [4,19,10,142],.d [3,6,12,16],.d [0,8,82,187],.d [7,13,19,1]],.p 2 [.d [22,5,26,9],.p 24 [.d [19,4,10],.d [5,23,14],.d [4,21,10],.d [22,76,16],.d [2,16,12]],.p 24 [.d [19,5,9],.d [26,5,9],.d [23,5,9],.d [22,16,25],.d [2,4,16]],.d [0,3,22,26],.d [1,55,14,197],.d [24,1,5,14]],.p 19 [.d [24,20,10,14],.d [25,2,16,12],.d [25,2,16,224],.d [20,151,2,96],.d [11,20,2,160]],.p 3 [.d [19,30,23,9],.d [25,64,14,204],.d [11,30,1,22]],.p 2 [.d [22,8,12,186],.d [8,19,4,142],.d [8,12,187,257],.d [1,5,24,14],.d [199,211,258,252]]],.p 2 [.p 1 [.p 23 [.d [9,15,19],.d [4,16,20],.d [22,16,12],.d [21,232,215],.d [16,20,26],.d [3,1,16]],.d [6,21,12,68],.d [2,213,234,255],.d [0,21,228,232],.d [2,12,16,38],.d [3,4,21,228],.d [6,21,12,183]],.p 0 [.d [12,16,39,197],.d [22,5,1,16],.d [22,1,7,16],.d [22,26,12,16],.d [22,5,1,16]],.p 22 [.p 4 [.d [23,12,197],.d [5,15,19],.d [3,1,12],.d [2,5,15],.d [7,26,16],.d [11,9,15]],.d [0,4,229,242],.p 4 [.d [23,12,197],.d [5,257,244],.d [3,1,12],.d [2,5,16],.d [7,26,16],.d [11,9,21]],.p 14 [.d [19,4,15],.d [9,19,15],.d [11,6,15],.d [7,19,23],.d [9,15,19]],.d [14,19,4,25]],.p 22 [.p 9 [.d [14,26,112],.d [10,26,16],.d [1,8,12],.d [2,7,17],.d [11,51,112],.d [14,97,207]],.d [0,9,176,171],.p 9 [.d [14,26,232],.d [10,26,16],.d [1,8,12],.d [2,7,58],.d [11,51,251],.d [14,17,26]],.p 14 [.d [19,9,15],.d [21,6,15],.d [11,21,6],.d [21,110,53],.d [158,265,136]],.d [14,36,200,127]],.p 1 [.d [4,22,16,216],.d [4,200,254,244],.d [0,4,228,249],.d [3,22,54,231],.d [4,8,268,14]],.p 1 [.d [21,113,94,183],.d [22,26,10,16],.d [0,10,269,14],.d [3,4,22,216],.d [9,8,259,255]]],.p 0 [.p 22 [.p 4 [.d [9,15,24],.d [1,12,16],.d [23,5,9],.d [2,5,23],.d [23,72,197],.d [11,23,17]],.d [2,14,20,84],.d [51,228,249,268],.p 14 [.d [21,4,15],.d [4,105,249],.d [11,6,15],.d [110,243,251],.d [206,253,109]],.d [14,36,48,232]],.p 4 [.d [5,19,68,9],.d [1,5,19,142],.d [23,19,206,214],.d [2,23,19,107],.d [5,23,72,19],.d [5,11,148,265]],.p 2 [.d [22,12,16,26],.d [39,12,16,197],.d [1,4,19,142],.d [5,54,19,23],.d [4,10,19,142]],.p 4 [.p 9 [.d [2,49,12],.d [6,71,16],.p 10 [.d [7,32],.d [11,17],.d [2,9],.d [3,11],.d [61,14],.d [14,18]],.d [1,8,12],.d [2,7,16],.d [4,11,206],.d [12,253,252]],.d [2,23,223,245],.d [5,58,49,14],.d [2,5,23,14],.d [58,223,265,217],.d [24,49,14,166]],.p 1 [.d [25,21,210,231],.d [19,23,219,54],.d [2,25,204,12],.d [2,25,19,210],.d [25,32,4,19]],.p 5 [.d [8,14,183,256],.d [7,19,23,13],.d [2,8,19,23],.d [3,4,25,19],.d [63,4,19,142]]],.p 0 [.p 22 [.d [1,5,253,236],.d [2,6,12,16],.d [1,5,156,236],.d [14,23,5,45],.d [14,1,24,232]],.p 1 [.p 23 [.d [6,19,15],.d [4,16,20],.d [22,6,16],.d [260,6,239],.d [25,16,190]],.d [25,82,185,228],.d [2,6,19,130],.d [0,25,6,12],.d [2,42,19,130],.p 63 [.d [6,5,19],.d [64,19,206],.d [0,5,38],.d [192,13,253]]],.p 2 [.d [22,5,1,16],.d [37,12,16,42],.d [5,25,9,19],.d [1,4,19,142],.d [1,5,19,142]],.p 5 [.d [25,7,181,251],.d [63,25,12,181],.d [2,6,12,16],.d [0,63,24,82],.d [37,64,181,120]],.p 30 [.d [31,20,16,77],.p 32 [.d [31,19,13],.d [1,19,92],.p 3 [],.d [19,9,15]],.d [2,6,12,181],.d [6,64,20,16]],.p 25 [.d [1,7,124,154],.d [63,207,14,166],.d [1,22,7,16],.d [1,207,174,14]]],.p 11 [.p 8 [.d [5,1,14,18],.d [10,1,19,83],.d [5,1,14,18],.d [6,0,106,12],.d [1,15,19,72]],.p 4 [.d [8,23,14,188],.p 2 [.d [8,22,44],.d [8,26,14],.d [1,10,14],.d [4,54,0],.d [71,30,16]],.d [1,10,19,83],.d [2,107,19,83],.d [6,10,0,16]],.p 6 [.d [8,25,12,185],.d [1,5,124,115],.d [87,14,30,48],.d [87,42,12,265],.p 10 [.d [8,79,124],.d [9,13,0],.d [9,7,13],.d [5,235,245],.d [12,123,0]]],.p 8 [.d [6,5,257,155],.d [18,88,206,30],.d [5,206,18,88],.d [6,10,0,145],.d [10,16,42,37]]]]
private noncomputable def cert0part8 : Tree := .p 6 [.p 1 [.p 5 [.d [0,9,13,23],.d [3,9,13,19],.d [4,25,13,19],.d [4,25,13,19],.d [3,6,12,16],.d [8,0,82,21],.d [25,214,21,224]],.p 4 [.d [23,2,13,19],.d [2,13,19,25],.d [1,3,12,16],.p 12 [.d [20,24,14],.d [214,24,120],.d [20,24,14],.d [4,9,11],.d [5,77,126],.d [13,71,19]],.d [6,74,2,16],.d [11,5,9,26]],.p 0 [.d [9,5,22,26],.d [20,14,192,202],.d [20,14,193,192],.d [20,193,14,58],.d [2,19,13,95],.d [8,20,26,14]],.p 2 [.d [9,25,13,19],.d [21,268,210,231],.d [3,9,13,19],.d [0,3,21,9],.d [4,21,25,228],.d [21,30,200,71]],.p 3 [.d [44,26,5,22],.d [2,23,13,19],.d [2,23,13,19],.d [42,12,164,267],.d [43,11,25,30]],.p 6 [.d [8,9,25,19],.d [3,14,26,218],.d [4,8,25,91],.d [8,26,65,109]]],.p 5 [.p 0 [.p 25 [.d [7,13,17],.d [3,20,7],.d [17,7,13],.d [22,18,7],.d [0,1,12],.d [6,3,20]],.d [19,25,2,13],.p 26 [.d [19,7,25],.d [24,7,13],.d [7,23,13],.d [1,100,13],.d [6,4,16]],.d [1,19,7,13],.d [3,19,31,13],.d [8,5,252,258]],.p 3 [.d [25,2,12,16],.d [0,10,16,262],.d [1,7,13,19],.d [6,5,25,16],.d [8,2,235,245]],.p 4 [.p 24 [.d [26,13,17],.d [2,16,66],.d [209,235,257],.d [16,25,124],.d [0,23,13],.d [5,4,16]],.d [1,19,225,233],.d [1,3,13,19],.d [5,2,234,255],.d [6,7,260,250],.p 9 [.p 11 [.d [235,257],.d [3,8],.d [6,10],.d [10,125]],.d [6,1,8],.d [2,11,12],.d [11,91,97]]],.p 4 [.d [2,13,19,23],.d [1,24,7,13],.d [1,3,24,7],.d [6,2,74,16],.d [9,24,220,123]],.d [6,3,12,16,196],.p 8 [.d [81,53,227,195],.d [6,0,82,16],.d [3,11,109,196],.p 0 [.p 82 [.d [83,66],.d [81,215],.d [15,19],.d [9,11],.d [7,14]],.d [7,19,54],.d [24,82,240],.d [1,25,19],.d [3,2,19]]],.p 7 [.d [0,225,187,233],.p 8 [.d [6,1,15],.d [3,10,227],.p 13 [.d [12,99],.d [14,111],.d [10,11],.d [34,46],.d [6,11]]],.d [6,4,10,16],.p 2 [.d [9,24,182],.d [4,198,16],.d [1,26,88],.d [0,3,9]],.p 10 [.d [9,15,19],.d [12,14,18],.d [8,3,11],.d [12,14,18]]]],.p 3 [.p 9 [.d [1,12,16,22],.p 14 [.d [10,19,23],.d [13,19,23],.d [13,17,23],.d [6,11,22],.d [12,22,138],.d [9,13,22]],.d [6,1,8,12],.d [2,12,23,156],.d [11,91,202,203],.p 12 [.p 17 [.d [14,20],.d [16,22],.d [25,15],.d [12,22],.d [25,19],.d [10,19]],.d [4,86,17],.d [226,203,248],.d [5,17,191],.d [7,14,235]]],.p 5 [.d [12,16,198,197],.d [25,4,14,10],.d [25,4,14,218],.d [8,25,82,2],.d [25,214,19,53]],.p 25 [.d [12,16,197,39],.d [22,16,213,217],.d [9,197,13,183],.d [37,9,23,13],.d [1,22,12,16]],.p 1 [.d [25,4,13,19],.d [2,23,13,19],.d [0,4,16,173],.d [2,25,14,256],.d [6,63,25,12]],.p 8 [.d [11,25,15,72],.d [5,11,91,192],.d [6,1,10,37],.d [11,25,15,72]]],.p 4 [.p 5 [.d [25,7,13,19],.d [3,7,24,13],.d [4,13,19,67],.d [4,7,13,19],.d [8,0,82,23],.d [53,102,19,23]],.p 1 [.d [26,5,14,20],.d [25,7,13,19],.p 5 [.d [25,0,14],.d [3,7,21],.d [4,13,19],.d [4,2,14],.d [0,8,82],.d [7,225,21]],.d [4,3,26,14],.d [6,8,9,26]],.p 9 [.d [12,26,16,81],.d [6,1,8,19],.d [94,230,192,253],.d [4,89,12,26],.p 26 [.p 17 [.d [91,18],.d [16,124],.d [25,237],.d [12,19],.d [25,237],.d [218,113]],.d [7,205,17],.d [25,19,90],.d [0,17,90],.d [1,205,19]]],.d [1,3,7,13,19],.p 72 [.d [50,13,17,190],.d [6,1,8,74],.d [74,218,26,106],.d [50,17,90,31]],.p 5 [.d [11,7,203,160],.d [3,7,13,19],.d [8,65,28,266],.d [7,225,190,258]]],.p 8 [.p 1 [.d [7,90,19,23],.d [9,5,15,19],.d [7,25,90,19],.d [198,12,16,38],.d [3,4,90,19]],.p 7 [.p 1 [.d [26,91,97],.d [9,26,90],.d [0,223,198],.p 223 [.d [20,91],.d [20,91],.d [5,91],.d [9,90]],.d [3,4,223]],.d [5,1,91,37],.d [9,90,194,195],.d [1,105,37,125]],.p 89 [.d [3,91,18,41],.d [3,9,90,19],.d [3,227,41,236]],.p 1 [.d [91,23,224,191],.d [9,5,15,19],.d [91,38,97,268],.d [198,15,69,19],.d [3,4,223,138]]],.p 11 [.p 9 [.d [1,13,19,60],.p 13 [.d [5,15,19],.d [14,5,18],.d [5,16,20],.d [12,226,133],.d [8,18,191]],.p 7 [.d [13,26,217],.d [4,13,19],.d [8,2,12],.d [8,97,0],.d [5,14,205]],.d [11,13,75,206],.p 14 [.d [16,226,191],.d [13,245,195],.d [13,66,160],.d [7,13,17]]],.p 8 [.d [3,7,242,259],.d [3,7,242,259],.d [3,13,9,19]],.p 4 [.p 26 [.d [123,82,191],.d [94,124,69],.d [123,124,5],.d [0,235,257],.d [1,124,205]],.d [9,1,210,124],.p 94 [.d [26,12,122],.d [9,205,112],.p 14 [.d [13,124],.d [122,22],.d [236,22],.d [9,109]],.d [7,13,217]],.d [1,3,122,217],.p 50 [.p 46 [.d [13,14],.d [26,122],.d [13,123],.d [14,238],.d [24,23],.d [1,122]],.d [3,23,193],.d [94,26,224],.d [1,26,45],.d [9,94,24]]],.p 9 [.d [1,18,60,223],.p 10 [.d [3,18,191],.d [8,18,30],.d [9,7,111],.d [97,233,250],.d [5,240,248]],.d [94,64,28,155],.p 14 [.d [12,253,266],.d [16,12,22],.d [16,126,217],.d [94,233,17]]]]]
private noncomputable def cert0part9 : Tree := .p 7 [.p 0 [.p 2 [.d [10,14,20,24],.d [1,22,10,16],.d [3,9,15,26],.d [1,10,22,16],.d [0,3,9,15],.d [4,22,55,16],.d [22,26,12,16]],.p 5 [.d [3,19,9,15],.d [2,19,15,25],.d [4,10,19,25],.d [3,6,12,24],.d [0,8,7,175],.d [2,13,19,25]],.p 24 [.p 19 [.d [26,9,15],.d [20,2,14],.d [12,178,196],.d [11,16,2]],.p 16 [.d [13,22,9],.d [14,168,10],.d [24,14,10],.d [8,13,22],.d [251,22,10],.d [19,11,15]],.d [4,16,10,93],.p 2 [.d [4,21,10],.d [3,9,21],.d [26,9,15],.d [0,3,21],.d [24,4,181],.d [7,21,203]],.d [16,22,192,12],.p 4 [.d [2,16,193],.d [7,16,55],.d [5,1,16],.d [5,26,16],.d [5,11,15]]],.p 19 [.d [24,1,10,14],.d [16,20,207,217],.p 26 [.d [24,1,10],.d [6,16,2],.d [1,16,10],.d [25,16,10],.d [1,25,7]],.d [20,26,151,10],.d [11,20,2,91]],.p 3 [.d [19,25,9,15],.d [30,19,9,15],.d [1,22,10,16],.d [30,25,19,42],.d [32,11,22,26]],.p 8 [.d [1,5,19,15],.d [3,11,26,105],.d [86,210,252,258]]],.p 4 [.p 5 [.d [0,9,15,187],.d [3,24,9,15],.d [4,10,16,93],.d [3,6,24,15],.d [8,0,7,23],.d [12,24,228,38]],.p 1 [.p 2 [.d [5,23,14],.d [3,21,15],.d [1,5,14],.d [3,0,21],.d [4,21,55],.d [5,9,21]],.d [6,2,15,19],.d [0,10,14,269],.d [26,5,247,257],.d [4,3,15,19],.d [8,6,2,19]],.p 1 [.d [3,9,15,19],.d [3,26,9,15],.d [0,23,10,14],.d [26,2,14,184],.d [8,6,23,19]],.p 2 [.p 215 [.d [12,16,22],.d [8,5,7],.d [8,1,227],.d [7,12,16],.d [10,142,152]],.d [3,24,9,15],.d [1,24,10,14],.d [3,0,54,15],.p 7 [.d [9,24,42],.d [4,72,26],.d [5,8,98],.d [24,231,130]]],.p 7 [.d [49,16,208,224],.d [8,26,14,36],.d [2,6,99,193],.d [72,5,26,138]],.p 11 [.p 5 [.d [0,12,16],.d [2,12,16],.d [3,6,12],.d [7,8,0],.d [96,239,230]],.d [8,3,19,132],.d [6,61,124,15],.p 5 [.d [0,10,14],.d [3,12,18],.d [3,6,10],.d [8,7,0],.d [110,239,256]]]],.p 6 [.p 1 [.d [26,10,16,20],.d [4,10,16,25],.d [20,26,10,16],.d [2,12,25,16],.d [4,3,15,19],.d [6,8,9,19]],.p 3 [.d [19,23,208,115],.d [25,2,12,16],.d [5,15,19,51],.d [5,1,207,15],.d [8,11,25,74]],.p 7 [.d [8,0,4,240],.d [9,231,38,265],.d [14,81,51,204]],.p 8 [.d [7,5,1,16],.d [3,9,105,19],.d [1,81,120,244]],.p 11 [.p 14 [.p 13 [.d [241,263],.d [12,137],.d [5,132],.d [8,12]],.d [12,16,22],.d [230,16,22],.d [7,138,217],.d [9,15,19]],.d [8,14,205,68],.d [9,13,41,124],.p 10 [.d [3,5,14],.d [9,104,138],.d [7,9,205],.d [5,14,118],.d [97,110,253]]]],.p 6 [.p 4 [.d [26,9,15,36],.d [2,12,16,25],.d [3,9,15,19],.d [1,5,222,19],.d [1,11,15,37]],.p 3 [.d [4,10,16,22],.d [4,25,15,19],.d [5,26,9,22],.d [5,1,14,207],.d [8,4,25,14]],.d [8,91,202,64,203],.p 11 [.d [41,119,265,209],.d [8,3,9,26],.p 10 [.d [3,5,26],.d [9,12,26],.d [7,9,205],.d [5,12,26],.d [13,26,17]],.d [12,41,18,76]]],.p 8 [.p 6 [.d [78,234,197,255],.d [0,12,16,50],.d [5,11,1,15]],.p 11 [.d [0,96,106,205],.d [4,0,232,238],.d [6,9,104,0],.d [9,224,0,138]],.p 0 [.d [5,9,20,138],.d [9,13,19,25],.d [5,9,26,138],.d [5,1,19,92],.d [3,9,19,13]]],.p 97 [.p 98 [.p 2 [.p 19 [.d [16,20],.d [21,207],.d [33,84],.d [97,231],.d [98,21],.d [0,26],.d [11,16]],.d [4,223,21],.d [5,224,21],.d [43,19,203],.d [0,3,21],.d [4,5,21]],.d [99,2,104,19],.d [13,205,246,267],.d [6,11,2,20],.d [101,19,240,39]],.p 9 [.d [4,10,98,204],.d [8,6,2,227],.d [97,4,11,99],.p 2 [.d [10,21,144],.d [5,99,62],.d [1,10,93],.d [0,3,102],.d [4,5,224]]],.p 98 [.p 13 [.d [10,103,20],.d [99,205,56],.d [97,10,223],.d [6,11,98],.d [8,220,20]],.p 2 [.p 16 [.d [99,21],.d [17,19],.d [258,148],.d [8,99],.d [98,9],.d [234,19]],.d [9,74,20],.d [5,224,16],.d [1,16,22],.d [0,3,16],.d [4,5,22]],.p 99 [.d [17,2,23],.d [17,2,23],.d [8,13,17],.d [10,16,20]],.d [6,11,99,2],.d [9,99,214,173]],.p 9 [.p 11 [.d [224,13,1],.d [8,224,98],.d [6,13,124],.d [98,42,18]],.d [8,4,6,19],.d [4,11,17,52]],.p 5 [.d [0,10,227,239],.p 227 [.d [3,99,19],.d [98,3,20],.d [8,9,6],.d [113,89,211]],.d [4,10,227,239],.d [6,10,2,19]]],.p 9 [.p 4 [.d [52,19,23,226],.d [51,23,19,81],.d [5,1,236,245],.d [9,2,220,123]],.p 12 [.p 15 [.p 14 [.d [195,245],.d [13,143],.d [6,11],.d [9,13]],.d [13,17,23],.d [233,17,23],.d [8,144,220],.d [10,16,20]],.p 20 [.d [144,256,262],.d [0,246,250],.p 1 [.d [6,26],.d [20,0],.d [2,26],.d [4,3],.d [6,8]],.d [234,141,161],.d [144,196,164],.d [0,1,246]],.d [9,4,220,139],.d [5,227,17,136]],.p 8 [.d [6,234,61,255],.d [6,10,234,49]],.p 4 [.d [12,11,26,36],.d [12,1,11,63],.d [12,2,11,195]],.p 14 [.p 227 [.d [12,226,16],.d [226,16,20],.d [12,5,235],.d [11,128,21]],.p 10 [.d [2,15,69],.d [11,90,22],.d [8,11,3],.d [12,5,130],.p 17 [.d [106,22],.d [19,85],.d [12,125],.d [18,76]]],.p 10 [.d [2,17,69],.d [121,237,22],.d [8,121,3],.d [12,5,233],.p 105 [.d [12,104],.d [106,22],.d [75,45]]],.d [6,11,92,151]]]]
private noncomputable def cert0part10 : Tree := .p 0 [.p 5 [.p 0 [.d [2,12,16,25],.d [26,12,16,22],.d [7,1,35,16],.d [3,7,20,24]],.p 3 [.d [25,2,12,16],.d [0,10,14,197],.d [22,1,7,16],.d [5,6,22,16],.d [8,11,22,7]],.p 4 [.p 24 [.d [19,9,23],.d [2,16,20],.d [22,9,26],.d [16,20,26],.d [0,19,23],.d [5,4,16]],.p 1 [.d [2,23,14],.d [6,2,20],.d [0,25,14],.d [38,20,14],.d [4,3,192],.d [8,6,28]],.d [3,1,225,246],.d [5,2,14,20],.d [7,190,16,66],.d [12,220,22,123]],.p 4 [.d [12,16,22,26],.d [7,24,1,127],.d [3,1,7,24],.d [2,6,74,16],.d [7,11,24,20]],.p 3 [.p 6 [.d [25,7,16],.d [82,204,250],.d [4,14,20],.d [8,7,1],.d [7,11,20]],.d [0,6,82,16],.d [4,22,234,242],.d [8,11,7,22]],.p 7 [.d [0,10,223,241],.d [6,10,16,20],.d [6,4,10,16],.d [98,205,20,209],.p 10 [.p 13 [.d [12,16],.d [14,20],.d [10,220],.d [15,21],.d [6,11],.d [8,220]],.d [12,72,18],.d [8,3,11],.d [12,72,18]]]],.p 7 [.p 0 [.d [2,12,16,25],.p 19 [.d [1,82,98],.d [24,1,12],.d [24,1,14],.d [20,24,9],.d [11,20,24]],.d [3,26,12,16]],.p 5 [.d [3,14,24,102],.d [2,19,215,25],.d [3,86,19,225],.d [4,10,19,25]],.p 6 [.d [12,26,16,39],.d [52,194,125,195],.d [7,4,25,19],.d [8,1,12,37],.d [11,25,98,74]],.p 6 [.d [1,12,98,24],.d [5,9,38,265],.d [8,1,91,37],.d [4,25,13,19]],.p 97 [.d [98,10,20,24],.p 9 [.d [4,98,25],.d [8,6,2],.d [97,4,11],.d [2,19,92]],.d [10,20,98,24],.d [9,224,19,25],.d [5,227,210,244]],.p 9 [.d [4,52,15,19],.d [12,81,16,92],.d [8,6,190,227],.d [4,12,11,25],.p 14 [.d [227,76,232],.p 19 [.d [16,17],.d [26,22],.d [12,17],.d [14,91],.d [0,26],.d [121,16]],.d [15,21,92],.d [6,11,226]]]],.p 5 [.p 3 [.d [10,22,16,26],.d [0,2,12,16],.d [1,10,19,142],.d [5,25,19,9],.d [8,82,197,240]],.p 7 [.p 6 [.d [1,16,37],.d [5,3,19],.d [7,19,54],.d [8,1,19],.d [11,14,26]],.p 6 [.d [26,225,246],.d [5,3,9],.d [8,1,91],.d [11,223,189]],.d [4,10,19,142],.d [2,114,241,247]],.p 4 [.p 215 [.d [10,19,23],.d [4,3,19],.d [8,1,12],.d [7,15,19],.d [12,247,257]],.d [24,1,12,98],.d [3,1,24,12],.p 7 [.d [223,195,245],.d [2,6,10],.d [72,24,42]],.d [11,190,192,265]],.d [3,6,82,28,16],.p 2 [.d [10,24,223,182],.d [4,10,19,142],.d [1,10,19,142],.d [0,3,54,13],.p 7 [.d [6,101,19],.d [4,6,19],.d [12,26,16]]]],.p 5 [.p 3 [.d [2,25,12,16],.d [0,7,22,27],.d [27,10,24,14],.d [5,37,14,204],.d [8,11,7,24]],.p 4 [.p 215 [.d [10,82,16],.d [3,4,14],.d [5,4,24],.d [8,189,93],.d [7,12,23],.p 17 [.d [14,15],.d [24,19],.d [194,20],.d [12,19],.d [24,194],.d [10,15]]],.p 2 [.d [26,22,16],.p 24 [.d [19,239],.d [23,14],.d [16,22],.d [2,5]],.d [0,3,24],.d [5,4,100],.d [7,24,27]],.d [3,1,24,14],.d [5,2,215,266],.p 7 [.p 24 [.d [19,239],.d [2,16],.d [23,46],.d [194,16]],.d [2,6,10],.d [72,24,42]],.d [11,24,26,12]],.p 7 [.d [2,6,12,16],.d [6,2,12,16],.d [4,10,98,187],.d [189,101,188,132]],.p 3 [.d [7,22,202,16],.d [0,2,6,82],.d [4,189,234,242],.d [8,7,11,37]],.p 7 [.d [6,10,181,251],.d [6,4,10,16],.p 2 [.d [26,13,22],.d [4,223,199],.d [24,42,227],.d [0,3,24]],.d [10,202,58,265]]],.p 5 [.p 29 [.d [7,35,1,16],.d [19,25,4,10],.d [5,1,19,115],.d [8,11,25,7]],.p 19 [.d [20,84,14,77],.d [14,18,189,210],.d [12,16,188,189],.d [223,178,207,244],.d [231,194,204,237]],.p 7 [.d [28,6,12,16],.d [6,28,12,16],.d [4,10,19,25],.d [28,19,15,25]],.p 29 [.d [7,35,202,16],.d [7,20,77,16],.d [8,7,11,20]],.p 7 [.d [6,10,20,16],.d [6,4,10,19],.d [28,19,25,13],.d [10,19,25,42]]],.p 3 [.p 5 [.d [3,7,19,47],.d [2,25,14,256],.d [4,86,252,258],.d [3,2,6,19],.d [2,25,19,13]],.p 7 [.d [5,19,206,226],.d [6,22,10,16],.d [6,4,19,10],.d [97,98,39,58],.p 9 [.d [2,210,19],.d [12,22,16],.d [8,6,204],.d [4,12,11],.d [10,14,251]]],.p 5 [.p 1 [.d [2,19,130],.d [25,39,212],.d [4,22,16],.d [26,22,44],.d [8,2,6]],.d [7,1,22,16],.d [3,63,2,25],.d [2,19,215,13]],.p 25 [.d [2,6,20,16],.d [1,7,22,16],.d [6,2,19,130],.d [6,22,18,58]],.d [8,5,11,58,182]]]
private noncomputable def cert0part11 : Tree := .p 6 [.p 12 [.p 227 [.p 15 [.d [14,20,26],.d [16,20,26],.p 22 [.d [0,23],.d [19,23],.d [3,19],.d [14,23],.d [19,23],.d [0,3]],.d [14,12,25],.d [8,13,16],.d [102,20,26]],.p 14 [.d [16,22,26],.d [6,9,15],.d [15,26,173],.d [6,13,226],.d [7,21,25],.d [9,15,21]],.d [11,9,15,25],.d [12,235,213,37],.d [11,20,91,77]],.p 5 [.p 0 [.d [7,20,16],.d [4,19,142],.d [7,202,16],.d [1,7,19],.d [7,3,19]],.d [3,7,242,259],.d [86,190,237,258],.d [3,7,242,259],.d [12,25,104,99]],.p 9 [.d [1,10,14,37],.d [6,10,215,19],.d [86,237,190,258],.d [12,4,11,25],.p 10 [.d [5,62,100],.d [11,237,100],.d [8,11,3],.d [12,5,104],.d [105,85,19]]],.p 17 [.p 15 [.p 20 [.d [17,23],.d [0,18],.d [1,18],.d [227,251],.d [15,175],.d [1,0]],.d [25,243,251],.d [12,7,20],.d [8,103,20],.d [17,102,244]],.p 19 [.d [14,20,24],.d [14,26,165],.d [20,26,147],.d [0,14,45],.d [11,16,20]],.p 14 [.d [227,197,255],.d [6,9,246],.d [19,173,236],.d [6,11,226],.d [12,7,15],.d [17,9,215]],.p 20 [.d [0,246,237],.d [1,22,16],.d [227,22,26],.d [15,24,230],.d [1,0,246]],.p 9 [.d [1,196,210],.d [6,20,215],.d [7,117,20],.d [12,4,11]],.d [15,10,26,173]],.p 9 [.d [1,227,37,236],.d [7,228,249,268],.d [7,11,207,203],.d [4,11,17,151]],.p 227 [.p 5 [.d [0,10,21],.d [61,19,203],.d [4,10,85],.d [6,3,102]],.d [5,20,126,26],.d [10,126,211,26]],.d [95,15,19,25,206]],.p 1 [.p 7 [.d [0,215,21,224],.d [5,9,19,23],.d [6,4,16,20],.d [223,51,81,138],.p 9 [.d [1,14,210],.d [12,14,81],.d [4,12,11],.p 15 [.d [12,226],.d [14,20],.d [16,20],.d [17,141],.d [8,103],.d [102,75]]]],.p 7 [.p 0 [.d [223,71,22],.d [5,19,92],.d [223,202,58],.d [1,19,25],.d [2,19,130]],.p 5 [.d [0,16,48],.d [3,228,249],.d [41,267,246],.d [6,2,25],.d [2,223,130]],.d [6,223,26,39],.p 9 [.p 4 [.d [26,16],.d [1,3],.d [2,81],.d [9,97]],.d [218,19,233],.d [4,97,98]],.d [4,14,191,209]],.p 9 [.d [7,25,19,107],.d [102,198,38,246],.d [7,11,189,261],.d [7,25,243,251]],.p 9 [.p 7 [.d [0,10,21],.d [41,10,21],.d [6,41,10],.d [9,26,229],.d [2,12,26]],.p 10 [.d [2,192,12],.d [11,21,109],.d [8,11,40],.d [5,104,26],.d [12,240,26]],.d [7,11,28,261],.d [7,28,240,261]],.p 9 [.d [3,7,250,259],.d [2,12,23,156],.d [7,3,227,250],.d [4,3,14,251]]],.p 1 [.p 3 [.p 5 [.d [25,14,27],.d [3,14,102],.d [7,70,16],.d [4,198,14],.d [10,227,22]],.d [25,10,14,185],.d [5,14,23,224],.d [1,5,14,37],.d [8,5,11,23]],.p 9 [.d [3,14,202,203],.d [7,3,19,203],.d [11,5,91,37],.d [64,192,196,234]],.p 0 [.d [3,12,16,196],.d [3,20,14,24],.d [5,20,14,26],.d [5,20,26,14],.d [5,182,247,256]],.p 40 [.d [5,26,16,22],.d [25,10,14,204],.d [5,14,192,224],.d [8,2,11,25]],.p 4 [.d [25,14,191,224],.d [25,206,19,99],.d [2,23,12,178],.d [6,5,7,89],.d [5,9,89,23]]],.p 7 [.p 0 [.d [1,97,16,22],.d [5,1,91,37],.d [26,91,97,268],.d [25,19,191,215],.d [1,22,97,16]],.p 5 [.p 0 [.d [1,91,37],.d [1,37,91],.d [26,91,20],.d [1,25,19]],.d [3,26,91,102],.p 4 [.d [41,91,59],.d [9,26,36],.d [3,26,91],.d [1,9,89]],.d [223,10,41,241]],.p 9 [.d [223,110,209,166],.p 1 [.d [4,52,91],.d [0,4,91],.d [41,21,17],.d [2,26,91]],.d [89,41,265,242],.d [4,52,226,19]],.p 1 [.p 4 [.p 15 [.d [12,16],.d [91,20],.d [23,19],.d [23,19],.d [8,220],.d [102,16]],.d [1,9,15],.d [1,3,15],.d [5,26,198],.d [9,89,26]],.d [9,2,15,49],.d [0,4,233,250],.d [41,52,15,19],.d [26,64,16,66]]],.p 11 [.p 1 [.p 10 [.d [3,5,16],.d [9,19,23],.d [7,9,189],.d [8,11,3],.d [5,104,67],.d [21,74,239]],.d [4,208,19,226],.d [228,38,125,268],.d [223,81,197,138],.d [3,4,223,18]],.d [8,3,105,19,41],.p 9 [.p 104 [.d [223,105,28],.d [137,189,261],.d [106,20,208],.d [107,12,210]],.d [1,104,81,124],.d [7,10,1,106],.d [1,14,60,235]],.p 104 [.p 1 [.p 105 [.d [14,18],.d [133,257],.d [18,22],.d [7,14],.d [224,23]],.d [9,4,105],.d [0,105,85],.d [20,26,208],.d [3,4,20]],.d [14,224,41,111],.p 224 [.d [7,0,21],.d [3,226,5],.d [1,19,246],.d [226,107,18]],.d [224,210,241,44]]]]
private noncomputable def cert0part12 : Tree := .p 11 [.p 3 [.p 104 [.d [105,9,19,25],.d [21,25,215,232],.d [21,234,25,107],.d [10,61,223,145],.d [11,6,22,215]],.p 10 [.d [5,226,19,206],.d [5,226,19,206],.p 9 [.d [1,210,229],.d [6,2,106],.d [11,12,210],.d [2,239,256]],.d [5,9,104,19]],.p 0 [.p 104 [.d [105,223,189],.d [2,12,18],.d [106,2,12],.d [10,5,20],.d [11,6,20]],.d [5,22,9,18],.d [22,104,9,26],.d [22,104,9,26],.d [1,22,106,224]],.p 1 [.p 104 [.d [105,4,19],.d [4,254,241],.d [106,206,230],.d [10,61,20],.d [11,62,20]],.d [62,68,106,12],.d [2,23,104,19],.d [0,4,106,173],.d [2,23,104,19]],.p 5 [.d [0,6,82,106],.d [6,48,215,227],.d [4,25,83,19],.d [10,6,48,106]]],.p 3 [.p 10 [.d [3,235,41,110],.d [9,125,197,255],.d [9,86,19,23],.d [5,104,19,23],.d [105,210,19,85]],.p 5 [.p 0 [.d [210,25,106],.d [7,19,25],.d [194,210,106],.d [1,19,142],.d [3,19,92]],.p 7 [.d [0,12,106],.d [6,9,206],.d [6,224,4],.p 9 [.d [4,10],.d [110,235],.d [10,82]],.d [205,105,19]],.p 24 [.p 14 [.d [104,106],.d [232,254],.d [6,9],.d [19,195],.d [11,6],.d [7,12],.d [9,106]],.d [2,106,124],.d [4,106,124],.d [19,203,148],.d [106,22,25],.d [0,106,100]],.d [3,6,106,202],.d [10,4,104,202]],.p 10 [.d [9,125,197,255],.d [9,205,246,267],.d [5,97,22,106],.d [210,105,54,19]],.p 10 [.p 9 [.d [4,110,235],.d [62,206,106],.d [10,1,7],.d [1,12,253]],.d [9,23,86,19],.d [61,104,1,19],.p 1 [.d [148,158,165],.d [62,23,17],.d [9,210,2],.d [0,23,110],.d [2,23,110]]],.p 5 [.d [0,6,10,106],.d [6,10,48,106],.d [81,6,48,106],.d [4,12,25,106]]],.p 6 [.d [104,3,9,124,41],.p 104 [.d [3,7,106,20],.p 3 [.d [7,107,25],.d [5,192,265],.d [10,0,21],.d [1,10,124],.d [6,5,206]],.d [14,226,20,61],.d [14,3,97,258]],.p 9 [.d [1,104,124,60],.d [104,81,236,37],.d [86,104,25,124],.d [10,14,25,251]],.d [3,9,104,26,236]],.p 3 [.p 9 [.d [1,107,22,125],.d [6,107,71,22],.p 14 [.d [104,106,92],.p 105 [.d [104,224],.d [106,92],.d [18,22],.d [14,12],.d [10,246]],.d [33,252,257],.d [7,105,206],.d [9,95,106]],.d [7,240,189,261],.d [10,106,92,237]],.p 5 [.d [0,125,243,48],.d [4,86,18,126],.d [4,82,202,239],.d [3,6,82,18],.d [10,133,53,135]],.p 10 [.d [0,18,206,230],.d [0,206,232,242],.d [9,104,5,22],.d [9,12,39,197]],.p 10 [.d [1,215,118,243],.d [2,12,153,165],.d [9,61,104,23],.d [9,12,39,264]],.p 6 [.d [1,5,14,18],.d [5,206,224,252],.d [4,10,14,25]]]]
private noncomputable def cert0part13 : Tree := .p 9 [.p 1 [.p 4 [.p 13 [.d [14,190,198],.d [15,223,24],.d [11,10,20],.d [15,223,24],.d [10,20,21],.d [11,6,15]],.d [5,7,23,19],.d [1,3,12,98],.d [23,19,115,208],.d [6,215,23,120],.d [11,9,23,178]],.p 6 [.d [9,13,19,25],.d [3,13,19,41],.d [7,90,25,19],.d [11,223,25,53]],.p 0 [.d [25,120,2,244],.p 5 [.d [3,10,20],.d [7,20,24],.p 20 [.d [19,142],.d [25,12],.d [13,15],.d [12,19],.d [12,83]],.d [3,6,28],.d [4,10,20]],.d [7,25,13,19],.d [20,26,189,14],.d [3,19,13,41]],.p 41 [.p 47 [.d [16,123,74],.d [40,15,21],.d [20,14,24],.d [15,122,170],.d [15,25,26]],.d [5,7,250,176],.d [5,26,247,257],.d [6,12,250,176],.d [11,9,26,15]],.p 3 [.d [25,2,13,19],.p 5 [.d [0,25,10],.d [4,10,14],.d [4,2,13],.d [3,6,25],.d [91,268,256]],.p 0 [.d [23,223,110],.d [61,68,15],.d [2,38,13],.d [26,22,13]],.d [6,2,25,15]]],.p 6 [.p 1 [.d [7,13,19,23],.p 0 [.d [7,13,22],.d [5,20,38],.d [198,223,245],.d [7,20,24],.d [3,7,19]],.d [7,13,25,19],.d [3,4,13,19]],.d [3,7,13,19,203],.p 4 [.p 90 [.p 19 [.d [16,20],.d [26,20],.d [0,23],.d [223,24],.d [91,20],.d [26,20],.d [89,16]],.d [91,97,23],.d [89,223,15],.d [223,15,21],.d [5,15,19]],.d [7,5,197,137],.d [1,3,90,19],.d [5,50,15,19],.d [89,9,26,15]],.p 11 [.d [7,13,250,260],.d [9,4,224,208],.p 7 [.d [223,0,18],.d [4,14,18],.d [9,205,99],.d [243,248,154]]]],.p 10 [.p 3 [.d [5,115,19,23],.d [5,115,194,236],.d [1,61,15,19],.d [6,2,15,19]],.p 11 [.d [9,4,15,19],.d [6,13,232,250],.p 14 [.d [13,232,245],.p 16 [.d [15,118],.d [17,129],.d [67,46],.d [9,14]],.d [16,248,257],.d [125,138,71],.d [9,107,95]]],.p 9 [.d [11,7,112,28],.d [7,13,192,253]],.p 5 [.d [97,229,189,203],.p 7 [.d [0,4,116],.d [6,99,19],.d [12,73,247]],.d [2,4,116,19],.d [3,6,12,203]],.p 13 [.p 12 [.d [5,7,127],.d [15,250,256],.d [9,11,127],.d [7,206,18]],.p 16 [.d [15,250,256],.d [134,192,265],.d [18,76,195],.d [9,108,109],.d [108,120,221]],.p 131 [.d [15,17,21],.p 20 [.d [17,18],.d [156,195],.d [1,22],.d [230,17],.d [15,243],.d [1,0]],.d [15,7,21],.d [9,229,109]],.d [11,6,244,250]]],.p 7 [.p 10 [.d [2,115,19,69],.d [11,0,116,150],.d [5,110,192,253],.d [13,0,127,250]],.p 10 [.d [3,115,19,41],.d [11,2,116,150],.d [2,223,229,213],.d [5,13,239,248]],.d [6,4,223,229,204],.p 10 [.d [3,234,78,255],.p 11 [.d [9,4,12],.d [6,110,2],.d [2,244,153]],.d [5,12,192,253],.d [13,127,50,209]]],.p 11 [.p 10 [.d [3,110,18,28],.d [5,13,206,19],.d [69,112,240,202]],.p 6 [.d [1,15,124,210],.d [3,81,196,247],.p 7 [.d [0,50,15],.d [4,97,204],.d [12,110,26]]],.p 13 [.d [97,110,18,70],.p 4 [.d [15,190,84],.d [7,81,230],.d [1,3,15],.d [81,2,246],.d [6,7,137]],.d [110,111,4,20],.d [10,97,110,111]]],.p 12 [.p 16 [.p 120 [.d [14,150,251],.d [10,12,210],.d [11,16,20]],.p 15 [.d [14,249,268],.d [134,251,195],.d [14,7,144],.d [10,23,19]],.p 247 [.p 0 [.d [5,19],.d [7,2],.d [26,22],.d [1,19],.d [2,19]],.p 1 [.d [6,251],.d [247,0],.d [2,47],.d [3,4]],.d [120,115,251],.d [144,180,165],.d [1,92,30],.d [7,14,20]],.p 17 [.d [14,99,24],.d [123,76,195],.d [12,224,21],.d [244,200,195],.d [15,10,123]],.d [120,89,231,258]],.d [7,120,17,201,207],.p 120 [.p 14 [.d [17,251,260],.d [232,19,148],.d [11,6,115],.d [12,7,125]],.p 16 [.p 251 [.d [20,151],.d [20,27],.d [2,23],.d [151,0],.d [1,2]],.d [15,118,24],.d [15,24,118],.d [120,234,11]],.d [12,97,10,126],.d [11,118,143,259]],.d [10,235,61,191,241],.d [120,71,17,31,136]]]
private noncomputable def cert0part14 : Tree := .p 3 [.p 2 [.p 5 [.p 0 [.d [22,12,18],.d [2,19,13],.d [3,19,13],.d [24,12,18],.d [19,25,13],.d [3,2,22],.d [5,19,23]],.d [4,25,13,19],.d [6,12,24,18],.d [2,13,25,19],.d [3,6,24,12],.d [8,24,82,18],.d [25,19,225,233]],.p 22 [.d [0,13,17,23],.d [14,5,20,26],.d [21,25,232,215],.d [14,20,5,26],.d [14,19,23,5],.d [2,3,14,19]],.p 4 [.d [9,22,26,5],.d [7,22,1,13],.d [3,9,13,19],.d [2,23,215,13],.d [5,23,72,19],.d [11,5,1,22]],.p 1 [.d [22,26,133,218],.d [21,6,12,183],.d [3,21,12,28],.d [21,268,210,231],.d [3,4,13,19],.d [6,21,68,12]],.p 3 [.d [1,5,14,18],.d [1,4,13,19],.d [0,6,23,12],.d [11,0,10,23]],.p 4 [.p 22 [.d [26,12,257],.d [0,14,18],.d [21,12,25],.d [14,19,23],.d [24,14,197]],.d [22,53,218,133],.d [3,22,211,18],.d [26,53,22,13],.d [11,54,23,188]],.p 9 [.d [10,6,19,23],.d [7,22,13,186],.d [10,1,22,93],.d [11,4,22,102],.d [7,22,13,186]]],.p 8 [.p 6 [.p 25 [.d [2,14,20],.d [5,18,14],.d [0,18,12],.d [0,23,12],.d [1,18,12],.d [3,5,6]],.p 1 [.d [9,23,0],.d [4,0,18],.d [9,25,19],.d [9,0,21],.d [3,44,23],.d [6,8,2]],.d [3,5,14,18],.d [4,14,0,18],.d [8,9,18,30],.d [11,1,13,37]],.p 10 [.d [5,9,15,19],.d [9,5,15,19],.d [3,8,11,240],.d [1,79,232,242],.d [5,13,17,1]],.p 7 [.d [1,18,82,98],.d [5,1,14,18],.d [6,2,12,18],.d [6,2,12,18],.d [10,1,19,83],.p 2 [.d [13,22,1],.d [4,109,18],.d [26,105,125],.d [3,0,13],.d [4,5,199]]],.p 5 [.d [6,227,215,200],.d [0,6,227,250],.d [0,4,104,250],.d [3,25,82,228],.d [6,10,0,145]],.d [3,11,10,195,251],.p 5 [.d [1,12,18,24],.d [0,4,14,18],.d [0,4,14,18],.d [3,6,82,16],.d [10,13,0,48]]],.p 0 [.p 5 [.d [0,12,209,257],.p 4 [.d [23,7,13],.d [2,13,190],.d [3,1,7],.d [2,5,181],.d [190,14,263],.d [11,9,20]],.d [8,12,18,42],.d [2,12,18,181],.d [3,6,12,18],.d [0,8,82,197],.p 10 [.d [8,7,18],.d [12,214,18],.d [2,31,214],.d [3,8,11],.d [253,110,263]]],.p 22 [.p 19 [.d [16,25,12],.d [17,181,13],.d [260,25,13],.d [22,14,18],.d [0,17,13],.d [11,181,17]],.d [2,14,25,127],.p 21 [.d [14,24,182],.d [19,13,25],.d [1,13,24],.d [24,182,12],.d [13,23,269],.d [2,13,18]],.d [19,182,110,240],.p 14 [.d [21,12,154],.d [19,6,206],.d [11,6,17],.d [13,19,7],.d [9,13,19]]],.p 2 [.d [5,14,18,58],.d [22,1,5,18],.d [22,1,5,18],.d [22,4,18,216],.d [22,5,9,26]],.p 22 [.p 5 [.d [4,13,17],.d [8,12,24],.d [2,12,18],.d [3,6,24],.d [0,8,37],.d [10,24,202]],.d [2,14,18,84],.p 19 [.d [5,16,26],.d [24,191,224],.d [24,158,207],.d [11,24,52]],.d [181,14,20,207],.d [14,5,200,256]],.p 19 [.d [22,30,1,16],.d [22,26,30,226],.d [22,30,1,18],.d [25,21,211,224],.d [11,22,16,30]],.p 8 [.d [5,22,18,62],.p 10 [.d [19,9,13],.d [2,7,19],.d [3,8,11],.d [5,210,19],.d [12,253,267]],.d [1,7,19,13],.d [3,11,10,22],.p 7 [.d [5,19,15],.d [6,9,19],.d [6,210,19],.d [10,2,19],.p 19 [.d [22,18],.d [26,204],.d [114,234],.d [14,161],.d [11,234]]]]],.p 1 [.p 2 [.d [22,13,207,215],.d [0,4,14,18],.d [1,5,14,18],.d [1,4,13,19],.p 21 [.d [24,12,18],.d [26,13,121],.d [251,269,110],.d [22,13,18],.d [23,13,19]],.d [4,10,14,20]],.p 23 [.d [2,6,16,68],.d [2,6,18,12],.d [4,15,25,19],.d [4,184,13,19],.d [2,6,127,167]],.p 23 [.d [9,5,15,19],.d [4,18,14,58],.d [22,9,18,5],.d [164,14,192,211],.d [25,26,9,13]],.p 0 [.d [2,25,227,244],.d [2,20,14,69],.d [25,4,19,13],.d [2,25,14,256],.d [2,25,8,19]],.p 4 [.d [192,14,18,211],.d [23,206,13,19],.d [2,23,12,197],.d [23,42,74,178],.d [11,23,44,5]],.p 2 [.d [4,8,22,18],.d [0,4,14,18],.d [54,8,23,19],.d [4,8,268,14]]],.p 2 [.p 22 [.d [6,12,18,24],.d [0,6,12,18],.d [6,12,18,24],.d [19,182,110,240],.p 14 [.d [19,6,130],.d [19,9,13],.d [65,21,17],.d [6,15,19],.d [6,16,12]]],.p 0 [.d [22,6,12,18],.d [5,14,18,58],.d [24,6,12,18],.d [1,19,31,13],.d [5,25,14,204]],.p 1 [.d [4,21,25,108],.p 4 [.d [23,9,13],.d [5,26,219],.d [2,5,49],.d [6,74,18],.d [65,26,90]],.d [0,4,14,18],.d [2,25,42,21],.d [25,63,4,14]],.p 1 [.p 23 [.d [42,48,16],.d [4,48,251],.d [22,26,12],.d [21,203,42],.d [42,251,229]],.p 21 [.p 16 [.d [23,251],.d [268,12],.d [21,23],.d [63,163],.d [250,251],.d [65,221]],.d [26,13,121],.p 14 [.d [22,12],.d [6,44],.d [21,22],.d [65,6],.d [206,219],.d [9,152]],.d [22,13,18],.d [23,13,19]],.d [0,42,21,12],.d [25,63,9,21]],.p 4 [.d [23,30,212,229],.d [24,53,214,257],.d [5,269,265,114],.d [65,54,30,187]],.p 64 [.d [63,269,14,175],.d [7,25,13,19],.d [5,9,268,249],.d [9,13,25,19]]],.p 11 [.p 4 [.d [8,23,2,14],.d [1,69,14,18],.d [2,8,12,18],.d [8,24,14,18],.d [2,5,14,18]],.p 6 [.d [1,10,124,83],.p 10 [.d [8,2,12],.d [88,13,124],.d [88,219,104],.d [5,241,251],.d [12,39,209]],.d [8,14,2,123],.d [87,4,124,233],.d [1,5,124,115]],.p 8 [.d [6,2,12,16],.p 5 [.d [0,13,48],.d [4,104,232],.d [4,12,16],.d [8,0,82],.d [10,106,145]],.d [12,16,197,39],.d [6,5,246,152],.p 5 [.d [0,10,206],.d [4,10,14],.d [4,81,14],.d [13,2,127]]]]]
private noncomputable def cert0part15 : Tree := .p 8 [.p 3 [.p 0 [.p 1 [.d [7,13,25],.d [6,20,207],.d [2,20,14],.d [0,23,12],.d [2,20,14],.d [3,4,20],.d [8,9,20]],.d [5,19,1,15],.d [2,19,25,13],.d [7,22,1,13],.d [19,7,13,23],.d [3,2,19,13],.d [8,22,12,18]],.p 2 [.d [1,7,13,19],.d [22,1,12,18],.d [22,18,54,219],.d [22,206,13,269],.d [1,22,53,13],.d [10,1,22,83]],.p 0 [.p 22 [.d [4,13,17],.d [2,14,23],.d [19,4,15],.d [14,4,18],.d [14,23,45]],.d [211,14,18,58],.d [2,19,23,13],.d [31,104,260,250],.d [1,19,31,13],.d [8,19,4,142]],.p 0 [.d [22,1,5,18],.d [1,19,7,13],.d [2,25,19,13],.d [5,1,14,18],.d [30,20,212,229],.d [63,25,14,256]],.p 11 [.d [8,10,4,14],.d [10,6,195,251],.d [10,16,206,202]]],.p 5 [.p 0 [.d [6,12,18,22],.d [2,6,19,15],.p 6 [.d [1,7,18],.d [26,9,15],.d [3,5,26],.d [25,4,14],.d [8,26,79],.d [11,7,26]],.d [19,15,200,214],.d [3,2,19,15],.d [8,5,19,142]],.p 4 [.p 6 [.d [1,24,14],.d [7,24,18],.d [5,3,14],.d [4,7,18],.d [8,1,91],.d [11,13,26]],.d [1,19,225,233],.d [3,1,14,18],.d [5,2,14,18],.p 7 [.d [2,193,14],.d [6,222,18],.d [5,8,0],.d [2,72,224],.d [74,49,257]],.p 11 [.d [3,8,10],.d [9,13,124],.d [6,12,16]]],.p 4 [.d [2,6,12,18],.d [24,1,7,18],.d [3,1,24,7],.d [24,74,18,98],.d [11,7,24,127]],.p 3 [.p 7 [.d [0,12,50],.d [6,12,18],.d [6,4,15],.d [5,8,0],.d [81,2,98],.p 18 [.d [15,19],.d [25,19],.d [26,22],.d [83,240],.d [25,93],.d [81,15],.d [11,16]]],.d [0,12,209,257],.d [4,25,15,19],.d [8,11,10,25]],.p 8 [.d [82,1,18,98],.d [3,11,81,223],.d [6,0,82,16]],.p 10 [.d [7,104,260,250],.d [2,6,15,19],.d [8,3,11,7],.p 7 [.d [0,86,50],.d [9,13,19],.d [4,13,17],.d [6,15,19]]]],.p 5 [.p 13 [.p 14 [.d [13,19,25],.d [15,19,25],.d [6,225,19],.p 21 [.d [19,25],.d [1,18],.d [2,18],.d [13,22],.d [16,20],.d [1,18]],.d [11,13,6],.d [7,15,82],.d [9,16,20]],.d [15,21,25,223],.d [15,21,25,223],.d [5,10,14,168],.d [11,6,132,24],.d [8,12,16,212]],.p 0 [.d [7,104,250,260],.d [14,18,189,210],.d [7,104,250,260],.d [7,19,1,13],.d [3,7,19,13]],.p 0 [.d [4,14,18,198],.p 7 [.d [4,13,19],.d [6,224,24],.d [2,10,98],.d [4,13,19]],.d [4,14,18,198],.d [28,19,13,25],.d [3,19,13,41]],.d [3,6,82,18,28],.p 10 [.d [12,0,214,18],.d [2,214,15,19],.d [8,3,11,28],.p 0 [.p 17 [.d [127,254],.d [19,192],.d [18,66],.d [12,19],.d [24,25],.d [9,66]],.d [7,2,17],.d [24,98,202],.d [19,25,201],.d [3,2,19]]]],.p 6 [.p 7 [.d [0,13,215,112],.d [5,9,26,15],.d [6,15,19,85],.d [6,4,15,19],.d [10,2,98,25],.d [9,13,19,25]],.p 1 [.p 13 [.p 18 [.d [15,106],.d [20,200],.d [202,164],.d [13,20],.d [21,25],.d [10,15],.d [11,16]],.d [14,20,111],.d [12,243,264],.d [5,10,20],.d [6,227,14],.d [8,103,102]],.d [9,13,19,53],.p 0 [.d [13,68,195],.d [5,20,192],.d [7,20,54],.d [20,202,192],.d [2,3,19]],.d [192,202,208,137],.d [3,4,13,19]],.d [3,5,9,15,19],.p 1 [.d [9,90,19,23],.p 90 [.d [91,2,20],.d [223,15,21],.d [91,20,2],.d [5,10,91],.d [8,220,63]],.d [9,0,90,73],.d [9,53,90,19],.d [3,9,26,90]],.p 11 [.d [8,3,7,104],.d [7,69,243,251],.p 7 [.d [224,9,0],.d [5,9,105],.d [10,205,106],.d [9,41,238]]]],.p 11 [.d [3,9,104,19,41],.p 3 [.d [6,10,124,23],.d [6,0,12,123],.d [62,10,23,124],.d [5,206,124,226]],.p 3 [.d [10,106,25,206],.d [10,0,106,145],.d [10,1,106,145],.d [6,5,106,145]]],.p 7 [.p 0 [.d [16,12,22,26],.d [5,16,194,224],.p 2 [.d [16,22,224],.d [1,9,24],.d [1,24,223],.d [0,3,200],.d [5,206,251],.d [10,7,24]],.d [1,16,12,92],.d [3,16,26,12]],.p 5 [.d [0,4,14,18],.p 2 [.p 16 [.d [13,19],.d [15,21],.d [24,14],.d [24,236],.d [215,21],.d [11,234]],.d [4,16,198],.d [1,24,14],.d [0,3,200],.d [7,10,24]],.d [3,6,16,202],.d [10,13,4,19]],.p 6 [.d [1,224,16,37],.d [3,5,9,18],.d [7,107,38,265],.d [11,13,72,244]],.p 6 [.d [224,1,14,37],.d [3,5,224,26],.d [11,13,72,204]],.d [97,98,18,198,58],.p 15 [.p 114 [.d [13,236,253],.d [11,9,51],.d [10,15,19]],.p 14 [.d [13,246,267],.d [128,248,265],.d [6,11,13],.d [9,22,18]],.p 244 [.p 18 [.d [26,117],.d [13,20],.d [92,21],.d [15,10],.d [11,234]],.p 0 [.d [5,248],.d [244,26],.d [202,35],.d [3,2]],.d [114,109,234],.d [236,141,149],.d [0,84,75],.d [6,11,13]],.p 236 [.d [117,67,265],.d [14,67,45],.d [66,255,260],.d [232,11,9]],.d [114,81,228,255]]]]
private noncomputable def cert0part16 : Tree := .p 9 [.p 2 [.p 4 [.p 1 [.d [13,17,26],.d [6,21,17],.d [3,21,17],.d [0,21,17],.d [2,23,13],.d [3,4,21],.d [8,9,21]],.d [12,24,1,18],.d [3,24,14,18],.d [2,5,14,18],.d [7,24,1,13],.d [11,9,12,24]],.p 4 [.d [7,24,1,13],.d [12,1,18,98],.d [3,7,13,17],.d [2,215,24,13],.p 1 [.d [23,6,0],.d [26,13,17],.d [3,78,17],.d [6,68,19],.d [2,26,42],.d [72,8,166]],.d [11,7,26,17]],.p 4 [.p 21 [.p 16 [.d [15,24],.d [23,166],.d [21,17],.d [24,8],.d [9,24],.d [11,24]],.d [26,13,17],.d [1,13,19],.d [14,20,24],.d [13,18,178],.d [13,164,252]],.d [7,21,17,80],.d [3,26,13,17],.d [2,5,26,14],.p 7 [.d [72,13,19],.d [5,14,18],.d [2,72,10],.d [74,6,21]],.d [11,9,12,26]],.p 3 [.d [0,4,13,17],.d [8,22,4,18],.d [0,23,13,17],.d [1,4,22,13],.d [10,11,1,22]],.p 1 [.d [14,18,211,36],.d [14,18,211,36],.d [3,0,13,17],.p 0 [.d [22,30,18],.d [250,104,260],.d [26,30,20],.d [8,24,53]],.d [3,4,216,17],.d [54,8,24,18]],.p 10 [.d [11,3,7,17],.d [4,40,118,14],.d [4,13,40,19]]],.p 6 [.p 1 [.d [7,13,17,23],.d [3,7,13,17],.d [13,17,206,204],.d [2,25,13,19],.d [3,4,13,17],.d [9,6,68,19]],.p 8 [.d [3,7,242,259],.p 0 [.p 17 [.d [14,18],.d [19,192],.d [194,158],.d [19,12],.d [20,194],.d [9,14],.d [10,15]],.d [5,19,68],.d [7,19,54],.d [17,93,265],.d [1,19,25],.d [2,3,19]],.d [6,9,1,18],.d [10,11,3,252],.d [5,115,19,206]],.p 3 [.d [5,19,23,115],.d [8,25,19,132],.d [2,25,13,19],.d [1,4,13,17],.d [8,10,11,25]],.p 4 [.p 13 [.d [12,18,24],.d [14,18,24],.p 20 [.d [18,24],.d [17,21],.d [1,17],.d [12,21],.d [15,19],.d [1,25]],.d [10,5,19],.d [6,11,14],.d [87,15,19]],.d [5,26,232,254],.d [3,26,13,17],.d [5,19,54,115],.d [9,11,12,26]],.d [9,1,90,217,19],.p 11 [.d [8,10,14,40],.d [9,4,123,208],.p 7 [.d [2,14,29],.d [4,12,16],.d [8,5,14],.d [9,10,2],.d [12,111,156]]]],.p 6 [.p 8 [.d [1,14,18,60],.d [62,131,202,203],.d [5,14,18,192],.d [10,11,3,26],.p 14 [.d [13,17,26],.d [16,22,26],.d [15,21,25],.d [6,11,13],.d [7,138,82],.d [9,228,215]]],.p 1 [.p 5 [.d [14,25,27],.d [4,14,18],.d [4,2,14],.d [6,3,17],.d [8,7,17],.d [10,12,21]],.d [3,14,18,28],.d [14,18,80,192],.d [2,14,18,69],.d [3,4,14,18]],.p 8 [.d [14,80,18,192],.d [1,7,13,17],.d [10,11,1,91],.d [3,5,14,18]],.p 8 [.d [3,7,90,17],.d [1,5,91,18],.d [89,3,10,91],.d [1,7,16,210]],.p 11 [.d [10,63,19,41],.d [9,8,4,40],.d [8,40,133,245]]],.p 10 [.p 11 [.d [9,8,2,12],.d [6,2,104,112],.d [110,3,224,239]],.p 2 [.d [109,118,22,213],.d [97,229,211,93],.d [7,1,117,93],.d [3,7,200,19],.d [79,77,36,137]],.p 2 [.p 7 [.d [2,229,29],.d [12,5,21],.d [4,6,229],.d [8,78,229],.d [12,240,24]],.p 229 [.d [15,21,0],.d [13,17,0],.d [13,22,26],.d [7,216,131],.d [11,15,91]],.d [7,1,13,19],.d [3,7,200,13],.d [97,24,240,219]]],.p 11 [.d [10,8,4,110,40],.p 6 [.d [114,213,40,252],.d [8,4,124,233],.d [3,81,241,251],.p 7 [.d [2,97,123],.d [4,52,112],.d [8,5,224],.d [110,209,251]]],.p 110 [.p 4 [.d [12,23,156],.d [7,80,112],.d [3,12,21],.d [2,12,81],.d [6,7,230]],.d [111,4,104,22],.d [111,230,22,71],.d [111,4,104,245]]],.p 16 [.p 14 [.p 17 [.p 16 [.d [192,253],.d [15,155],.d [8,150],.d [11,15]],.d [15,19,25],.d [12,18,22],.d [19,144,25],.d [10,19,226]],.p 22 [.d [156,195,262],.d [2,252,256],.p 3 [.d [8,1],.d [22,2],.d [1,4],.d [6,211],.d [10,11]],.d [240,153,172],.d [156,192,175],.d [2,3,252]],.d [11,6,226,151],.d [7,233,19,148]],.p 13 [.p 12 [.d [4,19,86],.p 17 [.d [14,232],.d [16,124],.d [18,135],.d [76,57],.d [10,15]],.d [10,13,19],.d [7,14,144]],.d [6,8,19,23],.p 240 [.d [14,18,265],.p 18 [.d [20,239],.d [22,26],.d [21,252],.d [240,137],.d [11,16]],.d [10,13,12],.d [10,113,102]],.d [10,12,69,252],.d [11,6,14,239],.d [8,16,211,252]],.p 17 [.d [14,232,18,24],.p 13 [.d [12,137,24],.d [6,8,20],.d [18,251,195],.d [10,12,69],.d [11,14,6],.d [16,8,15]],.d [232,18,97,24],.p 155 [.d [19,13,25],.d [56,45,92],.d [237,209,226],.d [11,16,19]],.d [10,15,192,266]],.p 235 [.p 12 [.d [4,15,19],.d [17,75,46],.d [10,13,19],.d [7,14,18]],.d [6,8,18,24],.p 19 [.d [18,56,76],.d [209,164,191],.d [12,17,23],.d [14,21,240],.d [209,191,164],.d [16,11,18]],.d [10,11,8,21],.d [10,12,21,69]],.p 8 [.d [1,15,151,60],.d [6,235,250,260],.d [7,137,192,118],.d [122,10,236,3]],.p 11 [.d [10,8,232,40],.d [137,140,212,201]]]]
private noncomputable def cert0part17 : Tree := .p 9 [.p 4 [.p 7 [.d [2,12,18,29],.d [4,13,19,40],.d [9,26,231,36],.d [4,6,18,58],.d [97,8,26,98],.p 26 [.d [15,1,24],.d [6,15,19],.d [209,1,15],.d [0,18,136],.d [2,18,124]]],.p 5 [.d [24,1,14,18],.p 8 [.d [3,14,18],.d [5,7,1],.p 9 [.d [7,213],.d [4,11],.d [235,248]],.d [10,11,3],.d [1,13,232]],.d [4,2,13,19],.d [13,60,19,184],.d [7,63,28,18],.d [10,12,1,98]],.p 3 [.d [7,13,19,25],.d [1,7,13,19],.d [2,12,23,156],.d [7,23,211,19],.d [10,11,8,23]],.p 2 [.d [5,1,114,22],.d [5,1,14,18],.d [7,77,218,133],.d [3,7,24,13]],.p 74 [.d [214,15,19,200],.p 214 [.d [25,226,236],.d [5,1,59],.d [5,3,26],.d [73,1,59],.d [6,13,26]],.d [10,5,230,26],.d [7,13,1,19]],.p 9 [.p 11 [.d [10,3,232],.d [14,1,123],.d [6,243,154]],.d [7,6,211,18],.d [7,11,1,17]]],.p 2 [.p 6 [.d [1,12,18,22],.d [8,12,18,22],.d [3,12,18,24],.d [7,13,59,66],.d [9,8,18,22],.d [11,109,209,265]],.p 7 [.d [4,0,233,250],.d [4,109,0,18],.d [97,8,209,257],.d [229,59,42,144]],.p 1 [.d [6,12,23,156],.p 21 [.d [14,97,18],.d [26,12,165],.d [12,252,269],.d [14,18,90],.d [13,18,24]],.d [3,21,12,28],.d [0,6,21,12],.d [3,4,13,19],.d [9,8,21,74]],.p 3 [.d [0,6,12,18],.d [1,22,12,18],.d [1,51,22,13],.d [22,208,226,186],.d [10,11,8,22]],.p 4 [.d [6,12,23,156],.d [7,24,214,18],.d [3,12,24,18],.d [7,26,218,126],.d [9,11,5,249]]],.p 2 [.p 6 [.d [7,13,19,25],.d [1,7,18,22],.d [8,12,25,21],.d [8,4,91,18],.d [11,7,1,22]],.p 6 [.d [8,110,253,263],.d [1,5,14,18],.d [8,79,207,243],.d [7,1,90,19],.d [11,1,223,59]],.p 7 [.d [4,8,14,18],.d [4,8,109,21],.d [6,97,0,21],.d [26,218,199,246]],.p 7 [.d [51,8,14,18],.d [51,8,109,22],.d [6,97,22,18],.d [8,78,22,18]],.p 7 [.d [1,14,24,18],.d [1,5,14,18],.d [4,6,223,0],.d [4,5,15,19]]],.p 11 [.d [10,8,4,110,40],.p 6 [.d [213,40,123,94],.d [8,2,124,233],.d [3,86,242,259],.p 2 [.p 26 [.d [66,269],.d [4,123],.d [2,7],.d [25,124],.d [123,32],.d [2,205]],.d [7,32,123],.d [40,124,203],.d [3,32,123],.d [4,79,123]]],.p 110 [.p 2 [.d [7,253,259],.d [4,21,0],.d [7,1,93],.d [3,7,21],.d [7,21,154]],.d [111,2,104,245],.d [111,2,104,156],.d [111,114,2,213]]],.p 2 [.p 7 [.d [2,12,16,29],.d [51,17,13,202],.d [4,6,12,16],.d [97,8,76,18],.p 14 [.p 15 [.d [12,226],.d [14,76],.d [16,22],.d [17,75],.d [8,16],.d [10,226]],.d [125,192,253],.d [237,156,195],.d [11,6,15]]],.p 12 [.p 15 [.d [14,0,18],.d [17,0,23],.d [16,22,26],.d [7,14,17],.d [8,144,90],.d [10,16,218]],.d [7,17,211,93],.p 237 [.d [14,17,232],.d [6,8,20],.d [235,207,259],.d [14,20,155],.d [8,15,249]],.d [10,5,16,207],.d [7,14,18,191]],.p 7 [.d [4,16,191,200],.d [4,6,12,16],.d [97,8,252,269],.d [26,17,227,199]],.p 7 [.d [51,52,16,22],.d [51,6,12,0],.d [97,8,22,18],.d [14,0,63,18]],.p 4 [.d [71,26,17,13],.p 24 [.p 237 [.d [14,17],.d [5,94],.d [12,17],.d [21,45],.d [14,19],.d [8,16]],.d [5,16,17],.d [17,21,47],.d [16,200,22],.d [0,16,17]],.d [71,1,24,232],.d [6,12,24,18]]]]
private noncomputable def cert0part18 : Tree := .p 5 [.p 118 [.p 116 [.d [12,13,0,23],.p 117 [.p 0 [.d [19,23],.d [2,7],.d [3,8],.d [19,24],.d [20,147],.d [3,2],.d [8,7]],.d [118,24,135],.d [12,16,20],.d [16,255,197],.d [9,19,25]],.p 14 [.d [13,0,163],.d [9,7,20],.d [16,0,177],.d [11,13,22],.d [116,233,12],.d [9,117,0]],.d [12,216,16,208],.d [8,236,25,251]],.p 117 [.p 116 [.d [12,13,0],.p 23 [.d [20,200],.d [3,255],.d [4,255],.d [16,0],.d [118,25],.d [3,4]],.d [12,14,0],.d [8,16,20]],.p 16 [.d [13,0,163],.d [14,24,20],.d [116,80,43],.d [117,9,0],.d [11,118,221]],.d [12,240,29,209],.p 19 [.d [118,14,0],.d [14,194,203],.p 20 [.d [12,13],.d [25,34],.d [118,13],.d [116,22],.d [21,190]],.d [22,14,194],.d [11,118,16]],.d [9,16,252,214]],.p 25 [.p 3 [.d [8,23,14],.d [2,23,14],.d [0,4,14],.d [5,25,253]],.p 216 [.d [7,1,24],.d [2,5,14],.d [8,9,24],.d [11,198,13],.d [6,12,215]],.p 117 [.d [116,26,46],.d [16,22,26],.d [12,19,209],.d [9,16,22]],.d [118,23,0,14],.p 26 [.d [23,14,210],.d [194,216,21],.d [194,198,14],.d [2,20,14],.d [7,24,200]],.d [3,5,26,14]],.p 13 [.d [116,21,25,97],.p 16 [.d [117,258,190],.d [21,25,244],.d [13,116,19],.d [117,9,0],.d [118,11,234]],.d [5,20,14,209],.d [11,6,20,24],.d [8,116,16,25]],.p 19 [.d [133,0,112,177],.p 20 [.d [12,13,23],.d [200,240,186],.d [12,19,117],.d [116,26,238],.d [23,0,240]],.d [117,12,0,23],.p 21 [.d [13,229,0],.d [20,200,179],.d [23,202,208],.d [16,22,179],.d [2,44,84]],.p 240 [.d [5,13,23],.d [9,7,267],.d [20,232,139],.d [117,9,151],.p 10 []],.p 118 []],.p 11 [.d [9,12,25,267],.d [25,125,243,190]]],.p 12 [.p 7 [.d [2,116,104,19],.d [13,109,51,255],.d [216,120,255,197],.d [5,0,98,118],.d [12,13,72,255]],.p 7 [.d [2,118,14,29],.p 9 [.d [2,117,6],.d [8,4,117],.d [12,11,97],.d [4,126,235]],.p 6 [.d [14,25,189],.d [5,13,26],.d [5,3,26],.d [8,9,26],.d [11,13,26]],.d [5,0,98,118],.d [12,119,109,116]],.p 11 [.p 9 [.d [4,13,124],.d [104,236,253],.d [97,13,124],.d [97,126,70]],.p 9 [.d [4,230,133],.d [6,243,154],.d [97,230,80],.d [97,246,160]]],.p 116 [.d [117,110,51,248],.p 4 [.p 235 [.d [117,26],.d [5,13],.d [13,118],.d [19,23],.d [117,9]],.d [9,2,19],.d [3,235,189],.d [5,2,23],.d [7,23,88]],.p 4 [.d [260,255,45],.d [9,2,20],.d [3,118,43],.d [5,2,23],.d [7,23,88]],.d [8,236,4,118]]],.p 8 [.p 3 [.d [13,0,221,23],.d [2,6,235,248],.d [0,4,118,14],.d [5,13,25,208]],.d [5,7,13,192,253],.p 9 [.d [104,2,69,19],.d [7,104,1,19],.d [11,12,4,200],.d [104,19,39,203]],.p 6 [.d [25,189,229,235],.d [7,44,118,230],.d [5,3,116,84],.d [7,72,232,209],.p 11 [.d [9,12,41],.d [13,239,248]]]],.p 2 [.p 4 [.p 24 [.d [117,26,111],.d [16,22,26],.d [117,23,129],.d [193,118,14]],.d [2,9,118,66],.d [3,43,118,14],.d [7,214,118,22],.d [11,9,12,21]],.p 7 [.d [9,24,118,219],.d [6,24,240,248],.d [5,8,4,98],.d [12,72,0,118]],.p 9 [.d [7,24,118,198],.d [8,216,24,118],.d [11,4,12,198],.p 24 [.p 198 [.d [21,183],.d [211,75],.d [216,89],.d [193,25],.d [5,6]],.d [4,117,235],.d [117,198,129],.d [235,170,198],.d [117,235,32]]],.p 4 [.p 1 [.d [110,253,263],.d [216,26,240],.d [8,50,21],.d [28,21,25],.d [4,50,68],.d [8,216,9]],.d [50,24,118,14],.d [7,24,214,118],.d [11,9,12,24]],.p 3 [.d [4,0,200,14],.d [8,4,22,118],.d [1,24,118,14],.d [5,80,4,22]]],.p 3 [.p 6 [.p 25 [.d [117,198,100],.d [117,118,198],.d [198,243,264],.d [118,193,14]],.d [79,9,118,22],.d [79,4,118,22],.d [80,9,198,118],.p 11 [.d [9,12,41],.d [104,138,253]]],.p 80 [.p 9 [.d [2,4,25],.d [6,30,48],.d [11,4,12],.d [30,235,48]],.d [6,30,234,239]],.p 2 [.d [30,214,200,236],.d [79,22,214,118],.d [30,60,216,118],.p 30 [.d [40,118,14],.d [22,40,118],.d [22,199,77]]],.p 4 [.d [24,1,118,14],.d [2,9,23,19],.d [79,43,118,230],.d [11,9,12,23]]],.p 8 [.p 3 [.d [7,118,1,22],.d [7,22,40,118],.d [214,97,229,183]],.p 6 [.d [86,9,25,189],.p 0 [.d [189,118,57],.d [7,2,19],.d [189,118,58],.d [25,129,251],.d [3,2,202]],.d [9,198,100,243],.d [7,11,72,104]],.p 7 [.d [2,234,202,99],.d [6,9,0,116],.d [6,72,0,99],.d [12,16,35,190]]]]
private noncomputable def cert0part19 : Tree := .p 12 [.p 17 [.p 15 [.p 18 [.p 17 [.d [194,254],.d [12,16],.d [149,161],.d [9,19]],.d [16,20,26],.d [13,19,23],.d [20,150,26],.d [11,20,229]],.p 23 [.d [162,203,265],.d [3,255,259],.p 255 [.d [17,243],.d [22,240],.d [23,18],.d [4,0],.d [19,254]],.d [243,159,176],.d [162,200,179],.d [3,255,4]],.d [12,229,79,157],.d [8,236,20,154]],.p 14 [.p 13 [.d [8,221,20],.p 18 [.d [15,235],.d [17,255],.d [19,141],.d [264,160],.d [11,16]],.d [11,14,20],.d [8,15,150]],.d [9,7,20,24],.p 243 [.d [15,19,195],.p 19 [.d [21,242],.d [23,0],.d [12,17],.d [20,22],.d [243,143]],.d [11,14,13],.d [11,108,119]],.d [11,13,216,255],.d [12,15,216,242],.d [9,17,255,214]],.p 18 [.d [15,235,19,25],.p 14 [.d [13,143,25],.d [9,7,21],.d [19,254,203],.d [11,13,216],.d [15,12,21],.d [17,9,16]],.d [235,19,104,25],.p 161 [.d [20,14,26],.d [17,12,20],.d [158,263,202],.d [240,174,229]],.d [11,16,200,196]],.p 12 [.p 5 [.d [7,230,24],.d [8,235,74],.d [7,24,230],.d [3,79,230],.d [8,4,14]],.d [11,112,235,51],.d [143,146,216,206]],.p 19 [.d [123,169,192,91],.p 139 [.d [13,246,25],.d [112,7,24],.d [19,22,263],.d [11,13,24],.d [12,15,74]],.p 20 [.d [170,194,199],.d [18,13,24],.d [15,22,243],.d [152,193,209]],.d [20,230,26,147],.d [11,18,22,221]],.p 9 [.d [2,16,20,69],.d [14,97,169,263],.d [8,143,200,124],.d [11,12,97,20]]],.p 5 [.d [15,4,104,19,25],.p 8 [.d [3,15,19,78],.d [5,0,15,213],.d [9,105,19,39],.d [13,7,17,207]],.p 13 [.d [7,127,242,191],.d [7,18,24,230],.d [11,132,2,6],.d [8,2,122,245]],.d [13,4,25,19,105],.p 8 [.d [3,13,105,19],.d [104,9,105,0],.p 0 [.d [4,16,20],.d [7,2,214],.d [17,93,265],.d [189,19,60],.d [3,2,202]]]],.p 13 [.p 15 [.p 17 [.d [230,20,24],.d [230,16,25],.d [139,149,20],.d [9,20,214]],.p 18 [.d [17,256,262],.d [146,207,203],.d [13,227,23],.d [20,209,93],.d [11,149,19]],.p 16 [.d [17,19,23],.p 22 [.d [19,20],.d [168,209],.d [3,24],.d [19,230],.d [17,249],.d [3,2]],.d [15,127,13],.d [17,137,23],.d [11,234,19]],.d [12,119,7,20],.d [13,80,250,256]],.p 5 [.d [8,14,20,24],.d [8,2,14,20],.d [80,126,193,246],.d [7,127,214,28]],.p 15 [.p 17 [.d [235,259,196],.p 20 [.d [19,25],.d [22,1],.d [15,21],.d [21,193]],.p 18 [.d [15,235],.d [19,25],.d [261,266],.d [11,149]],.d [235,14,221]],.p 230 [.d [9,2,149],.d [235,57,262],.d [8,9,21],.d [13,11,104]],.p 240 [.d [7,9,18],.d [18,157,265],.d [9,17,21]],.d [12,119,7,249],.d [13,234,8,21]],.p 11 [.d [12,9,20,51],.d [127,19,86,199]],.p 8 [.d [3,230,16,20],.d [5,7,230,16],.d [6,20,249,215]]],.p 11 [.p 9 [.d [127,2,88,124],.d [97,126,207,201],.d [4,8,112,40],.d [126,4,235,219]],.p 9 [.d [13,2,17,162],.d [97,13,17,162],.d [230,4,8,18],.d [13,243,213,202]]],.p 7 [.p 2 [.p 13 [.d [110,16,207],.d [5,17,94],.d [246,26,254],.d [11,14,86],.d [8,15,21]],.d [9,4,13,19],.p 13 [.d [110,16,191],.d [5,222,21],.d [191,139,260],.d [11,110,88],.d [8,15,21]],.d [3,13,17,26],.d [4,5,112,251]],.p 9 [.d [2,13,17,49],.d [8,124,246,40],.p 216 [.d [5,16,31],.d [1,13,19],.d [2,4,5],.d [11,14,123]]],.p 4 [.d [17,120,216,23],.d [9,2,13,19],.d [3,13,17,26],.d [2,79,17,104]],.p 5 [.p 8 [.d [0,104,17],.d [5,210,17],.d [9,6,227],.d [15,19,92]],.p 6 [.d [17,26,198],.d [5,69,0],.d [8,9,29],.d [11,13,0]],.d [4,8,235,241],.d [6,3,120,17]]]]
private noncomputable def cert0part20 : Tree := .p 8 [.p 3 [.p 0 [.p 1 [.d [2,12,25],.d [6,20,2],.d [4,20,14],.d [0,23,12],.d [20,26,5],.d [3,4,20],.d [8,2,20]],.p 19 [.d [16,22,1],.d [18,22,1],.d [17,2,23],.d [12,24,1],.d [0,12,66],.d [11,16,22]],.d [5,68,229,251],.d [5,1,236,253],.d [193,20,14,58],.d [3,19,142,41],.d [8,2,19,25]],.p 10 [.d [8,2,12,23],.p 2 [.d [22,39,225],.d [0,9,23],.d [4,14,25],.d [9,21,25],.d [54,5,19],.d [10,1,7]],.d [9,19,23,219],.d [2,13,19,23],.d [2,15,19,25]],.p 10 [.d [8,4,68,14],.d [4,68,243,251],.d [4,68,243,251],.d [4,13,68,19],.d [0,4,18,14]],.p 10 [.d [8,14,256,183],.d [0,6,23,17],.d [2,6,12,23],.d [0,23,221,139],.d [5,1,15,19]]],.p 6 [.p 1 [.d [10,14,20,26],.d [9,13,23,19],.d [0,10,23,14],.d [2,13,23,19],.d [3,4,13,19],.d [8,6,23,193]],.p 9 [.d [1,13,7,19],.d [13,25,7,19],.d [6,8,1,12],.d [2,12,23,156],.d [11,10,4,25],.d [10,14,25,185]],.d [3,13,19,217,47],.p 25 [.d [4,10,14,20],.d [0,4,10,14],.d [5,26,112,142],.p 5 [.d [3,18,7],.d [10,22,83],.d [7,18,24],.d [8,4,37],.d [4,7,18]],.d [0,1,10,14]],.p 8 [.d [1,7,90,19],.d [7,1,90,19],.d [1,5,91,37]],.p 11 [.d [9,25,124,206],.d [25,107,125,185]]],.p 7 [.p 0 [.p 2 [.d [22,12,26],.d [1,14,210],.d [3,10,14],.d [1,12,197],.d [3,0,22],.d [4,200,14],.d [10,7,200]],.d [19,15,210,198],.p 22 [.d [25,2,12],.d [14,37,204],.d [19,2,15],.d [14,24,196],.d [14,57,23],.d [0,3,24]],.p 19 [.d [24,1,12],.d [1,18,22],.d [26,17,56],.d [26,114,135],.d [11,16,20]],.d [3,19,210,15],.d [8,61,19,25]],.p 4 [.p 5 [.d [0,14,187],.d [3,10,24],.d [4,25,14],.d [3,6,24],.d [8,0,7],.d [10,13,24]],.d [1,5,222,19],.d [3,1,15,19],.d [50,15,19,68],.d [7,23,211,19],.d [11,61,222,23]],.p 6 [.d [26,22,107,234],.d [3,9,15,19],.d [7,4,25,19],.d [8,1,12,22],.d [11,13,25,72]],.p 6 [.d [15,19,72,199],.d [3,26,217,98],.d [8,1,12,22],.d [11,13,25,72]],.d [8,0,224,14,23],.p 10 [.d [3,224,98,204],.d [2,99,19,25],.d [5,9,13,19],.d [97,2,98,18]],.p 19 [.p 16 [.d [14,234,23],.d [15,24,118],.p 21 [.d [18,204],.d [23,198],.d [205,56],.d [13,18],.d [14,19],.d [205,2]],.d [8,87,15],.d [14,101,23],.d [11,234,23]],.p 26 [.d [4,18,22],.d [6,18,43],.p 195 [.d [14,15],.d [14,19],.d [15,241],.d [23,22],.d [0,47],.d [4,5]],.d [0,18,84],.d [205,1,18]],.p 0 [.d [5,20,76],.d [19,26,76],.p 202 [.d [248,21],.d [26,92],.d [193,81],.d [8,6],.d [11,4]],.d [3,210,22]],.d [12,197,248,265],.p 14 [.d [234,197,204],.d [15,21,117],.d [11,6,13],.d [9,16,117]],.p 0 [.d [5,26,22],.d [26,20,76],.d [3,210,92]],.d [11,234,37,195]]],.p 10 [.p 3 [.p 7 [.d [0,2,224],.d [5,14,23],.d [6,12,23],.d [6,224,23],.d [10,2,98],.d [15,19,25]],.d [4,68,243,251],.d [5,6,23,19]],.p 5 [.d [19,23,107,219],.d [0,12,23,108],.d [4,25,243,251],.d [3,6,17,28],.d [10,12,0,23]],.p 5 [.d [2,12,23,156],.d [0,221,23,139],.d [0,9,119,23],.d [3,82,6,252],.d [10,0,9,13]],.p 7 [.d [2,13,19,23],.d [5,12,98,23],.d [9,0,13,23],.d [6,0,4,234],.p 12 [.p 0 [.d [37,256],.d [5,210],.d [26,20],.d [19,199],.d [3,210]],.d [13,0,105],.d [11,9,116]]],.p 5 [.p 7 [.d [0,12,18],.d [5,15,19],.d [9,87,18],.d [97,6,18],.p 17 [.d [14,15],.d [236,241],.d [25,19],.d [12,234],.d [25,19],.d [9,14]]],.d [0,4,18,14],.d [7,18,214,22],.d [3,7,17,28]]],.p 6 [.p 10 [.d [3,9,19,85],.p 14 [.d [104,106,22],.d [105,207,259],.d [6,9,22],.p 17 [.d [106,124],.d [25,21],.d [19,12],.d [22,25],.d [14,9],.d [10,105]],.d [6,11,104],.d [7,105,19],.d [9,106,215]],.d [86,189,240,261],.d [5,9,104,19],.d [9,119,22,26]],.p 1 [.d [7,25,107,19],.d [10,4,25,19],.d [0,107,23,234],.d [7,25,107,21],.d [3,7,255,259]],.p 3 [.d [14,224,23,28],.d [5,40,14,37],.d [5,9,243,264]],.p 7 [.d [0,10,91,4],.d [5,1,91,37],.d [1,91,97,37],.d [9,198,26,105]],.d [11,104,1,81,22]],.p 10 [.p 3 [.d [5,19,23,115],.d [61,1,15,19],.d [6,2,15,19]],.p 9 [.d [1,13,17,60],.d [6,15,19,200],.d [10,7,16,22],.d [11,4,15,25],.p 13 [.d [12,23,156],.d [14,16,25],.d [15,21,25],.d [10,12,210],.d [11,6,14]]],.p 9 [.d [1,7,13,19],.d [6,2,12,16],.d [11,7,22,235],.d [7,13,17,23]],.p 5 [.p 0 [.d [229,20,24],.d [7,2,16],.d [16,22,26],.d [1,19,116],.d [3,2,19]],.d [7,19,200,214],.d [2,72,85,116],.d [3,6,116,19]],.p 13 [.p 15 [.p 16 [.d [13,229],.d [15,19],.d [17,23],.d [18,24],.d [9,17],.d [11,229]],.d [131,200,256],.d [240,162,203],.d [12,16,22]],.p 12 [.d [5,7,17],.p 18 [.d [15,16],.d [17,23],.d [19,85],.d [13,120],.d [20,26],.d [120,234]],.d [11,9,85],.d [7,15,19]],.p 12 [.d [5,7,16],.d [230,16,85],.d [120,9,20],.d [7,15,19]],.d [11,6,230,23]]]]
private noncomputable def cert0part21 : Tree := .p 10 [.p 3 [.p 22 [.d [1,5,15,19],.d [14,197,39,127],.d [14,1,5,169],.p 21 [.d [14,1,5],.d [19,1,5],.d [20,180,5],.d [13,18,1],.d [16,46,5],.d [2,197,12]],.d [14,19,23,5],.d [14,19,1,5]],.p 0 [.p 22 [.d [2,23,12],.d [4,14,20],.d [2,19,23],.d [2,14,84],.d [2,14,23]],.d [68,4,251,243],.p 61 [.d [14,207,203],.d [8,4,19],.d [2,12,23],.d [0,8,4],.d [4,10,13]],.d [193,23,224,229],.d [68,193,224,229],.d [8,2,19,23]],.p 0 [.d [2,6,256,239],.d [5,1,19,142],.p 25 [.d [1,18,7],.p 219 [.d [5,19],.d [2,10],.d [11,6],.d [19,15],.d [7,218]],.d [22,1,87],.d [48,18,87],.d [0,6,20]],.p 2 [.d [22,1,12],.d [4,25,14],.d [24,6,251],.d [1,4,14],.d [1,10,24]],.d [2,6,256,252],.d [5,25,19,226]]],.p 8 [.p 5 [.d [13,25,7,19],.d [0,4,234,242],.d [2,6,15,19],.d [3,25,7,13],.d [15,19,214,200],.d [10,0,6,239]],.p 5 [.d [1,24,224,233],.d [210,15,19,198],.d [12,24,1,98],.d [3,6,114,252],.d [10,13,1,19]],.p 6 [.d [9,25,105,19],.p 0 [.p 22 [.d [14,224],.d [105,2],.d [14,19],.d [23,224],.d [105,25],.d [3,0]],.d [5,19,68],.d [7,19,54],.d [26,12,268],.d [1,25,19],.d [3,2,19]],.d [3,5,9,105],.d [221,105,37,41],.d [11,7,104,197]],.p 13 [.p 15 [.d [1,7,16],.d [0,14,18],.d [16,22,1],.d [232,16,0],.d [10,14,18]],.p 0 [.d [1,7,22],.d [5,1,19],.d [223,206,255],.d [7,1,24],.d [7,19,25],.d [3,2,19]],.d [16,12,194,199],.d [10,5,16,1],.d [11,6,0,230]]],.p 9 [.p 2 [.d [4,0,17,21],.p 4 [.d [7,23,17],.d [12,26,81],.d [3,1,7],.d [2,215,24],.d [6,260,247],.d [11,7,26]],.d [0,4,21,17],.d [3,199,229,239],.d [61,229,269,251],.d [10,9,0,73]],.p 1 [.d [6,23,0,17],.p 7 [.d [2,25,19],.d [4,0,119],.d [4,6,0],.d [8,26,17],.d [10,9,2],.d [12,0,14]],.d [25,199,19,71],.d [199,21,17,29],.d [3,23,7,17],.d [8,9,255,259]],.p 8 [.p 5 [.d [13,25,19],.d [4,0,13],.d [4,2,13],.d [3,6,229],.d [8,7,106],.d [10,12,0]],.d [6,61,229,251],.d [6,0,120,17]],.p 10 [.d [1,7,13,117],.d [1,229,223,123]],.p 11 [.d [6,12,200,195],.d [110,1,18,60]],.p 1 [.p 16 [.d [14,227,23],.d [232,18,0],.d [17,23,0],.p 19 [.d [21,204],.d [192,158],.d [12,17],.d [14,21],.d [204,207],.d [11,16]],.d [8,23,21],.d [11,121,23]],.d [6,207,236,259],.p 25 [.p 17 [.d [14,232],.d [18,192],.d [12,16],.d [25,16],.d [10,114]],.d [0,80,243],.p 17 [.d [14,20],.d [247,35],.d [12,16],.d [10,114]],.d [20,202,16],.d [3,6,198]],.p 2 [.d [28,16,173],.d [7,122,253],.d [40,199,200],.d [41,0,21]],.d [3,4,16,35]]],.p 9 [.p 4 [.p 7 [.d [2,12,23],.d [4,0,229],.d [9,219,0],.d [4,6,0],.d [8,97,26],.d [24,240,248]],.p 5 [.d [25,229,251],.d [8,221,193],.d [4,2,229],.d [3,221,28],.d [8,7,19],.d [10,12,0]],.d [3,1,7,232],.d [2,5,114,252],.d [74,6,192,253],.d [11,9,197,255]],.p 2 [.d [6,12,0,21],.p 7 [.d [4,219,19],.d [4,109,199],.d [8,97,0],.d [87,121,200]],.d [0,6,12,21],.d [3,22,199,12],.p 0 [.d [22,1,60],.d [1,60,19],.d [1,79,232],.d [24,30,20],.d [7,8,24]]],.p 8 [.d [2,115,19,69],.d [6,2,229,239],.d [6,2,12,16]],.p 11 [.d [6,2,104,124],.d [110,1,18,60]],.p 1 [.d [12,16,198,190],.d [6,2,12,16],.d [198,12,16,68],.p 7 [.d [2,12,16],.d [41,0,16],.d [41,6,12],.d [8,97,26],.d [0,14,235]],.d [3,4,16,35]]],.p 5 [.p 13 [.d [116,97,1,24],.p 16 [.d [116,118,1],.d [117,265,201],.p 23 [.d [21,25],.d [24,1],.d [116,20],.d [118,47],.d [3,255]],.d [8,116,24],.d [9,117,21],.d [11,118,24]],.d [8,14,25,168],.d [118,14,1,24],.d [11,6,251,195],.d [8,116,25,19]],.p 12 [.d [7,232,200,214],.d [7,13,117,1],.d [11,9,255,197],.d [116,4,104,19]],.p 8 [.d [5,7,1,19],.p 9 [.d [210,1,229],.d [7,213,28],.d [11,12,210],.d [106,35,190]],.d [13,0,232,221]],.p 2 [.d [4,13,22,198],.d [7,13,24,198],.d [9,193,13,187],.d [4,28,229,242],.d [3,13,19,75]],.d [3,13,25,205,19],.p 8 [.p 6 [.d [86,9,25],.p 104 [.d [12,240],.d [14,111],.d [118,254],.d [6,11]],.d [9,90,26],.d [7,11,72]],.d [7,232,1,150]]],.p 12 [.p 13 [.p 16 [.d [15,0,21],.d [18,1,24],.d [17,23,0],.d [8,15,18],.d [9,150,0],.d [11,17,221]],.d [5,14,18,1],.p 240 [.d [15,18,235],.d [9,7,21],.d [238,1,260],.d [15,21,161],.d [9,16,252]],.d [11,6,17,0],.d [8,15,19,199]],.p 5 [.d [7,18,1,24],.d [8,4,18,14],.d [7,18,24,1],.d [3,79,25,127],.d [8,4,18,14]],.p 15 [.p 17 [.d [19,235,1],.p 22 [.d [19,20],.d [2,25],.d [19,230],.d [15,20],.d [17,112],.d [3,2]],.d [18,24,1],.d [9,16,20]],.p 230 [.d [13,23,0],.d [9,2,149],.d [16,22,1],.d [8,9,20],.d [11,104,1]],.p 18 [.d [17,20,230],.d [22,204,153],.d [20,13,253],.d [240,34,45],.d [11,19,23]],.d [12,119,7,20],.d [8,219,16,20]],.p 11 [.d [9,13,124,205],.d [127,4,0,242]],.p 7 [.p 2 [.d [17,198,177],.d [9,4,18],.p 17 [.d [15,110],.d [143,123],.d [19,25],.d [22,18],.d [9,222]],.d [3,0,17],.d [4,5,17]],.d [9,219,0,18],.d [4,219,17,31],.d [8,44,124,246]]]]
private noncomputable def cert0part22 : Tree := .p 8 [.p 6 [.p 1 [.d [13,23,2,19],.d [4,13,25,19],.p 0 [.d [2,104,236],.d [25,2,13],.d [13,19,7],.d [2,20,14],.d [3,199,19],.d [8,2,210]],.p 25 [.p 20 [.d [18,14],.d [0,13],.d [13,162],.d [12,19],.d [13,18]],.d [0,21,12],.d [13,192,253],.d [23,13,19],.d [3,5,6]],.d [3,4,13,19],.d [8,6,2,12]],.p 9 [.d [1,13,7,19],.p 10 [.d [8,2,17],.d [9,13,19],.d [2,109,69],.d [2,13,19]],.d [6,8,1,12],.p 10 [.d [8,12,252],.d [19,85,208],.d [12,165,250]],.d [11,2,69,236],.d [13,17,50,31]],.p 3 [.p 5 [.d [13,182,58],.d [25,60,219],.d [25,60,13],.d [8,25,82],.d [0,10,14]],.d [1,5,19,115]],.p 4 [.d [7,13,23,19],.d [221,26,104,236],.d [5,205,234,255],.d [3,1,7,13],.d [5,59,222,243],.d [11,9,197,265]],.p 8 [.d [10,1,19,83],.d [5,1,91,37],.d [40,224,72,241]],.p 11 [.p 9 [.d [124,198,203],.d [4,10,124],.d [10,4,124],.d [4,14,235]],.d [224,16,59,130]]],.p 10 [.p 5 [.d [9,25,15,19],.d [15,19,210,198],.p 4 [.d [7,23,17],.d [2,15,19],.d [3,1,24],.d [72,24,15],.d [11,12,24]],.d [3,6,15,19],.d [8,0,221,132],.p 10 [.p 12 [.d [14,20],.d [13,105],.d [11,4],.d [7,13]],.d [7,13,28]]],.p 9 [.d [1,5,15,19],.d [6,15,19,61],.d [8,6,229,200],.d [11,80,206,252],.p 12 [.d [13,81,19],.d [4,232,86],.d [232,5,254],.d [10,13,19],.d [7,14,80]]],.p 13 [.p 12 [.d [5,14,20],.d [7,117,191],.d [11,9,20],.d [116,2,19]],.d [116,97,191,242],.d [116,97,191,242],.d [11,233,6,2],.d [8,14,207,259]],.p 5 [.d [12,0,240,48],.d [18,210,14,198],.d [4,216,149,254],.d [3,12,6,18],.d [8,12,0,18]]],.p 0 [.p 7 [.p 0 [.d [5,22,224],.d [24,224,229],.d [25,224,195],.d [3,2,20]],.p 5 [.d [0,4,14],.d [24,14,20],.d [3,6,28],.d [10,4,13]],.d [6,2,234,255],.d [6,224,2,247],.p 10 [.p 98 [.d [13,22],.d [232,254],.d [19,130],.d [11,6],.d [9,22]],.d [5,9,13],.d [97,72,18]],.p 2 [.d [36,251,241],.d [4,22,108],.d [199,26,57],.d [3,0,15],.d [4,5,22]]],.p 5 [.d [4,25,243,251],.d [4,25,243,251],.d [3,6,82,24],.d [10,13,25,19]],.p 19 [.p 16 [.d [13,24,160],.d [14,18,24],.d [23,14,269],.d [8,13,24],.d [24,225,234],.d [11,19,36]],.p 18 [.d [16,224,183],.d [25,224,21],.d [174,239,229],.d [25,23,224],.d [10,15,21],.d [11,19,16]],.p 17 [.d [15,197,202],.d [25,14,164],.d [10,20,14],.d [22,25,140],.d [9,16,20],.d [10,18,224]],.d [12,26,66,56],.d [0,24,224,234],.d [11,26,109,149]],.p 7 [.p 5 [.d [202,14,166],.d [3,6,24],.d [10,4,13]],.d [107,234,188,267],.d [6,210,234,183],.d [10,26,98,76],.p 2 [.d [22,202,166],.d [4,108,15],.d [199,24,15],.d [0,3,210],.d [5,4,15]]],.p 7 [.d [5,19,194,199],.d [6,28,252,256],.d [6,224,28,252],.d [10,19,25,199],.d [28,19,25,15]],.p 3 [.d [1,7,22,256],.d [5,25,19,42]]],.p 5 [.p 0 [.d [6,2,234,255],.d [25,107,234,181],.p 6 [.d [189,107,234],.d [7,194,40],.d [3,5,9],.d [7,25,27],.d [11,25,104]],.d [6,28,252,256],.d [3,19,9,85]],.p 6 [.d [25,4,243,251],.p 1 [.d [4,262,245],.d [9,255,259],.d [0,25,4],.d [41,141,255],.d [3,23,28]],.d [3,5,7,25],.p 1 [.d [9,23,19],.d [4,91,204],.d [25,0,9],.d [9,243,264],.d [3,4,29]],.d [11,7,104,1]],.p 4 [.d [6,215,19,200],.d [2,6,234,255],.d [3,215,23,78],.d [1,7,24,127],.d [11,1,24,237]],.p 3 [.d [25,82,228,181],.d [4,25,243,251]],.p 10 [.d [6,227,2,17],.d [6,215,227,200],.d [6,2,105,19]]],.p 5 [.p 0 [.d [16,25,2,12],.d [7,13,19,25],.d [13,194,204,54],.d [1,24,237,134],.d [3,13,24,248]],.p 7 [.d [0,13,4,250],.d [6,9,15,19],.d [6,2,15,19],.d [10,51,83,19],.d [114,72,52,138]],.p 4 [.p 13 [.d [16,20,26],.d [12,23,197],.d [234,21,99],.d [5,61,10],.d [11,78,15]],.d [1,9,13,24],.d [3,1,13,24],.d [6,215,24,190],.d [11,9,24,15]],.d [3,6,82,16,28],.p 10 [.p 12 [.d [13,9,19],.d [223,15,189],.d [11,4,127],.d [7,160,170]],.p 7 [.d [0,9,116],.d [6,116,19],.d [6,9,99],.d [9,234,255]],.p 2 [.d [24,18,14],.d [7,0,16],.d [9,198,73],.d [198,229,93],.d [3,0,60]]]]]
private noncomputable def cert0part23 : Tree := .p 8 [.p 10 [.p 8 [.d [2,6,15,19],.d [0,104,221,236],.d [0,6,16,12]],.p 0 [.d [2,6,17,120],.d [22,120,199,215],.d [5,22,9,26],.d [2,6,17,120],.d [30,19,68,9],.d [8,2,19,96]],.p 9 [.d [2,221,104,232],.d [232,216,197,254],.d [8,1,229,235],.d [11,4,37,254],.d [6,12,0,16]],.p 2 [.p 0 [.d [22,6,251],.d [5,19,62],.d [2,7,19],.d [216,240,188],.d [19,39,142],.d [8,5,210]],.p 7 [.d [5,12,22],.d [9,22,26],.d [4,240,261],.d [8,5,22],.d [12,6,22]],.d [22,101,40,73],.d [221,193,200,236],.d [61,229,269,251]],.p 2 [.d [5,15,62,19],.d [5,13,22,26],.d [9,0,15,73],.d [52,1,13,22],.d [0,4,13,17]]],.p 0 [.p 2 [.p 22 [.d [7,17,21],.d [19,15,98],.d [14,181,232],.d [14,37,256]],.p 0 [.d [5,68,14],.d [24,14,20],.d [25,199,12],.d [8,5,20]],.p 1 [.d [4,21,15],.d [6,68,12],.d [0,4,14],.d [2,20,26],.d [3,199,68],.d [8,62,20]],.p 1 [.d [208,202,257],.d [199,21,200],.d [0,21,219],.d [3,199,68],.d [8,62,20]],.p 4 [.d [5,26,14],.d [24,14,20],.d [3,1,53],.d [61,26,199],.d [11,53,193]],.p 10 [.d [110,253,263],.d [5,9,13],.d [9,18,74]]],.p 5 [.d [2,19,25,15],.d [4,19,25,15],.d [3,60,22,119],.d [8,0,22,82],.d [10,13,25,19]],.p 22 [.p 19 [.d [16,12,26],.d [232,242,178],.p 20 [.d [12,26],.d [17,26],.d [200,256],.d [13,18],.d [22,15],.d [0,25]],.d [22,14,26],.d [0,181,17],.d [11,16,26]],.p 2 [.d [210,1,14],.d [1,14,24],.d [5,14,26],.d [10,7,24]],.p 15 [.d [13,197,255],.d [12,16,26],.d [22,20,181],.d [7,250,46],.d [8,13,232],.d [10,255,197]],.p 14 [.d [13,19,23],.d [6,19,23],.d [11,6,13],.d [7,15,19],.d [9,16,20]],.d [14,24,200,165]],.p 2 [.p 7 [.d [5,26,14],.d [6,12,21],.d [6,4,15],.d [0,8,5],.d [2,10,98],.p 26 [.d [19,123],.d [51,24],.d [6,194],.d [37,23],.d [2,51]]],.d [22,210,1,231],.d [22,27,12,269],.p 5 [.d [22,202,166],.d [3,22,40],.d [0,8,60],.d [55,53,22]],.d [10,24,77,14]],.p 2 [.d [19,25,199,15],.d [22,31,251,186],.p 22 [.d [19,25,31],.d [25,31,254],.d [19,182,14],.d [24,14,20]],.d [30,1,24,14],.d [10,1,22,269]],.d [8,61,224,58,182]],.p 10 [.p 5 [.d [0,200,214,236],.p 12 [.d [13,2,105],.d [210,20,14],.d [11,2,17],.d [5,10,13],.d [210,15,19]],.d [4,86,240,261],.d [3,60,25,14],.p 10 [.d [104,253,236],.d [2,12,214]]],.p 5 [.d [0,82,200,240],.d [4,86,240,261],.d [4,119,198,252],.d [3,60,25,119],.d [10,9,13,22]],.p 2 [.d [7,13,253,192],.p 0 [.d [104,26,236],.d [5,22,210],.d [22,13,186],.d [22,13,39]],.d [7,13,22,1],.d [7,1,13,22],.d [5,97,36,229]],.p 5 [.d [2,15,25,19],.d [210,15,19,39],.d [7,18,22,214],.d [3,2,12,6]]],.p 10 [.p 0 [.d [6,2,252,256],.d [5,62,229,251],.d [6,215,19,200],.p 2 [.d [6,17,21],.d [9,22,26],.d [22,6,251],.d [5,27,22],.d [10,9,27]],.d [2,6,19,130]],.p 0 [.d [6,215,200,232],.d [5,62,229,251],.d [2,6,12,252],.d [6,215,200,232],.d [7,25,181,251]],.p 5 [.d [9,104,25,19],.d [0,12,6,200],.d [0,9,104,260],.d [3,0,9,104]],.p 9 [.d [210,105,30,150],.d [2,12,240,209],.d [11,210,2,105],.d [2,6,12,240]]],.p 10 [.p 0 [.p 9 [.d [1,13,60],.d [6,2,15],.d [10,7,16],.d [11,2,210],.d [2,13,232]],.d [5,9,15,19],.d [9,13,22,26],.d [9,13,22,26],.d [1,19,15,92]],.p 9 [.d [2,115,210,19],.d [6,0,12,16],.d [11,7,22,235],.d [7,13,17,28]],.p 5 [.d [2,116,25,19],.d [0,12,73,150],.d [0,210,116,150],.d [3,0,6,116]],.p 13 [.d [0,18,206,230],.d [12,2,134,157],.d [12,16,39,197],.d [11,6,0,230]]]]
private noncomputable def cert0part24 : Tree := .p 8 [.p 10 [.p 8 [.p 5 [.d [13,192,253],.d [0,4,13],.d [0,4,83],.d [10,0,14]],.d [1,104,7,19],.p 7 [.d [0,2,16],.d [5,16,37],.d [6,9,19],.d [6,4,16],.d [10,2,98],.d [15,25,19]]],.p 9 [.d [1,4,13,17],.d [7,13,25,19],.d [8,6,229,235],.d [10,2,229,25],.d [11,4,25,151],.p 13 [.d [12,16,25],.d [14,253,263],.d [25,143,251],.d [10,12,235],.d [11,6,14],.d [8,80,116]]],.p 2 [.d [9,13,25,19],.d [9,13,25,19],.d [1,4,13,19],.d [1,7,13,19],.d [4,13,25,19]],.p 5 [.p 0 [.d [14,20,24],.d [2,7,19],.d [14,202,166],.d [25,19,42],.d [5,8,69]],.d [12,25,73,240],.d [2,25,72,19],.d [8,0,53,260]],.p 12 [.p 17 [.d [15,25,19],.d [235,25,229],.p 14 [.d [13,143],.d [6,101],.d [22,56],.d [11,13],.d [12,15],.d [17,9]],.d [12,18,223],.d [22,18,58],.d [9,25,16]],.d [5,13,17,51],.p 13 [.d [15,25,21],.d [15,21,25],.d [11,6,132],.d [8,219,16]],.d [11,4,127,207],.d [7,13,17,256]]],.p 5 [.p 0 [.d [87,20,24,229],.d [2,6,19,15],.p 6 [.d [25,27,219],.d [26,9,15],.d [224,73,91],.d [8,1,79],.d [11,7,26]],.d [25,31,181,251],.d [8,5,19,42]],.p 4 [.d [214,15,19,48],.d [1,19,101,132],.d [5,2,6,15],.p 7 [.d [2,0,260],.d [6,222,260],.d [5,8,0],.d [2,81,25],.d [74,59,203]],.d [11,9,25,15]],.p 4 [.d [2,6,23,12],.d [1,24,101,132],.d [2,25,74,181],.d [11,2,25,107]],.p 8 [.d [1,72,105,19],.d [0,6,82,16]],.d [10,13,25,53,19]],.p 10 [.p 0 [.p 6 [.d [1,22,7],.d [37,254,260],.d [221,22,26],.d [8,1,7],.d [11,7,104]],.d [81,69,19,142],.d [6,52,260,247],.d [37,7,260,254],.p 1 [.d [6,19,23],.d [25,7,19],.d [2,6,19],.d [2,42,19],.d [8,86,19]]],.p 0 [.d [2,6,234,255],.d [81,69,19,142],.p 7 [.d [5,86,51],.d [12,48,265],.d [4,25,98],.d [6,101,19]],.d [37,9,119,181],.d [2,6,12,252]],.p 5 [.d [7,13,192,253],.d [0,12,87,48],.d [0,4,234,242]],.p 0 [.d [6,12,22,18],.d [5,69,15,19],.d [2,6,12,18],.d [7,37,254,260],.d [19,15,214,48]]],.p 5 [.p 0 [.d [10,1,14,24],.d [10,1,19,142],.p 10 [.d [27,253,236],.d [2,86,240],.d [5,9,104],.d [9,189,105]],.d [10,25,181,251]],.p 10 [.d [4,25,243,251],.d [4,25,243,251],.d [5,7,104,1],.d [7,1,127,242]],.p 81 [.d [4,25,243,251],.d [4,25,243,251],.d [2,82,25,181]],.p 104 [.d [12,39,228,197],.p 1 [.d [23,107,19],.d [6,106,202],.d [4,2,25],.d [0,107,46],.d [2,25,107]],.p 1 [.d [23,107,19],.d [6,20,21],.d [4,2,25],.d [0,46,107],.d [2,25,107]],.d [11,6,215,230]]],.p 5 [.p 0 [.d [6,10,22,16],.d [6,10,16,202],.d [6,10,16,202],.d [1,10,19,83]],.p 6 [.d [1,10,83,19],.d [10,25,4,16],.d [10,25,83,19],.d [11,7,25,137]],.d [81,4,83,25,19],.p 6 [.p 1 [.d [16,190,34],.d [4,2,228],.d [0,25,15],.d [2,15,19]],.d [7,25,107,19],.d [4,7,25,16],.d [11,13,197,160]]]]
private noncomputable def cert0part25 : Tree := .p 9 [.p 4 [.p 12 [.d [13,1,7,19],.d [9,5,19,23],.d [20,224,24,110],.d [10,13,19,1],.d [5,15,19,1]],.p 3 [.p 23 [.d [16,123,2],.d [1,14,24],.d [232,24,130],.d [16,22,185],.d [18,24,14]],.p 1 [.d [23,8,50],.d [8,25,2],.d [8,25,2],.d [43,14,24],.d [6,77,192]],.p 10 [.d [8,14,24],.d [9,12,24],.d [9,2,69],.d [12,207,192],.d [5,127,207]],.p 0 [.d [207,14,20],.d [61,22,26],.d [2,19,222],.p 22 [.d [232,128],.d [2,76],.d [19,252],.d [23,14],.d [24,68]],.d [1,22,256],.d [61,7,19]],.p 2 [.d [5,22,207],.d [0,222,230],.d [1,5,257],.d [4,206,25],.d [5,9,77]]],.p 1 [.d [5,77,14,20],.p 23 [.d [70,16,68],.d [3,19,92],.d [70,232,130],.d [16,70,68],.d [77,5,236]],.d [3,8,77,14],.d [77,5,20,14],.d [23,19,55,83],.d [8,9,77,184]],.p 1 [.d [24,20,87,229],.d [23,222,189,238],.d [3,8,24,14],.d [6,23,2,19],.d [26,88,53,259],.d [8,9,23,19]]],.p 6 [.p 1 [.p 7 [.d [2,19,25],.d [4,12,21],.d [8,10,19],.d [4,6,26],.d [8,19,25],.d [9,224,205],.d [12,14,24]],.d [23,19,104,217],.p 0 [.d [23,7,259],.d [20,210,219],.d [20,26,198],.d [26,20,71],.d [3,19,31],.d [8,19,23]],.p 26 [.d [18,7,24],.d [21,200,193],.d [2,18,124],.d [0,21,219],.d [4,6,19]],.p 4 [.d [3,12,24],.d [3,71,19],.d [42,26,192]],.d [9,6,23,206]],.p 8 [.d [1,13,7,19],.d [107,26,125,184],.p 0 [.d [13,26,22],.d [210,19,81],.d [7,13,19],.p 13 [.d [224,23],.d [14,23],.d [20,252],.d [210,5],.d [11,6],.d [8,87]],.d [1,19,25],.d [210,2,19]],.d [6,9,1,227],.d [7,213,19,47]],.p 3 [.p 5 [.d [25,217,19],.d [3,10,24],.d [4,12,22],.d [4,2,19],.d [8,29,260],.d [10,13,24]],.p 8 [.d [1,10,19],.p 1 [.d [25,19],.d [0,23],.d [25,50],.d [3,4],.d [8,6]],.d [6,9,5],.d [1,210,86]],.d [25,107,2,19],.d [210,2,67,19],.d [4,1,263,196]],.p 4 [.d [5,94,19,23],.p 3 [.d [1,194,260],.d [8,193,209],.d [69,1,114],.d [1,37,260]],.d [23,19,53,218]],.p 9 [.d [8,12,26,184],.d [8,217,40,19],.d [8,91,26,235]],.d [11,13,95,59,203]],.p 10 [.p 3 [.d [2,213,234,255],.d [8,12,2,23],.d [14,23,224,80],.d [1,14,224,24],.d [2,6,12,23]],.p 8 [.d [3,15,19,41],.d [6,71,120,17],.d [5,224,14,23],.d [9,6,12,23],.d [7,13,17,23]],.p 9 [.d [8,2,12,23],.d [2,12,122,156]],.p 5 [.d [13,117,0,23],.d [4,232,58,104],.d [8,88,19,23],.d [4,2,13,117],.d [3,6,24,120],.d [7,8,24,126]],.p 12 [.p 13 [.d [16,20,26],.d [8,14,18],.d [240,59,192],.d [11,6,235],.d [8,14,123]],.d [4,15,238,52],.p 127 [.p 18 [.d [127,235],.d [17,23],.d [19,23],.d [13,23],.d [20,159],.d [11,120]],.d [17,230,26],.d [17,230,162],.d [8,17,23]],.d [206,19,219,75]]],.p 6 [.p 8 [.d [14,210,45,202],.d [6,120,200,195],.d [10,95,19,23],.d [7,213,19,47],.p 13 [.d [12,16,25],.d [15,19,25],.d [14,111,20],.d [10,12,210],.d [11,6,213]]],.p 1 [.d [14,26,5,20],.d [8,3,14,26],.d [13,23,19,217],.d [47,2,13,19],.d [4,3,13,19]],.p 8 [.p 5 [.d [14,26,184],.d [3,10,14],.d [4,12,25],.d [4,201,121],.d [8,217,24],.d [10,12,0]],.d [1,10,14,24],.d [1,7,24,240],.d [1,5,14,37]],.p 4 [.d [8,12,40,24],.d [3,7,76,237],.d [1,5,110,253]],.d [11,8,40,123,24]],.p 10 [.p 3 [.d [110,224,207,203],.d [8,1,110,24],.d [2,110,210,23],.d [4,1,110,253],.d [6,23,71,19]],.p 8 [.d [3,110,26,239],.d [6,2,229,23],.d [7,213,192,253],.d [2,13,19,23]],.p 12 [.d [97,110,80,23],.d [4,13,19,67],.d [97,230,80,20],.d [116,2,104,19]],.p 2 [.d [97,110,207,203],.p 110 [.d [13,112,0],.p 18 [.d [15,24],.d [112,23],.d [21,59],.d [13,21],.d [26,22],.d [11,229]],.d [112,15,21],.d [11,6,104],.d [7,216,112]],.d [7,1,18,24],.d [206,26,230,203],.d [4,15,93,259]]],.p 16 [.p 14 [.p 13 [.d [12,22,26],.d [6,8,19],.p 233 [.d [235,252],.d [10,2],.d [18,24],.d [11,13],.d [14,12]],.d [10,12,21],.d [11,14,6],.d [8,122,93]],.p 17 [.d [16,124,254],.d [237,22,26],.d [12,19,23],.d [237,200,256],.d [10,237,22]],.d [11,6,122,202],.d [7,13,17,23]],.p 17 [.p 14 [.p 252 [.d [19,22],.d [237,104],.d [17,22],.d [21,25],.d [18,0]],.d [11,122,6],.d [12,233,71]],.p 16 [.d [23,159,192],.d [8,249,257],.d [11,121,89]],.p 232 [.d [10,2,19],.d [4,12,200],.d [17,12,237],.p 19 [.d [18,22],.d [20,24],.d [14,237],.d [158,192],.d [11,121]],.d [16,237,218]],.p 12 [.d [235,255,197],.d [4,232,18],.d [10,235,26],.d [14,7,18]],.p 155 [.d [232,21,25],.d [19,232,235],.d [252,232,261],.d [11,16,121]],.p 10 [.d [2,19,213],.d [232,224,19],.d [12,240,24]]],.p 23 [.p 1 [.d [6,21,68],.d [8,3,21],.d [68,251,195],.d [2,247,255],.d [4,3,21]],.p 3 [.d [1,8,22],.d [10,2,232],.d [56,206,25],.d [1,4,23],.d [6,218,22]],.d [232,142,240,26],.d [16,235,76,195],.p 18 [.d [20,239,253],.d [21,25,140],.d [21,235,25],.d [10,17,253],.d [11,16,121]],.p 4 [.d [1,12,63],.d [1,24,56],.d [1,211,224]]],.p 17 [.p 14 [.p 232 [.d [10,2],.d [4,12],.d [12,17],.d [23,203],.d [16,122]],.d [11,122,6],.d [12,21,71]],.p 18 [.p 203 [.d [24,213],.d [8,1],.d [23,232],.d [17,24],.d [1,58],.d [3,6]],.d [235,19,203],.d [252,141,260],.d [17,10,21],.d [11,16,121]],.p 12 [.d [235,232,261],.d [4,20,219],.d [235,10,26],.d [14,116,7]],.p 24 [.d [2,19,25],.d [19,213,218],.d [203,92,189],.d [4,2,19]],.d [19,127,226,217]],.p 8 [.d [235,1,17,60],.d [6,17,23,129],.d [10,94,23,24],.d [235,7,17,23]],.d [11,121,89,18,24]]]
private noncomputable def cert0part26 : Tree := .p 1 [.p 23 [.p 16 [.p 13 [.d [12,18,2],.d [8,18,2],.d [15,2,19],.d [12,18,69],.d [11,235,6],.d [122,8,123]],.p 14 [.d [2,241,263],.d [9,15,21],.d [19,15,2],.d [11,122,124],.d [12,21,71],.d [122,9,123]],.d [24,236,67,256],.d [236,8,18,2],.d [9,21,135,148],.d [11,120,163,232]],.p 3 [.d [8,2,14,20],.d [107,232,21,25],.p 0 [.d [200,244,254],.d [210,19,142],.d [2,19,25],.d [24,26,20],.d [1,19,142],.d [210,19,25]],.d [4,23,1,14],.d [2,69,14,20]],.p 15 [.d [2,162,236,104],.p 255 [.d [16,205,267],.d [22,236,230],.d [23,18,2],.d [26,181,17],.d [19,1,128],.d [15,18,224]],.p 8 [.d [3,14,47],.d [10,22,6],.d [210,232,14],.d [1,9,22],.d [15,13,22]],.p 12 [.d [4,255,141],.d [9,246,255],.d [20,7,260],.d [10,13,22]],.d [8,153,2,244],.d [114,18,22,217]],.p 16 [.p 21 [.d [18,204,136],.d [120,142,195],.d [18,24,205],.d [22,13,50],.d [1,13,19]],.p 236 [.d [15,176,195],.d [9,20,87],.d [21,181,17],.d [15,2,252],.d [14,15,111]],.d [236,8,24,20],.d [9,239,251,195],.d [11,120,24,220]],.p 18 [.p 21 [.d [16,26,104],.d [18,14,2],.d [26,249,243],.d [18,20,26],.d [179,249,206],.d [47,14,19]],.d [20,203,236,59],.d [25,13,19,2],.d [20,10,26,236],.d [11,16,20,26]],.p 4 [.d [3,162,239,110],.d [3,24,20,14],.d [3,26,20,236]]],.p 6 [.p 8 [.d [1,13,19,60],.d [10,26,14,184],.d [7,13,19,25],.d [1,9,104,19],.d [15,213,19,198]],.p 9 [.d [10,26,125,184],.d [6,8,2,19],.d [19,25,55,233],.d [14,2,235,25]],.p 3 [.d [23,14,198,210],.d [1,210,219,19],.d [10,236,49,259],.p 210 [.d [25,14,185],.d [6,60,220],.d [8,224,38],.d [225,0,12]],.d [1,4,23,14]],.p 4 [.d [5,205,125,255],.d [1,7,23,19],.p 5 [.d [217,190,258],.d [3,7,24],.d [8,24,14],.d [7,225,24]]],.p 9 [.d [1,10,91,175],.d [1,10,91,175],.d [8,40,17,179]],.d [11,25,2,104,236]],.p 3 [.p 8 [.d [6,23,120,0],.d [10,23,0,14],.d [210,23,14,198],.d [1,9,19,67],.d [13,23,198,19]],.p 8 [.d [6,10,194,260],.p 210 [.d [25,7,19],.d [3,2,14],.d [4,6,0],.d [8,19,132],.d [10,0,13]],.p 10 [.d [9,125,255],.d [9,2,19],.d [210,12,252],.d [7,164,160]],.d [1,6,10,19],.d [10,0,122,145]],.p 8 [.d [210,22,234,93],.p 10 [.d [9,12,22],.d [9,2,232],.d [210,12,22],.d [7,18,22]],.p 210 [.d [25,206,19],.d [4,0,6],.d [10,0,13]],.d [1,89,22,216],.p 13 [.d [12,16,22],.p 15 [.d [14,176],.d [16,22],.d [23,20],.d [232,14],.d [10,22]],.d [16,20,110],.d [210,10,235],.d [11,6,15]]],.d [1,4,23,19,225],.p 2 [.d [25,88,227,236],.d [8,25,14,185],.d [1,26,5,257],.d [4,206,25,19],.d [9,219,25,19]]],.p 0 [.p 25 [.p 20 [.d [12,18,2],.d [12,19,224],.d [13,17,2],.d [18,2,14]],.p 3 [.d [10,23,14],.d [0,22,174],.d [1,4,14],.d [25,2,6]],.p 0 [.d [26,22,219],.d [26,193,22],.d [3,24,14],.d [8,2,14]],.p 24 [.d [19,192,142],.d [21,112,239],.d [23,192,17],.d [0,19,128],.d [4,17,216]],.d [23,38,198,14],.p 3 [.d [6,10,22],.d [0,199,80],.d [1,4,23]]],.p 20 [.d [19,15,213,205],.d [25,258,216,237],.d [114,210,268,249],.d [18,24,210,14],.d [19,15,213,205]],.p 20 [.d [25,13,19,7],.p 26 [.d [21,219,224],.d [25,19,7],.d [0,18,24],.d [1,18,124],.d [4,18,124]],.d [26,184,216,254],.d [25,13,19,224],.d [25,19,223,232]],.p 26 [.p 19 [.d [20,2,16],.d [24,12,18],.d [20,24,160],.d [11,20,24]],.p 18 [.d [20,24,14],.d [25,2,14],.d [23,251,104],.d [20,10,24],.d [11,19,23]],.d [1,25,21,162],.d [4,25,162,14]],.p 3 [.p 19 [.d [24,20,14],.d [26,20,14],.d [12,23,112],.d [178,204,248],.d [11,20,16]],.d [2,25,210,19],.d [1,4,68,19],.d [30,20,87,180]],.p 8 [.d [2,6,19,130],.d [210,2,19,15],.d [1,210,9,202],.d [210,2,19,15]]],.p 26 [.p 18 [.p 23 [.d [3,16,105],.d [20,16,35],.d [21,15,192],.d [26,18,122],.d [1,3,4]],.d [20,68,14,269],.p 20 [.d [21,130,224],.d [21,38,193],.d [12,19,224],.d [21,105,239]],.d [26,23,200,14],.p 10 [.d [3,15,192],.d [8,17,31],.p 9 [.d [6,12],.d [1,8],.d [10,2],.d [17,240]],.d [9,2,15],.d [12,69,252]],.d [11,19,221,227]],.p 0 [.d [20,192,14,55],.d [2,19,25,222],.d [26,24,219,240],.d [19,68,210,219],.d [2,8,19,176]],.p 18 [.p 21 [.d [25,13,19],.d [2,16,25],.d [18,104,232],.d [152,25,105],.d [23,14,19]],.p 23 [.d [25,20,163],.d [232,253,266],.d [20,186,14],.d [1,3,4]],.d [20,68,14,186],.d [21,25,10,105],.d [11,21,68,89]],.p 0 [.p 19 [.d [178,248,242],.d [12,21,112],.d [20,24,248],.d [11,18,24]],.d [200,193,251,243],.d [68,210,251,110],.d [8,224,264,186]],.p 4 [.d [6,12,250,264],.d [1,3,43,44],.d [2,42,19,95]]],.p 4 [.p 3 [.d [25,193,232,254],.d [23,107,219,19],.d [23,61,219,19],.d [2,23,42,12]],.p 3 [.p 25 [.d [20,61,186],.d [28,261,240],.d [61,259,218],.d [23,77,61],.d [3,50,201]],.d [2,23,107,19],.d [2,23,61,14],.d [201,23,197,229]],.p 3 [.d [26,199,184,229],.d [23,42,10,19],.d [199,23,0,173],.d [2,5,23,14]]],.p 8 [.p 9 [.d [6,2,234,255],.d [107,205,236,259],.p 10 [.d [3,71,13],.d [8,110,191],.d [71,243,251],.d [213,94,112]],.d [50,213,234,255]],.p 6 [.p 107 [.d [3,213,15],.d [213,2,12],.d [9,206,235],.d [206,18,57]],.d [3,9,184,19],.d [4,9,26,69],.d [11,9,104,236]],.p 6 [.p 206 [.d [213,21,268],.d [3,107,28],.d [3,213,194],.d [2,213,105]],.d [3,9,184,19],.d [4,9,26,236],.d [11,9,69,123]],.p 6 [.d [7,13,250,260],.d [3,9,13,184],.d [4,9,69,26],.d [11,9,206,123]]]]
private noncomputable def cert0part27 : Tree := .p 9 [.p 12 [.p 6 [.d [1,5,15,19],.p 8 [.d [1,60,15],.d [7,107,19],.d [7,5,19],.d [6,9,1],.d [13,236,253]],.d [13,25,19,105],.d [4,7,13,19],.d [9,8,40,19],.d [11,5,14,123]],.p 9 [.d [107,219,190,258],.d [7,112,201,207],.p 10 [.d [2,6,121],.d [7,232,70],.d [12,6,227],.d [5,14,18]]],.p 6 [.d [1,5,249,158],.p 8 [.d [1,13,17],.d [10,222,20],.d [7,5,237],.d [9,6,1],.p 15 [.d [237,111],.d [17,23],.d [236,251],.d [12,232],.d [114,236]]],.p 3 [.p 17 [.d [237,23],.d [19,235],.d [25,158],.d [25,84],.d [9,237],.d [10,18]],.d [8,201,17],.d [5,114,20],.d [2,17,190],.d [4,1,207]],.d [4,224,191,246],.d [9,8,217,20],.d [11,13,82,124]],.p 10 [.d [235,51,80,245],.d [97,127,19,70],.d [9,97,13,19],.p 127 [.d [230,235,220],.d [17,13,23],.d [17,13,23],.d [8,17,162]]],.p 7 [.d [2,6,15,19],.d [10,6,236,259],.d [4,14,208,204],.d [89,0,116,139],.d [9,10,87,19]]],.p 10 [.p 3 [.d [2,23,237,245],.d [14,224,80,207],.p 0 [.d [7,237,258],.d [210,22,218],.d [2,14,190],.d [7,22,77],.d [31,1,19],.d [210,19,219]],.d [4,1,237,245],.p 2 [.d [206,6,22],.d [0,6,121],.d [206,1,257],.d [4,77,14],.d [9,10,201]]],.p 8 [.d [3,232,41,129],.p 6 [.d [1,13,17],.d [3,5,14],.d [4,7,13],.d [8,9,1],.d [11,232,238]],.p 7 [.d [2,14,49],.d [4,6,210],.d [9,10,2],.d [12,192,196]],.d [9,5,1,105],.p 5 [.d [0,13,17],.d [4,2,13],.d [3,6,120],.d [10,12,16]]],.p 9 [.d [2,6,229,239],.d [2,122,69,156]],.p 12 [.p 7 [.d [2,116,19],.d [4,6,116],.d [5,98,20],.p 12 [.z]],.p 97 [.d [2,13,29],.d [4,6,20],.d [5,98,20]],.p 116 [.d [227,22,242],.d [117,13,23],.d [117,233,23],.d [236,8,154]]],.d [7,18,126,211,191]],.p 12 [.p 6 [.d [8,14,26,20],.d [1,7,238,260],.d [8,14,193,200],.d [4,8,26,91],.d [11,8,40,123]],.p 6 [.d [8,14,20,26],.d [1,13,7,17],.d [8,14,193,200],.d [4,8,26,91],.d [11,8,124,40]],.p 10 [.d [224,3,13,19],.d [6,127,227,200],.d [9,8,2,112],.d [97,112,13,1]],.p 6 [.d [19,104,116,25],.d [13,19,105,40],.d [8,19,25,233],.d [4,7,19,40],.d [11,13,5,1]]],.p 10 [.p 12 [.d [110,60,235,194],.p 3 [.d [110,23,188],.d [8,1,110],.d [2,110,20],.d [4,1,110],.d [6,218,229]],.d [10,230,3,235],.d [7,116,3,19]],.p 7 [.d [8,12,252,269],.d [4,6,12,58],.d [97,2,98,29],.d [8,2,213,19]],.p 2 [.p 110 [.p 111 [.d [232,118],.d [239,267],.d [21,142],.d [8,232],.d [11,120]],.d [232,104,24],.d [227,24,135],.d [11,6,21],.d [12,7,21]],.d [7,191,238,260],.d [229,77,199,203],.d [3,110,200,235],.d [4,5,110,202]],.p 12 [.d [2,110,18,69],.d [127,2,69,238],.d [7,112,80,207]]],.p 12 [.p 7 [.d [2,13,17,49],.p 10 [.d [2,8,17],.d [12,8,243],.d [8,216,18]],.d [4,6,15,227],.p 8 [.d [104,205,99],.d [6,210,99],.p 0 [.d [239,262],.d [81,210],.d [26,24],.d [1,19],.d [210,2]]],.p 12 [.d [14,81,251],.d [10,14,235]]],.p 7 [.d [16,20,26,5],.d [114,16,20,52],.d [4,6,16,20],.p 8 [.d [205,16,20],.d [6,210,237],.d [237,0,144]],.d [12,114,14,20]],.p 10 [.d [97,3,13,17],.p 8 [.d [3,104,117],.d [5,117,240],.d [97,5,104],.d [238,251,260]],.d [97,127,242,259]],.p 14 [.d [104,116,19,217],.p 16 [.d [116,18,210],.d [17,213,191],.d [19,23,5],.d [116,235,151],.d [11,121,120]],.d [17,116,21,210],.d [11,6,17,104]]]]
private noncomputable def cert0part28 : Tree := .p 3 [.p 9 [.p 1 [.d [23,6,71,19],.p 7 [.p 2 [.d [21,193],.d [3,10],.d [1,26],.d [3,199],.d [4,77],.d [9,71]],.d [8,10,26],.d [4,6,51],.d [8,26,22],.d [9,26,224],.d [12,26,14]],.d [3,8,255,259],.p 6 [.d [8,19,233],.d [3,25,50],.d [4,69,205],.d [1,8,9],.d [11,94,20]],.d [42,77,192,257],.d [9,8,25,19]],.p 12 [.d [10,1,22,125],.d [10,237,190,258],.d [120,255,197,216],.d [10,19,222,25]],.p 6 [.d [121,198,212,45],.p 213 [.d [13,24,190],.d [3,10,14],.d [8,25,96],.d [10,12,25],.d [11,5,62]],.d [3,43,217,19],.d [4,8,25,91],.d [11,8,25,233]],.p 10 [.d [3,7,237,258],.d [8,2,110,25],.d [12,211,1,84],.d [7,1,127,242]],.p 1 [.p 23 [.d [232,21,25],.d [232,235,25],.d [203,244,254],.d [16,123,22]],.d [6,16,77,22],.d [3,8,255,259],.p 0 [.p 16 [.d [14,90],.d [23,17],.d [19,192],.d [23,46],.d [8,218],.d [11,89]],.d [25,213,16],.d [198,7,20],.d [49,20,24],.d [3,193,19],.d [7,61,19]],.p 50 [.d [25,254,185],.d [7,21,25],.d [4,70,71],.d [2,70,77]]]],.p 8 [.p 9 [.d [23,61,94,19],.d [12,6,23,0],.d [8,1,110,235],.d [6,10,23,229],.d [6,23,61,237]],.p 9 [.d [6,10,23,0],.d [23,222,238,28],.d [8,1,10,14],.d [23,50,237,31],.d [10,7,23,19]],.p 61 [.d [0,23,221,238],.d [3,0,9,23],.d [4,2,23,70],.d [10,13,23,208]],.p 1 [.d [86,190,237,258],.p 23 [.d [105,106,0],.d [105,0,239],.d [106,184,185],.d [18,0,236]],.d [6,68,229,251],.d [6,23,0,229]],.p 9 [.d [6,71,23,120],.d [10,23,237,0],.d [7,10,23,19],.d [13,23,0,17]]],.p 1 [.p 9 [.d [107,51,19,83],.d [2,14,69,20],.d [1,8,110,253],.p 7 [.d [2,49,110],.d [10,8,110],.d [4,51,6],.d [8,0,98],.d [12,81,21]],.d [10,2,16,20]],.p 23 [.d [9,5,26,15],.d [9,5,15,26],.d [232,184,185,235],.d [232,18,5,142]],.p 23 [.d [9,25,15,19],.d [9,25,15,19],.d [184,232,21,95],.d [232,18,5,142]],.p 23 [.d [44,26,5,15],.d [44,20,26,5],.d [185,232,5,142],.d [25,44,21,193]],.d [23,51,107,19,83]],.p 1 [.p 2 [.p 9 [.d [206,62,24],.d [10,0,14],.d [1,8,14],.d [2,10,207],.d [16,189,173]],.d [22,206,49,214],.d [1,222,264,243],.d [4,54,61,77],.d [10,0,21,219]],.p 23 [.d [2,62,68,16],.d [232,62,68,55],.d [2,16,62,68],.d [18,22,199,215]],.p 23 [.d [68,2,16,105],.d [68,2,15,19],.d [68,2,122,256],.d [9,195,165,135]],.p 23 [.d [44,0,21,15],.d [44,0,15,21],.p 44 [.d [199,206,16],.d [10,185,16],.d [2,10,232],.d [185,142,160]],.d [68,44,21,193]],.p 2 [.d [23,62,0,229],.d [8,23,14,188],.d [4,77,8,22],.d [9,0,23,219]]],.p 1 [.p 5 [.d [24,107,219,20],.d [8,25,19,233],.d [4,2,25,107],.d [8,0,260,238],.d [10,70,120,197]],.p 23 [.d [5,9,26,15],.d [5,9,22,26],.d [5,9,176,255],.d [5,9,123,171]],.p 23 [.d [0,6,232,18],.d [232,0,6,254],.d [0,6,16,173],.d [25,207,6,195]],.d [23,51,107,19,83],.p 8 [.d [6,25,229,235],.d [5,23,219,19],.d [206,0,23,230],.d [5,23,197,125]]]]
private noncomputable def cert0part29 : Tree := .p 9 [.p 70 [.p 1 [.d [23,213,19,222],.d [8,2,19,25],.d [213,222,268,256],.p 71 [.d [77,2,184],.d [43,10,21],.d [43,0,21],.d [44,2,193],.d [12,14,192]],.d [9,70,77,227]],.p 8 [.d [1,3,71,13],.d [107,50,125,267],.d [61,125,192,196],.d [70,1,9,227],.p 71 [.d [0,122,145],.d [9,114,24],.d [2,12,14]]],.p 3 [.p 23 [.d [50,16,123],.d [1,71,24],.d [50,15,19],.d [16,71,22],.d [25,50,19]],.d [1,71,263,253],.d [25,107,219,19],.p 25 [.d [30,206,18],.d [5,218,22],.d [0,17,208],.d [23,37,208],.d [1,24,71]]],.p 9 [.d [1,12,24,63],.d [8,198,19,233],.d [1,5,237,142]],.d [11,5,14,50,123]],.p 12 [.p 10 [.d [3,13,24,162],.d [71,13,24,162],.d [9,71,232,24],.d [12,239,28,56],.d [2,5,14,18]],.p 10 [.d [3,14,20,24],.d [71,20,24,126],.d [9,71,20,24],.d [12,97,232,24],.d [2,5,126,18]],.p 13 [.p 2 [.d [122,259,196],.d [71,24,257],.d [10,3,24],.d [77,16,201],.d [3,21,17],.d [9,10,232]],.d [5,126,193,246],.p 126 [.d [20,249,2],.d [2,246,160],.d [11,13,70],.d [9,235,20]],.d [11,70,235,2],.d [126,8,2,245]],.p 10 [.d [3,71,124,149],.d [5,2,124,246],.d [9,5,116,19],.d [2,80,19,85]]],.p 70 [.p 8 [.d [1,3,14,24],.d [70,77,229,235],.d [10,215,19,25],.d [71,25,243,251],.d [5,125,204,250]],.p 1 [.d [23,2,13,19],.d [8,3,14,24],.d [39,13,25,19],.p 77 [.d [14,18,24],.d [2,193,215],.d [23,68,13],.d [193,14,34]]],.p 1 [.d [3,43,14,24],.p 50 [.d [14,48,30],.d [3,23,14],.d [71,77,237],.d [1,77,14],.d [9,71,218]],.d [3,8,14,20],.d [3,8,77,14]],.d [11,1,13,217,207]],.p 10 [.p 2 [.p 3 [.d [71,23,19],.d [1,8,110],.d [2,207,110],.d [70,218,71]],.p 3 [.d [23,110,193],.d [1,8,24],.d [2,39,22],.d [70,218,202]],.d [50,71,77,230],.p 71 [.d [10,8,24],.d [8,213,229],.d [12,0,233]]],.p 8 [.d [3,1,110,24],.d [70,232,24,227],.d [71,232,28,238],.d [5,110,192,253]],.p 12 [.d [230,79,192,253],.d [71,230,20,24],.p 116 [.d [110,112,260],.d [236,104,162],.d [23,233,19],.d [8,211,236]]],.d [71,211,18,230,191]],.p 2 [.p 218 [.p 24 [.d [28,260,266],.d [17,23,0],.d [16,36,141],.d [16,17,77]],.d [1,3,8,17],.d [3,70,17,21],.d [8,219,232,21],.d [10,154,141,158]],.p 71 [.d [10,8,77,246],.d [77,17,63,104],.d [12,14,81,77]],.p 10 [.d [71,3,24,232],.d [12,3,213,16],.p 3 [.d [127,25,129],.d [8,1,24],.d [2,39,22],.d [80,70,253]]],.p 1 [.d [77,5,16,20],.d [70,21,17,211],.d [50,77,8,17],.d [77,213,16,20]],.p 3 [.p 211 [.p 23 [.d [232,18],.d [1,200],.d [232,142],.d [24,21],.d [200,77]],.d [10,71,24],.d [10,12,24],.d [5,216,24]],.d [1,8,19,203],.d [201,203,19,90]]]]
private noncomputable def cert0part30 : Tree := .p 9 [.p 26 [.p 18 [.p 23 [.d [1,232,235],.d [3,16,193],.d [236,253,175],.d [24,232,240],.d [18,26,122]],.p 17 [.d [14,232,25],.d [16,124,25],.d [9,12,21],.d [12,19,232],.d [209,247,257],.d [9,14,235],.d [18,10,217]],.p 13 [.p 12 [.d [9,224],.d [20,17],.d [10,13],.d [7,14]],.d [14,20,111],.d [6,20,61],.d [12,5,193],.d [11,123,6],.d [122,8,20]],.p 23 [.d [20,93,209],.d [3,21,193],.d [20,26,239],.d [26,16,190]],.d [224,240,264,218],.d [11,89,264,167]],.p 6 [.d [1,13,19,217],.d [3,217,19,43],.d [9,8,19,25],.d [11,1,13,194]],.p 7 [.d [2,87,193,143],.d [2,19,217,104],.d [224,88,190,195],.d [12,14,50,190]],.p 18 [.p 16 [.d [14,25,120],.p 24 [.d [2,179],.d [5,15],.d [16,23],.d [180,239],.d [26,59]],.d [23,24,171],.d [8,19,25],.d [9,236,25],.d [11,18,89]],.p 23 [.d [1,179,17],.d [3,193,17],.d [232,255,142],.d [20,163,209]],.d [23,13,19,68],.d [23,224,217,264],.d [11,89,23,121]],.p 24 [.p 19 [.d [181,245,251],.d [12,194,16],.d [193,194,14],.d [11,89,18]],.p 59 [.d [3,224,179],.d [3,194,179],.d [7,9,56]],.p 5 [.d [59,224,25],.d [6,194,222],.d [6,3,194],.d [7,29,224],.d [96,194,13]],.d [23,0,242,249],.p 25 [.d [194,123,169],.d [23,3,17],.d [49,17,258],.d [3,6,17]]],.p 1 [.p 2 [.d [23,250,259],.d [3,194,10],.d [3,200,19],.d [7,9,23]],.d [2,19,222,104],.p 0 [.d [2,259,195],.d [193,2,19],.d [3,19,130],.d [2,43,19]],.d [6,9,19,53]]],.p 12 [.p 6 [.d [1,7,13,17],.d [5,26,14,20],.d [3,217,13,19],.d [9,1,90,19],.d [11,7,122,20]],.p 6 [.d [1,97,237,245],.d [5,26,14,20],.d [3,217,237,268],.d [9,1,63,263],.d [11,13,7,124]],.p 97 [.d [2,217,19,104],.d [10,6,236,259],.d [8,26,246,254],.d [9,10,13,26]],.p 10 [.d [3,116,26,139],.d [7,6,246,251],.d [7,9,116,19],.p 6 [.d [1,194,260],.d [5,13,26],.d [5,3,26],.d [9,8,110],.d [11,13,26]]]],.p 1 [.p 7 [.d [2,8,23,14],.d [10,26,14,20],.d [5,26,14,20],.d [9,8,10,23],.d [8,12,23,178]],.p 6 [.d [7,13,19,25],.d [3,7,237,258],.d [11,8,217,268]],.p 3 [.d [23,94,126,197],.d [10,49,236,259],.p 2 [.d [53,59,237],.d [189,240,261],.d [1,53,200],.d [9,10,26]],.d [6,80,26,121]],.p 8 [.d [6,49,61,20],.d [10,49,14,20],.d [5,49,14,20],.d [7,13,25,19]],.p 8 [.d [6,94,61,21],.p 10 [.d [3,78,21],.d [9,7,232],.d [2,5,12],.d [2,110,192]],.p 5 [.d [53,25,237],.d [3,10,14],.d [6,89,3],.d [10,12,0]],.d [224,21,31,239]]],.p 6 [.p 1 [.d [10,110,198,45],.d [3,8,259,255],.d [10,198,110,20],.d [10,26,110,184]],.p 8 [.d [1,3,110,235],.d [94,230,192,253],.d [7,81,104,232],.d [10,26,111,237]],.p 3 [.d [5,50,23,91],.d [1,8,91,263],.p 25 [.d [26,91,20],.d [5,218,24],.d [24,91,197],.d [203,238,248],.d [1,29,209]],.d [5,59,114,57]],.d [11,10,50,125,190]],.p 6 [.p 1 [.p 7 [.d [2,23,17],.d [10,8,23],.d [8,78,23],.d [12,14,23]],.d [3,7,154,242],.p 7 [.d [39,49,16],.d [8,10,31],.d [8,78,17],.d [12,0,14]],.d [7,16,68,191]],.p 7 [.d [94,2,81,19],.d [10,26,237,106],.p 26 [.d [190,237,106],.d [190,18,195],.d [237,253,192],.d [1,2,19]],.d [8,12,81,14]],.p 3 [.d [5,94,23,17],.d [1,8,17,59],.d [10,50,25,232],.d [5,94,243,264]],.d [11,7,13,17,59]]]
private noncomputable def cert0part31 : Tree := .p 12 [.p 124 [.p 122 [.d [13,14,1,24],.p 123 [.p 1 [.d [20,24],.d [3,8],.d [4,9],.d [20,25],.d [21,153],.d [3,4],.d [6,104]],.d [124,25,141],.d [13,21,17],.d [17,258,190],.d [10,20,26]],.p 15 [.d [14,1,169],.d [8,10,21],.d [17,1,181],.d [14,12,23],.d [122,236,13],.d [10,123,1]],.d [13,24,87,162],.d [14,24,88,20]],.p 123 [.p 122 [.d [13,14,1],.p 24 [.d [21,25],.d [4,258],.d [258,263],.d [263,238],.d [124,26],.d [4,25]],.d [13,15,1],.d [14,23,88]],.p 15 [.d [14,1,169],.d [8,10,21],.d [17,1,181],.d [12,14,1],.d [122,87,32],.d [123,10,1]],.d [13,243,194,41],.p 20 [.d [124,15,1],.d [15,171,207],.d [124,12,23],.p 21 [.d [13,14],.d [26,46],.d [124,14],.d [122,23],.d [22,189]],.d [23,15,0]],.d [255,224,264,218]],.p 26 [.p 4 [.d [9,24,15],.d [12,1,24],.d [3,24,15],.d [1,5,15],.d [6,26,256]],.p 219 [.d [8,2,25],.d [4,12,22],.d [3,6,15],.d [9,114,25],.d [12,205,14],.d [7,13,218]],.p 123 [.d [122,0,57],.d [23,0,17],.d [13,20,194],.d [10,23,0]],.d [124,24,1,15],.p 0 [.d [24,15,213],.d [1,219,22],.d [1,205,15],.d [3,21,15],.d [8,25,2]],.d [4,6,0,15]],.p 12 [.d [17,26,5,46],.p 9 [.d [4,10,25],.d [6,10,14],.d [6,10,77],.d [1,7,232],.d [10,14,1]],.d [10,13,171,268],.d [7,1,249,158]],.p 14 [.d [122,22,26,104],.p 17 [.d [123,261,189],.d [12,20,9],.d [20,26,147],.d [14,122,20],.d [123,10,1]],.d [6,21,15,194],.d [12,20,26,147],.d [122,9,20,26]],.p 20 [.p 123 [.d [122,0,112],.d [20,13,17],.d [26,252,207],.d [10,24,45]],.p 21 [.d [13,14,0],.d [25,243,2],.d [20,13,123],.d [122,262,193],.d [24,1,243]],.d [123,13,0,141],.p 22 [.d [14,34,232],.d [21,262,193],.d [24,212,191],.d [17,23,34],.d [175,164,2]],.p 243 [.d [6,14,24],.d [8,10,268],.d [21,235,145],.d [123,10,164],.p 11 []]]],.p 4 [.p 13 [.d [122,25,110,224],.d [8,88,124,23],.d [123,219,24,199],.d [12,1,24,98],.d [8,122,193,262]],.p 9 [.d [6,243,68,251],.d [10,124,25,222],.d [6,1,124,216],.d [10,26,125,184],.d [7,13,124,25]],.p 3 [.d [26,213,22,125],.d [1,13,124,7],.d [10,23,124,83],.d [2,13,23,124],.d [6,23,83,124]],.p 1 [.d [13,23,2,124],.d [3,13,24,71],.d [13,24,71,162],.d [13,25,71,124],.d [70,77,110,211]],.p 6 [.p 1 [.d [8,23,124],.d [3,255,259],.d [8,193,262],.d [43,26,184],.d [6,222,68]],.d [9,13,42,224],.d [3,43,235,245],.d [9,8,25,124]]],.p 9 [.p 4 [.d [13,124,2,23],.d [3,13,26,17],.d [10,77,125,184],.d [10,124,222,25]],.p 6 [.d [8,14,199,263],.d [13,3,7,124],.d [4,13,224,25],.d [9,8,25,124]],.p 6 [.d [5,26,246,254],.d [13,3,93,17],.d [4,8,25,124]],.p 1 [.d [7,13,112,23],.d [8,3,112,202],.p 219 [.p 13 [.d [110,20],.d [6,8],.d [21,112],.d [12,10],.d [8,94]],.d [6,3,202],.d [12,110,198],.d [7,198,20]],.d [219,104,124,200],.d [4,3,13,112]],.p 10 [.d [14,1,78,253],.d [7,1,13,124],.d [12,78,1,122],.d [13,1,17,59]]],.p 13 [.p 14 [.p 122 [.d [123,1,22],.d [17,124,232],.d [232,24,1],.d [13,219,22],.d [14,17,232]],.d [6,17,21,71],.p 124 [.p 20 [.d [17,1],.d [124,25],.d [21,25],.d [13,21],.d [232,243],.d [22,171]],.d [17,236,1],.d [17,236,26],.d [17,236,0]],.d [12,125,114,1],.d [21,72,25,225]],.p 6 [.d [9,224,20,236],.p 3 [.d [8,17,23],.d [193,246,262],.d [5,114,1],.d [8,199,17],.d [4,8,17]],.d [4,224,135,155],.d [9,5,20,26]],.p 123 [.d [122,132,41,207],.p 20 [.d [124,1,142],.p 23 [.d [3,26],.d [4,84],.d [20,175],.d [122,21],.d [123,175],.d [4,3]],.d [232,23,240],.d [21,32,85]],.p 124 [.d [122,25,45],.d [139,1,260],.d [14,21,25],.d [17,26,46]],.p 249 [.d [14,232,174],.d [122,1,245],.d [21,25,194],.d [13,125,122]],.d [10,21,25,105]],.d [12,10,126,20,26],.p 8 [.d [122,3,20,26],.d [10,122,20,26],.d [5,97,122,20],.d [6,122,230,20]]],.p 10 [.p 3 [.p 124 [.d [17,2,23],.d [123,1,22],.p 20 [.d [17,26],.d [21,193],.d [13,123],.d [232,45],.d [25,164]],.d [126,171,268],.d [158,202,263]],.d [8,124,25,2],.p 124 [.d [17,0,111],.d [123,0,136],.p 20 [.d [17,207],.d [25,21],.d [13,123],.d [22,45],.d [30,192]],.d [126,0,136],.d [158,202,263]],.p 4 [.d [51,68,124],.d [1,88,124],.d [61,23,124],.d [62,2,23]],.d [5,219,1,124]],.p 5 [.d [80,97,124,246],.d [13,6,124,68],.d [4,8,124,25],.d [6,3,124,127],.p 25 [.d [17,20,26],.d [3,124,127],.d [17,29,200],.d [123,194,200],.d [127,207,259]]],.p 9 [.d [4,124,219,200],.d [6,44,238,260],.d [6,104,216,124],.d [97,126,1,235]],.p 127 [.d [126,5,123,1],.d [17,216,23,191],.d [17,5,1,244],.d [13,17,219,78]]],.p 13 [.p 122 [.d [124,219,23,53],.d [116,139,95,168],.d [124,116,1,217],.d [13,124,7,1],.d [9,15,124,25]],.p 6 [.d [9,5,124,15],.d [14,3,7,168],.d [14,4,87,25],.d [9,5,124,15]],.p 14 [.d [123,7,1,22],.d [6,132,124,85],.d [233,249,217,1],.d [9,235,20,96]],.p 8 [.d [219,14,61,246],.d [10,14,1,37],.d [5,14,43,246],.d [6,122,207,259]]]]
private noncomputable def cert0part32 : Tree := .p 8 [.p 3 [.p 1 [.p 12 [.d [13,25,124],.d [4,219,20],.d [9,5,20],.d [5,17,21],.d [13,10,124],.d [219,14,20]],.d [4,9,25,124],.p 12 [.d [13,23,124],.d [4,20,219],.d [9,20,5],.d [5,17,23],.d [13,10,124],.d [20,219,14]],.d [50,210,125,255],.d [4,25,254,244],.d [6,8,23,12]],.p 10 [.d [8,114,199,252],.d [88,206,202,149],.d [9,125,197,255],.d [13,5,1,124],.d [12,1,240,37]],.p 1 [.p 2 [.d [5,23,124],.d [0,219,21],.d [1,22,60],.d [1,22,26],.d [4,21,82],.d [9,219,21]],.p 4 [.d [210,9,23],.d [9,255,259],.d [3,1,23],.d [2,107,124],.d [62,61,26]],.d [114,213,252,269],.d [114,213,269,252],.d [3,199,2,68],.d [62,8,2,12]],.p 4 [.p 61 [.d [68,12,185],.d [4,219,124],.d [4,214,0],.d [8,12,24],.d [0,10,13]],.d [1,210,124,214],.p 23 [.d [122,123,0],.d [1,219,124],.d [232,0,240],.d [122,193,206],.d [68,207,222]],.p 2 [.d [12,23,0],.d [77,219,36],.d [1,77,12],.d [214,71,193]],.d [62,61,88,23]],.p 6 [.d [1,219,253,263],.d [42,219,253,263],.d [8,9,25,124]]],.p 10 [.p 3 [.d [25,124,2,15],.p 0 [.d [219,240,261],.d [5,68,124],.d [2,124,15],.d [22,26,216],.d [25,124,1],.d [8,5,124]],.d [1,124,15,214],.d [6,5,124,15]],.p 9 [.d [1,5,124,15],.d [6,124,15,61],.d [6,8,1,124],.d [2,115,213,124],.p 14 [.d [13,7,124],.d [122,7,22],.d [98,122,22],.d [12,122,217]]],.p 9 [.d [1,5,124,233],.d [6,2,12,252],.d [6,8,1,12],.d [2,114,122,213]],.p 13 [.p 12 [.d [5,124,51],.d [97,246,160],.d [14,34,256]],.p 14 [.d [97,122,22],.d [6,101,233],.d [97,116,242],.d [12,236,245],.d [9,116,7]],.p 233 [.d [14,45,165],.d [235,97,130],.d [118,97,22],.d [12,14,118]],.d [122,80,43,245]],.p 12 [.d [13,17,213,30],.p 4 [.d [26,246,254],.d [9,2,123],.d [3,1,123],.d [5,2,123],.d [88,7,59]],.d [97,80,241,254],.d [5,15,245,254]]],.p 0 [.p 7 [.d [0,224,50,239],.p 4 [.d [5,26,20],.d [1,5,101],.d [1,5,22],.d [2,256,266],.d [6,26,61]],.d [6,101,243,264],.d [6,4,224,22],.d [9,205,238,248],.p 14 [.d [13,106,22],.p 17 [.d [122,124],.d [194,269],.d [9,10],.d [12,125],.d [194,20],.d [14,9],.d [10,81]],.d [124,233,148],.d [9,122,22]]],.p 5 [.d [3,10,244,266],.p 4 [.p 124 [.d [24,38],.d [123,136],.d [12,26],.d [14,26],.d [0,24]],.d [1,88,124],.d [3,1,124],.d [5,2,124],.d [6,24,38]],.d [4,82,202,239],.d [3,6,82,24],.d [10,13,25,124]],.p 124 [.d [122,12,26,198],.p 123 [.d [122,12,2],.d [25,12,2],.d [104,2,146],.d [25,26,12],.d [10,15,21]],.p 26 [.d [4,17,67],.d [123,2,153],.d [124,0,24],.d [202,17,177],.d [6,4,17]],.d [26,82,46,239],.d [0,12,196,178]],.p 7 [.p 5 [.d [3,10,26],.d [202,58,265],.d [3,6,219],.d [10,4,13]],.d [6,12,207,195],.d [6,4,224,130],.d [26,81,117,265],.d [14,76,202,166]],.p 124 [.d [1,7,25,122],.d [1,123,82,98],.d [1,219,224,155],.d [1,25,125,243]],.p 3 [.d [25,124,7,55],.d [5,124,206,115],.d [1,7,22,256],.d [5,6,25,124]]],.p 6 [.p 1 [.p 7 [.d [0,14,224],.d [4,14,20],.d [6,4,224],.d [9,78,205],.d [78,105,124]],.d [9,124,206,75],.d [7,213,243,251],.d [7,213,250,176],.d [3,4,110,251]],.p 3 [.d [9,201,224,22],.d [5,9,124,206],.d [9,0,206,238],.d [9,206,25,224]],.p 7 [.d [9,224,61,196],.p 9 [.d [4,52,124],.d [1,10,125],.d [7,10,1],.d [98,1,235]],.d [5,125,197,255],.d [9,5,205,105]]],.p 13 [.p 122 [.d [13,14,81,258],.p 15 [.d [14,123,5],.d [123,5,22],.d [14,12,123],.d [10,23,124]],.p 5 [.d [239,33,189],.d [3,10,24],.d [12,4,255],.d [4,239,202],.d [6,3,86],.d [13,10,24]],.p 124 [.d [123,61,192],.d [21,5,204],.d [12,21,224],.d [236,20,5],.d [0,45,84]],.d [9,91,239,251]],.p 12 [.d [86,4,21,127],.d [9,5,15,124],.p 5 [.d [0,14,48],.d [10,3,14],.d [4,232,54],.d [6,3,86],.d [12,13,10]],.d [13,10,126,135],.d [86,61,244,250]],.p 122 [.d [83,223,23,245],.d [15,83,21,223],.d [123,125,192,265],.d [9,15,21,83]],.p 10 [.d [3,122,78,145],.p 12 [.d [5,9,15],.d [9,20,249],.d [86,14,168]],.d [9,86,249,189],.p 122 [.d [15,238,251],.p 123 [.d [17,130],.d [124,141],.d [25,26]],.d [123,254,263],.d [9,123,91]]]]]
private noncomputable def cert0part33 : Tree := .p 9 [.p 4 [.p 13 [.d [14,1,224,24],.d [122,42,230,245],.d [14,123,1,24],.d [14,10,1,24],.d [8,12,122,26]],.p 13 [.d [14,213,20,205],.d [122,1,5,245],.d [14,123,1,5],.d [12,107,52,167],.d [8,14,193,209]],.d [13,62,71,124,184],.p 1 [.d [5,23,124,94],.d [3,8,12,24],.d [13,71,25,124],.d [5,94,243,264],.d [70,8,9,62]],.d [88,13,124,53,92]],.p 10 [.p 3 [.d [13,2,25,124],.d [8,14,201,209],.p 13 [.d [12,37,254],.d [122,210,22],.d [14,123,210],.d [10,12,0],.d [8,14,168]],.d [1,4,13,124],.d [6,2,13,25]],.p 8 [.d [3,13,124,41],.d [5,14,224,192],.d [6,9,1,104],.p 14 [.d [13,244,250],.d [122,196,259],.d [122,196,259],.d [125,236,71],.d [9,107,95]]],.p 9 [.d [6,8,110,2],.p 2 [.p 13 [.d [12,122],.d [14,24],.d [122,20],.d [10,12],.d [8,116]],.d [7,13,93],.d [1,13,26],.d [3,13,200],.d [216,4,115]]],.p 12 [.d [13,97,242,191],.d [110,207,201,239],.d [97,126,20,80],.d [116,216,139,191]],.p 13 [.p 12 [.d [4,14,123],.d [97,126,123],.d [15,242,259]],.p 97 [.d [2,15,124],.d [12,17,21],.d [6,4,15],.d [8,5,123]],.p 14 [.d [97,238,141],.d [132,98,256],.d [12,21,252],.d [9,88,132]],.d [8,14,123,168]]],.p 6 [.p 8 [.d [13,25,86,124],.d [1,10,14,37],.d [1,104,124,60],.d [1,5,14,37]],.d [4,8,110,40,235]],.p 10 [.d [110,199,218,235,194],.p 8 [.d [1,110,60,235],.d [104,81,124,206],.d [71,137,191,209]],.p 110 [.d [13,213,2,124],.d [213,233,2,112],.p 213 [.d [4,22,93],.p 2 [.d [25,189],.d [216,97],.d [1,26],.d [3,21],.d [216,4]],.d [4,1,63],.d [8,71,21]],.d [12,233,213,2]],.p 12 [.d [110,20,50,209],.d [13,4,86,112],.d [13,105,198,209],.d [7,13,112,207]]],.p 12 [.p 122 [.d [13,14,224,258],.p 123 [.d [7,25,124],.d [17,7,21],.d [13,226,21],.d [17,26,130],.d [10,20,94]],.p 137 [.d [8,10,20],.d [14,124,238],.d [7,158,178],.d [122,8,13],.d [10,17,7]],.p 17 [.d [14,23,97],.d [123,116,24],.d [12,137,24],.d [124,144,25],.d [10,123,24]],.d [13,8,124,217]],.p 4 [.d [13,26,82,243],.d [1,13,81,124],.p 13 [.d [14,2,239],.d [122,2,20],.d [12,10,235],.d [8,2,238]],.d [6,7,13,62]],.p 13 [.p 14 [.d [17,232,7],.d [252,208,195],.d [12,125,114]],.p 122 [.d [232,7,21],.d [17,124,7],.d [123,7,24],.d [13,125,237]],.d [12,126,10,235],.p 8 [.d [94,1,232],.d [10,45,262],.d [5,137,261]]],.p 10 [.d [97,3,242,154],.d [8,117,216,240],.d [97,235,80,156]],.p 13 [.p 17 [.p 14 [.z],.d [233,24,248],.d [116,124,25],.d [116,124,25],.d [10,242,217]],.p 14 [.d [45,165,179],.d [233,17,248]],.d [14,94,43,142]]]]
private noncomputable def cert0part34 : Tree := .p 3 [.p 13 [.p 5 [.p 25 [.d [123,0,117],.d [17,0,23],.d [123,24,135],.d [1,24,15]],.d [3,10,124,75],.d [12,201,207,243],.d [4,124,198,15],.d [8,224,23,129],.d [12,13,107,22]],.p 14 [.p 12 [.d [4,122,86],.d [9,5,15],.d [5,122,20],.d [13,10,124],.d [14,5,219]],.p 12 [.d [4,122,86],.d [9,5,236],.d [124,5,23],.d [13,10,23],.d [14,110,5]],.d [236,7,262,245],.d [9,22,5,148]],.p 12 [.d [4,123,219,22],.d [9,5,123,22],.d [82,17,23,191],.d [13,10,235,20],.d [14,5,219,20]],.p 10 [.p 3 [.d [104,219,42],.d [5,67,124],.d [5,1,22]],.d [104,240,79,168],.p 12 [.d [5,9,238],.d [9,265,248],.d [14,7,23]],.d [9,97,23,129],.p 123 [.d [235,259,196],.d [132,25,124],.d [132,238,26],.d [25,132,26]]],.p 8 [.d [3,122,201,97],.d [10,122,210,193],.d [12,122,0,257],.d [6,5,9,15]]],.p 8 [.p 10 [.d [3,13,25,7],.d [9,5,124,15],.d [9,5,115,124],.d [7,25,243,251],.d [5,13,44,124]],.p 7 [.d [0,224,50,239],.d [5,205,37,125],.d [6,87,4,224],.d [88,205,13,25],.d [42,104,37,232]],.d [6,9,104,25,124],.p 1 [.p 5 [.d [23,223,245],.d [3,10,25],.d [86,25,70],.d [70,25,82],.d [10,13,25]],.d [9,70,25,15],.p 5 [.d [25,0,122],.d [3,107,82],.d [70,86,122],.d [70,198,82],.d [107,13,124]],.d [25,198,122,12],.d [3,70,25,122]]],.p 10 [.p 8 [.d [5,224,206,252],.d [6,9,104,25],.d [25,122,12,2]],.d [9,13,25,124,206],.d [9,7,13,25,124],.p 5 [.p 0 [.p 2 [.d [263,250],.d [79,0],.d [9,69],.d [1,22],.d [3,0],.d [5,79]],.d [79,207,192],.d [58,202,265],.d [25,44,124],.d [3,40,124],.d [5,8,97]],.d [12,25,214,52],.p 214 [.p 25 [.d [117,118],.d [24,197],.d [118,250],.d [201,30]],.d [3,201,24],.d [4,44,14]],.d [8,7,25,124]],.p 12 [.p 25 [.p 2 [.d [22,186],.d [97,219],.d [9,205],.d [1,26],.d [3,40],.d [5,74]],.d [5,123,17],.d [123,2,135],.d [17,2,23],.d [123,17,0]],.d [5,13,128,256],.d [13,25,205,243],.d [219,14,123,31]]],.p 5 [.p 13 [.p 2 [.d [116,256,266],.d [0,219,243],.d [9,60,22],.d [40,22,26],.d [5,217,22],.d [9,219,22]],.p 14 [.d [12,122,2],.d [12,122,2],.d [22,219,235],.d [9,22,224]],.p 12 [.d [5,219,123],.d [9,123,22],.d [262,256,144],.d [13,5,10],.d [14,219,20]],.d [5,107,124,233],.d [8,12,122,2]],.d [25,60,219,124,104],.p 60 [.d [0,12,209,257],.d [201,9,13,24],.d [6,87,88,199]],.d [8,25,82,2,181],.p 0 [.p 10 [.d [8,7,25],.d [12,9,25],.d [7,9,25],.d [2,25,127]],.d [219,25,107,124],.d [37,224,54,56],.d [201,10,124,142]]],.p 1 [.p 4 [.d [23,5,124,115],.d [1,69,214,124],.d [219,25,124,104],.d [2,13,25,124],.d [6,42,5,88]],.d [9,13,23,124,53],.p 4 [.d [69,93,232,254],.d [23,219,124,104],.d [2,23,13,124],.d [6,42,5,88]],.p 201 [.d [2,25,13,124],.d [2,23,13,124],.p 23 [.d [25,12,122],.d [25,12,185],.d [184,77,122],.d [123,232,24]]],.d [6,8,9,25,30]]]
private noncomputable def cert0part35 : Tree := .p 4 [.p 13 [.p 224 [.p 26 [.d [123,205,32],.d [123,124,205],.d [205,246,267],.d [124,42,15]],.d [3,5,124,15],.p 12 [.d [4,205,15],.d [88,15,24],.d [5,10,13],.d [110,263,253]],.d [87,5,124,23],.d [7,123,225,24]],.p 14 [.p 12 [.d [4,122,205],.d [88,15,124],.d [224,122,20],.d [13,5,17],.d [14,244,112]],.d [122,22,217,230],.p 236 [.d [134,265,192],.d [105,21,117],.d [15,252,33],.d [13,87,124]],.d [124,219,107,23]],.p 12 [.p 4 [.d [88,5,42],.d [3,123,43],.d [2,23,124]],.d [124,226,23,208],.d [7,238,251,260],.d [13,5,235,20],.p 14 [.d [166,175,46],.d [233,24,248],.d [88,235,20]]],.p 5 [.d [25,107,124,219],.d [79,210,124,184],.d [4,12,238,205],.d [4,10,201,124],.d [87,224,24,233]],.p 87 [.d [3,12,122,196],.p 10 [.d [3,5,122],.d [88,67,124],.d [88,12,67],.d [12,123,24]],.d [5,97,122,145]]],.p 88 [.p 10 [.d [3,5,26,17],.p 87 [.d [3,13,26],.d [69,7,199],.d [42,238,260]],.d [88,13,42,59],.d [69,2,125,255],.d [7,13,42,124]],.p 10 [.d [3,5,26,115],.d [87,12,199,252],.p 69 [.d [201,263,253],.d [4,3,26],.d [87,7,199]],.d [13,42,17,59]],.p 14 [.p 7 [.d [12,198,194],.d [4,26,17],.d [10,87,26],.d [87,81,97],.d [14,26,142]],.d [13,7,42,124],.d [13,98,17,42],.p 13 [.d [12,122,26],.d [233,17,21],.d [12,10,235],.d [87,17,26]]]],.p 5 [.p 13 [.d [12,25,243,27],.p 14 [.d [25,122,27],.d [25,122,27],.d [12,7,236],.d [88,25,107]],.p 25 [.d [238,0,141],.d [3,123,20],.d [123,0,246],.d [175,209,154],.d [123,42,24]],.d [5,12,26,238],.d [87,122,193,262]],.p 3 [.d [25,10,83,124],.d [87,42,217,124],.d [0,107,125,209],.d [4,69,42,76]],.d [4,2,13,75,124],.p 87 [.d [60,201,7,83],.d [81,83,194,260],.d [53,232,29,150]],.p 10 [.d [87,7,240,190],.p 88 [.d [10,7,232],.d [14,26,235]],.d [88,7,232,28],.p 12 [.d [13,26,17],.d [127,26,254],.d [7,53,14]]]],.p 3 [.p 42 [.d [23,7,13,124],.d [3,87,205,12],.p 219 [.d [205,12,195],.d [88,205,49],.d [14,26,20],.d [7,12,26]],.d [205,25,13,124]],.p 87 [.d [13,23,81,124],.d [210,23,124,115],.d [222,23,238,28]],.p 42 [.d [219,190,235,257],.d [69,23,205,124],.d [69,23,219,124]],.p 42 [.p 51 [.d [206,207,13],.d [224,21,239],.d [42,206,13],.d [88,26,13]],.d [23,51,13,124],.d [23,206,13,124]]],.p 5 [.p 217 [.p 12 [.d [25,124,15],.d [88,217,13],.d [13,256,200],.d [5,193,55],.d [217,7,13]],.d [88,26,13,184],.d [14,26,198,263],.d [7,12,222,26]],.p 3 [.d [25,7,13,124],.d [42,87,12,24],.d [2,83,107,124]],.p 87 [.d [3,42,82,24],.d [7,83,107,24],.d [82,29,209,240]],.p 7 [.d [96,29,232,187],.d [87,2,124,132],.d [88,26,230,36],.d [10,2,14,49]]]]
private noncomputable def cert0part36 : Tree := .p 13 [.p 18 [.p 16 [.p 19 [.p 18 [.d [256,200],.d [13,21],.d [20,238],.d [10,20]],.d [21,0,17],.d [12,21,224],.d [14,20,170],.d [21,0,17]],.p 24 [.d [168,195,209],.d [4,258,262],.p 258 [.d [18,246],.d [23,243],.d [24,19],.d [203,193],.d [20,257]],.d [258,155,147],.d [168,35,207],.d [4,258,82]],.d [13,232,87,163],.d [14,239,88,168]],.p 15 [.p 14 [.d [6,21,71],.p 19 [.d [16,238],.d [18,258],.d [20,147],.d [12,20],.d [267,166]],.d [12,15,21],.d [16,9,22]],.d [8,10,21,25],.p 20 [.d [246,0,153],.d [239,1,260],.d [12,19,23],.d [13,18,246],.d [246,251,33]],.d [14,125,258,216],.d [13,16,87,257],.d [18,114,258,217]],.p 19 [.d [16,20,238,26],.p 15 [.d [14,149,0],.d [8,10,22],.d [20,257,209],.d [14,12,0],.d [16,13,22],.d [18,10,22]],.p 12 [.d [4,17,219],.d [9,246,26],.d [13,10,26],.d [14,246,219]],.d [20,139,171,230],.p 20 [.d [21,0,15],.d [18,13,21],.d [164,266,191],.d [243,178,232]]],.p 13 [.p 6 [.d [8,25,166],.d [14,8,193],.d [8,25,233],.d [87,4,233],.d [9,5,15]],.p 12 [.d [4,118,105],.d [5,9,132],.d [10,19,249],.d [10,14,61]],.p 16 [.d [8,19,128],.d [8,21,174],.d [8,14,88]]],.p 20 [.p 19 [.d [16,25,241],.d [20,12,26],.d [14,171,183],.d [21,145,25]],.p 145 [.d [14,249,26],.d [104,25,114],.d [20,23,266],.d [14,12,25],.d [13,16,25]],.d [19,12,23,224],.p 21 [.d [175,202,206],.d [19,14,170],.d [16,23,246],.d [175,202,206]],.d [21,241,0,153]],.p 10 [.d [3,21,17,78],.d [15,104,174,266],.d [12,9,167,264],.d [9,149,167,51],.d [13,12,104,21]]],.p 6 [.d [16,5,20,26,110],.p 8 [.d [3,9,20,138],.d [9,5,20,138],.p 9 [.d [1,16,210],.d [10,16,0],.d [8,6,104],.d [10,7,106],.d [14,0,18]],.d [6,106,1,216],.d [13,9,224,258]],.p 14 [.d [8,133,199,245],.d [8,19,25,233],.d [12,138,25,71],.d [9,3,128,248]],.d [14,5,26,20,111],.p 9 [.d [4,14,111,20],.d [12,1,111,156],.d [110,10,111,1],.p 1 [.d [217,21,153],.d [8,3,217],.d [0,233,238],.d [198,20,69],.d [3,4,20]]]],.p 14 [.p 16 [.p 18 [.d [15,21,25],.d [15,26,173],.d [145,21,155],.d [10,264,75]],.p 19 [.d [18,259,265],.d [152,193,209],.d [12,20,224],.d [14,230,170],.d [21,194,31]],.p 17 [.d [18,20,24],.d [12,9,23],.d [12,19,23],.p 23 [.d [20,21],.d [173,194],.d [24,171],.d [20,246],.d [18,252],.d [3,4]],.d [16,133,14],.d [18,143,24]],.d [13,8,125,21],.d [14,258,214,223]],.p 6 [.d [9,15,21,25],.d [3,9,15,21],.p 88 [.d [16,42,241],.d [4,10,16],.d [4,10,16],.d [14,4,17]],.d [8,133,217,40]],.p 16 [.p 18 [.d [238,262,204],.p 21 [.d [20,26],.d [23,2],.d [16,22],.d [22,1]],.p 19 [.d [16,238],.d [20,26],.d [20,155],.d [264,196]],.d [15,19,226]],.p 243 [.d [8,10,22],.d [238,265,67],.d [16,132,21],.d [18,10,22]],.p 243 [.d [8,19,10],.d [19,163,195],.d [18,10,22]],.d [13,8,19,233],.d [14,237,22,107]],.p 12 [.p 138 [.d [15,4,21],.d [19,238,4],.d [5,180,204],.d [13,125,15]],.d [110,138,245,206],.d [138,20,217,206],.d [13,10,21,61]],.p 9 [.d [4,21,105,117],.p 12 [.d [4,10,21],.d [17,151,262],.d [13,133,104]],.d [6,8,233,17],.d [10,21,94,252]]],.p 12 [.p 133 [.d [4,10,14,20],.d [18,4,14,168],.d [18,4,14,168],.d [4,240,219,261]],.p 133 [.d [5,9,130,249],.d [18,5,9,168],.d [18,5,9,168],.d [18,232,193,208]],.p 10 [.d [126,3,18,168],.d [104,126,18,168],.d [5,9,118,51],.d [126,246,211,191]],.p 10 [.d [133,3,20,96],.d [104,132,193,208],.d [5,9,118,51],.d [132,5,139,222]]],.p 8 [.p 3 [.p 14 [.d [105,193,117],.d [6,18,22],.d [145,199,263],.d [12,15,0],.d [16,9,22]],.d [10,5,14,20],.p 14 [.d [15,199,207],.d [6,225,22],.d [199,145,263],.d [12,15,199],.d [16,225,22]],.d [4,14,18,0],.d [5,6,145,254]],.p 10 [.d [3,14,18,28],.p 12 [.d [5,9,15],.d [126,18,219],.d [222,246,262]],.p 9 [.d [110,118,4],.d [6,116,2],.d [8,6,110],.d [16,2,20]],.p 14 [.d [15,98,256],.d [9,87,149],.d [97,238,21],.d [12,15,245],.d [9,16,7]]],.p 5 [.p 14 [.d [15,97,24],.d [87,101,18],.d [7,18,22],.d [12,15,24],.d [16,101,145]],.d [10,3,14,20],.d [12,0,4,18],.d [4,0,14,18],.d [3,87,18,230]],.p 6 [.p 9 [.d [1,14,18],.d [6,213,18],.d [10,12,25],.d [10,97,110],.d [16,20,26]],.p 1 [.d [7,18,168],.d [9,213,18],.d [223,18,191],.d [20,21,7],.d [213,20,7]],.d [3,9,18,201],.d [7,107,167,263]]]]
private noncomputable def cert0part37 : Tree := .p 4 [.p 14 [.p 13 [.d [8,18,24,88],.p 5 [.d [20,217,207],.d [3,10,20],.d [4,20,216],.d [3,6,24],.d [8,24,20],.d [13,12,104]],.d [12,18,24,98],.d [8,21,232,193]],.p 16 [.p 5 [.d [7,149,267],.d [232,3,24],.d [13,6,24],.d [4,201,260],.d [3,6,24],.d [8,29,17],.d [13,12,24]],.d [15,5,26,173],.d [15,5,26,173],.d [13,23,24,7],.d [14,232,18,24]],.p 6 [.d [9,138,201,194],.d [13,9,26,243],.d [3,9,18,24],.d [4,16,224,241],.d [8,18,24,40]],.p 16 [.d [15,5,26,173],.d [238,7,152,181],.p 19 [.d [21,7,260],.d [18,5,185],.d [12,18,232],.d [18,24,7]],.d [13,19,23,7],.d [14,126,137,21]],.p 12 [.d [110,138,96,259],.d [19,15,82,173],.d [13,10,171,260]],.p 9 [.d [4,219,241,254],.d [12,7,18,24],.d [6,17,104,23],.d [17,233,26,211]]],.p 9 [.p 6 [.p 16 [.d [13,14,26],.d [15,26,213],.d [18,213,205],.d [18,76,195],.d [13,243,219],.d [9,14,18]],.d [13,1,243,59],.p 3 [.d [201,16,22],.d [8,25,205],.d [5,1,114],.d [40,16,22],.d [4,213,23]],.d [4,7,16,199],.d [9,8,18,193]],.p 12 [.d [10,14,202,263],.d [13,97,17,1],.d [5,138,1,245]],.p 6 [.d [1,14,18,78],.p 13 [.d [7,134,259],.d [14,111,20],.d [12,10,133],.d [8,14,18]],.d [8,14,18,40],.d [4,8,14,26]],.p 10 [.d [110,18,60,43],.d [7,230,1,18],.d [12,13,200,204],.d [110,213,133,202]],.p 7 [.d [26,5,246,254],.d [219,243,193,200],.d [4,6,18,58],.d [8,55,246,29],.d [12,14,2,18]]],.p 3 [.p 1 [.d [18,22,213,222],.d [6,16,77,22],.d [3,8,14,18],.d [219,18,213,22],.d [25,256,2,14],.d [6,104,256,68]],.p 8 [.d [13,6,23,0],.d [10,23,14,0],.p 23 [.p 15 [.d [22,160],.d [23,14],.d [12,7],.d [8,13],.d [114,14]],.d [1,16,18],.d [15,20,106],.d [164,14,24],.d [16,48,207]],.d [1,9,61,18],.d [13,23,71,197]],.p 1 [.p 10 [.d [8,2,14],.d [12,9,18],.d [9,20,136],.d [12,13,2],.d [2,15,256]],.d [23,222,189,238],.d [23,10,0,14],.d [23,10,14,188],.d [6,23,2,104]],.p 1 [.d [2,210,14,18],.d [23,2,210,14],.d [23,2,210,14],.d [23,61,219,173],.d [62,2,23,104]],.p 1 [.d [25,224,110,133],.d [23,219,197,126],.d [6,23,0,173],.d [42,2,25,16],.d [8,9,23,188]]],.p 2 [.p 14 [.d [13,71,163,169],.p 16 [.d [23,71,17],.d [24,15,171],.d [24,23,71],.d [13,149,71],.d [14,232,18]],.d [9,18,22,201],.p 16 [.d [15,252,33],.d [24,18,71],.d [24,21,71],.d [13,243,19],.d [14,9,137]],.d [12,22,46,250],.d [9,21,22,224]],.p 24 [.p 19 [.d [21,193,17],.d [77,14,20],.d [12,77,20],.d [77,256,66],.d [24,14,18]],.d [5,154,171,164],.p 23 [.d [16,77,243],.d [1,18,138],.d [3,18,138],.d [164,138,193],.d [243,25,168]],.d [16,36,77,112],.p 16 [.d [13,171,253],.d [23,14,263],.d [13,19,258],.d [9,19,239]]],.p 3 [.d [5,114,16,22],.d [1,5,114,16],.d [2,61,22,16],.d [70,10,16,197]],.p 77 [.d [224,219,133,200],.d [70,166,170,153],.d [1,194,16,217],.d [1,18,19,71]],.d [3,206,24,18,230],.p 9 [.d [71,70,24,232],.d [12,24,18,98],.d [10,70,110,24],.p 10 [.d [71,211,243],.d [12,211,104],.d [15,259,269]]]],.p 6 [.p 1 [.p 23 [.d [5,14,20],.d [3,16,18],.d [15,5,265],.d [164,24,14],.d [16,26,20]],.d [3,8,14,18],.d [14,18,80,36],.d [26,14,192,211],.d [6,104,68,256]],.p 13 [.p 8 [.d [1,3,18],.d [7,21,127],.d [5,7,18],.d [6,1,95],.d [13,16,26]],.d [8,14,26,20],.d [12,5,133,26],.p 14 [.d [128,265,190],.d [6,7,18],.d [15,26,173],.d [12,7,238],.d [9,16,225]]],.p 9 [.d [12,26,243,83],.d [6,1,7,16],.d [10,111,50,190],.d [7,126,218,59]],.p 3 [.p 14 [.d [13,23,188],.d [26,232,238],.d [16,257,49],.d [12,7,138],.d [88,22,26]],.d [42,87,14,18],.d [5,50,14,18],.p 2 [.d [59,14,263],.d [219,224,22],.d [42,14,166],.d [88,219,26]]],.p 9 [.d [12,1,16,59],.d [1,5,110,18],.d [1,5,17,265]]]]
private noncomputable def cert0part38 : Tree := .p 9 [.p 4 [.p 10 [.d [3,14,18,24],.d [8,2,14,18],.d [9,18,219,24],.d [12,13,2,213],.d [2,15,238,256]],.p 3 [.d [110,25,133,224],.d [8,23,14,50],.p 23 [.d [232,5,254],.d [1,16,18],.d [232,18,5],.d [164,5,14],.d [16,5,26]],.d [10,23,0,14],.d [10,6,23,83]],.p 10 [.d [3,14,18,24],.d [5,1,14,18],.d [9,2,5,18],.d [12,13,1,24],.d [5,15,1,238]],.p 6 [.p 10 [.d [3,78,16],.d [2,8,14],.d [9,166,248],.d [12,2,5],.d [2,15,238]],.d [13,1,7,17],.d [9,42,224,138],.d [3,217,43,126],.d [9,8,171,164]]],.p 6 [.p 10 [.d [3,7,238,251],.d [8,26,246,254],.d [9,2,243,118],.d [12,13,78,243],.d [7,127,1,242]],.p 13 [.d [14,8,18,193],.d [8,133,20,217],.d [12,104,133,257],.d [18,222,211,84]],.p 3 [.d [5,219,18,22],.d [8,42,133,245],.p 219 [.d [25,243,251],.d [9,10,25],.d [12,2,14],.d [7,13,2]],.d [5,219,18,22],.d [4,1,10,16]],.p 4 [.p 10 [.d [3,5,16],.d [87,217,133],.d [88,7,243],.d [12,5,13],.d [15,242,259]],.d [3,26,16,81],.d [26,82,16,64]],.p 9 [.d [8,2,133,245],.d [7,1,126,18]]],.p 6 [.p 8 [.d [1,14,18,60],.d [6,13,114,77],.d [7,243,25,251],.d [7,107,249,268],.d [13,81,138,26]],.p 13 [.p 1 [.d [10,262,185],.d [8,3,18],.d [10,0,21],.d [107,198,38],.d [4,3,21]],.d [14,1,111,5],.d [12,133,202,257],.d [8,14,18,40]],.p 8 [.d [14,18,211,192],.d [1,86,80,243],.d [86,1,107,249],.d [13,1,15,60]],.d [4,8,14,18,40]],.p 110 [.p 13 [.d [6,8,2,18],.p 7 [.p 20 [.d [18,0],.d [19,142],.d [1,112],.d [12,19],.d [112,34],.d [1,112]],.d [8,10,20],.d [6,4,20],.d [8,81,20],.d [12,110,2]],.d [12,10,21,61],.d [8,111,2,245]],.p 111 [.p 7 [.p 0 [.d [19,23],.d [218,22],.d [8,1],.d [19,154],.d [1,204],.d [2,49],.d [7,226]],.d [10,8,246],.d [4,6,22],.d [8,2,23],.d [110,12,15]],.d [232,7,18,24],.d [232,7,18,24],.d [13,7,218,22]],.p 111 [.d [232,7,238,21],.p 7 [.p 18 [.d [112,21],.d [19,195],.d [13,167],.d [21,25],.d [112,10]],.d [10,8,21],.d [4,6,18],.d [8,2,18],.p 110 []],.d [19,238,7,23],.d [13,232,7,218]],.p 12 [.p 19 [.d [112,232,50],.d [111,2,20],.d [111,33,257],.d [111,20,2]],.d [13,246,2,160]]],.p 10 [.p 2 [.p 3 [.d [5,155,257],.d [8,1,18],.d [2,207,210],.d [4,1,22],.d [6,22,18]],.d [224,219,200,193],.p 1 [.d [3,18,78],.d [6,141,255],.d [219,226,26],.d [40,202,20],.d [4,21,191]],.p 52 [.p 200 [.d [17,130],.d [1,18],.d [17,118],.d [58,22]],.d [6,8,133],.d [6,3,93],.d [7,102,22],.d [10,12,13]],.p 4 [.d [77,199,203],.d [1,24,18],.d [3,7,26]]],.p 7 [.d [2,8,243,118],.d [4,6,104,232],.p 78 [.d [116,200,256],.d [6,212,26],.d [4,2,99],.d [10,97,104]],.d [12,8,14,18]],.p 12 [.d [104,117,216,136],.d [7,14,80,118]],.p 243 [.p 16 [.d [13,14,24],.d [134,192,265],.d [143,163,256],.d [13,80,19]],.p 14 [.d [238,13,19],.d [19,257,266],.d [12,7,21]],.p 238 [.d [14,137,104],.d [242,158,166],.d [20,257,209]],.d [16,242,76,195]]]]
private noncomputable def cert0part39 : Tree := .p 19 [.p 14 [.p 13 [.d [16,6,20,61],.p 16 [.d [18,232,24],.d [258,263,56],.d [13,125,8],.d [237,88,144]],.d [12,133,10,20],.d [18,168,219,211]],.p 17 [.p 232 [.d [16,18,22],.d [10,3,24],.d [20,257,209],.d [10,9,22],.d [16,13,219]],.p 246 [.d [10,8,20],.d [22,241,166],.d [16,20,24],.d [12,14,114]],.d [14,16,20,88],.d [20,224,24,64]],.p 9 [.d [224,155,1,181],.d [8,18,24,40],.d [6,10,20,24],.d [14,16,17,6]],.p 19 [.p 20 [.d [17,145,269],.p 19 [.z],.p 21 [.d [256,2],.d [20,13],.d [16,243],.d [22,159]],.d [13,18,21],.d [243,232,259],.p 22 [.d [21,33],.d [164,33],.d [17,246],.d [3,170]]],.p 18 [.d [16,33,233],.d [17,21,33],.d [13,20,170],.d [75,93,68],.d [17,243,224]],.p 18 [.d [16,20,26],.d [17,21,0],.d [13,22,26],.d [248,264,196],.d [17,20,10]]],.d [12,114,20,24,222],.p 9 [.d [16,17,4,262],.d [16,17,6,104],.d [16,17,7,207]]],.p 16 [.p 13 [.d [6,155,258,61],.p 18 [.d [16,233,238],.d [146,207,203],.d [144,174,262],.d [10,21,105]],.d [12,10,126,20],.d [16,8,20,26]],.p 18 [.p 14 [.d [17,258,190],.d [9,15,21],.d [19,232,33],.d [12,125,114],.d [16,17,9]],.d [13,155,226,268],.p 155 [.d [152,260,194],.d [14,20,24],.d [16,9,20]],.d [10,20,139,26]],.p 14 [.p 232 [.d [10,3,20],.p 260 [.d [3,75],.d [23,60],.d [5,26],.d [3,169],.d [4,5]],.d [10,9,20],.d [16,13,111]],.d [9,249,224,258],.d [19,17,21,33],.d [12,125,139,7],.d [16,9,133,143]],.p 13 [.d [138,5,20,26],.d [18,8,138,185],.d [12,249,8,21]],.p 9 [.p 4 [.d [260,1,84],.d [23,46,58],.d [24,256,56],.d [88,256,21]],.d [14,6,256,34],.d [6,104,256,200],.d [232,7,21,218]]],.p 16 [.p 13 [.d [6,17,21,0],.p 20 [.d [18,261,189],.d [17,21,0],.d [17,23,34],.d [17,202,43]],.d [12,10,126,168],.d [16,8,238,193]],.p 14 [.p 256 [.p 3 [.d [8,22],.d [232,224],.d [2,25],.d [4,22],.d [22,0]],.p 4 [.d [9,260],.d [256,3],.d [77,5],.d [260,6]],.d [16,260,21],.d [162,261,46],.d [4,44,32],.d [17,23,10]],.d [9,15,193,262],.d [19,17,232,21],.d [12,125,139,7],.d [16,9,33,132]],.p 18 [.p 20 [.d [14,24,1],.d [18,13,14],.d [21,246,232],.d [21,23,140]],.d [13,20,155,226],.p 155 [.d [21,145,25],.d [14,168,209],.d [16,133,246]],.d [10,21,174,245]],.p 13 [.d [18,138,88,0],.d [249,8,21,256],.d [12,18,8,232]],.p 9 [.p 4 [.d [18,24,1],.d [18,204,206],.d [256,24,45],.d [256,88,155]],.d [14,18,6,0],.d [6,18,211,192],.p 232 [.d [14,17,97],.d [155,224,3],.d [10,155,2]]]],.p 16 [.p 13 [.d [14,8,18,193],.p 14 [.d [232,259,46],.d [6,17,21],.d [12,125,139],.d [9,16,22]],.d [12,10,20,61],.d [16,20,230,87]],.p 17 [.p 14 [.d [9,20,224],.d [12,125,114],.d [16,9,17]],.p 18 [.d [13,20,226],.d [145,171,173],.d [17,10,21]],.p 20 [.d [232,170,1],.d [18,13,246],.d [22,194,203],.d [21,232,33]],.d [14,16,20,98],.d [18,10,22,217]],.p 18 [.p 170 [.d [21,256,196],.d [4,22,93],.d [23,5,31],.d [17,246,263],.d [4,22,5]],.d [13,21,17,174],.p 20 [.d [21,155,23],.d [23,155,243],.d [155,33,268]],.d [20,170,224,64]],.p 13 [.d [18,136,232,6],.p 249 [.d [138,218,43],.d [232,8,170],.d [18,232,8]],.d [12,18,21,126]],.p 14 [.d [17,232,21,222],.d [155,6,158,71],.d [12,125,9,15]]],.p 14 [.p 13 [.d [6,17,21,0],.p 17 [.d [14,230,22],.d [18,20,24],.d [22,202,263],.d [14,16,88],.d [18,10,24]],.d [12,126,10,20],.d [16,8,20,26]],.p 16 [.p 20 [.d [17,0,118],.d [21,194,31],.d [18,13,21],.d [232,243,34],.d [158,194,201]],.d [21,232,0,242],.d [13,22,26,218],.d [14,17,232,0]],.p 9 [.d [4,16,139,0],.d [16,112,104,26],.d [111,112,6,0],.d [14,126,237,243]],.d [12,125,139,7,181],.p 9 [.p 4 [.d [155,256,2],.d [155,256,206],.d [77,20,82],.d [6,7,24]],.d [6,155,0,257],.d [114,155,94,172]]]]
private noncomputable def cert0part40 : Tree := .p 7 [.p 15 [.p 14 [.d [13,17,51,202],.d [7,16,245,70],.p 19 [.d [18,205,32],.d [138,139,33],.d [138,139,171],.d [138,139,2]],.d [9,155,0,257]],.p 0 [.p 19 [.d [16,20,171],.d [18,260,191],.d [14,20,171],.d [248,24,45]],.p 5 [.d [10,3,24],.d [13,6,2],.p 4 [.d [170,160],.d [2,222],.d [193,263],.d [96,222]],.d [3,6,24],.d [96,0,86]],.p 219 [.d [3,104,222],.d [5,25,90],.d [10,9,205],.d [116,13,138]],.p 19 [.d [16,267,112],.d [18,260,191],.d [14,267,35]],.p 20 [.d [17,248,191],.d [202,251,184],.d [13,18,1],.d [15,233,1]],.p 3 [.p 25 [.d [20,17],.d [219,1],.d [17,22],.d [18,23],.d [3,219]],.d [10,30,22],.d [4,22,44],.d [30,219,22]],.d [5,104,99,180]],.p 10 [.d [7,3,16,18],.d [9,118,219,193],.d [15,7,17,216]],.p 246 [.d [13,14,23,55],.p 16 [.d [19,23,55],.d [246,21,0],.d [15,13,116],.d [14,95,23]],.p 241 [.p 19 [.d [16,243],.d [260,191],.d [14,20],.d [20,22]],.d [13,105,261],.d [75,196,264]],.d [16,241,20,55]],.p 13 [.d [14,246,8,248],.d [219,249,32,257],.d [8,55,167,263]],.p 10 [.d [16,216,66,199],.d [7,219,16,32]]],.p 9 [.p 4 [.d [14,6,2,18],.d [14,6,2,18],.d [14,70,18,24],.d [7,14,217,26]],.p 14 [.d [222,243,198,264],.d [104,16,245,40],.d [19,104,149,40],.d [9,95,17,54]],.d [7,110,18,198,58],.p 6 [.d [116,26,139,198],.d [13,216,17,191],.p 5 [.d [3,15,24],.d [10,2,25],.d [70,2,116],.d [86,96,3]],.d [7,94,4,17]]],.p 10 [.p 3 [.d [5,243,51,248],.d [5,243,118,1],.d [8,31,155,257],.d [4,8,243,44],.d [6,206,243,118]],.d [7,216,118,243,191],.p 15 [.p 14 [.d [219,241,168],.d [243,104,245],.d [9,17,219]],.p 17 [.d [138,18,105],.d [8,255,263],.d [18,219,22],.d [9,14,18]],.d [243,105,20,154],.p 13 [.d [14,111,259],.d [8,149,79],.d [18,259,265]]]],.p 4 [.p 6 [.p 26 [.d [19,15,41],.d [15,41,76],.d [19,18,202],.d [18,51,195]],.d [13,78,23,191],.d [217,133,212,191],.d [8,9,18,24]],.p 9 [.d [104,2,144,256],.d [7,10,6,111],.d [6,14,2,18]],.p 6 [.p 3 [.d [256,144,262],.d [87,1,18],.d [10,213,23],.d [51,0,15],.d [6,87,23]],.d [13,26,213,64],.d [69,26,15,198],.d [9,8,26,132]],.p 6 [.d [55,78,193,16],.p 13 [.d [14,8,26],.d [104,26,132],.d [55,118,195]],.d [26,133,211,66],.d [9,217,8,26]]],.p 8 [.p 3 [.d [5,16,1,22],.d [96,205,16,202],.d [0,206,15,56],.p 4 [.d [61,15,26],.d [95,206,210],.d [53,15,56]],.d [87,133,202,257]],.p 6 [.d [13,105,193,209],.d [5,13,105,205],.d [8,95,0,18]],.d [6,215,0,110,18],.p 13 [.d [14,5,111,245],.p 5 [.d [34,170,160],.d [96,0,116],.d [4,0,21],.d [6,3,201]]]],.p 10 [.p 9 [.d [5,118,212,192],.d [6,104,116,190],.d [14,78,3,118]],.p 9 [.d [4,243,199,245],.d [6,104,2,112],.p 14 [.d [104,2,16],.d [15,17,2],.d [51,151,266]]]]]
private noncomputable def cert0part41 : Tree := .p 11 [.p 3 [cert0part0,cert0part1,cert0part2,cert0part3,cert0part4,cert0part5,cert0part6],.p 8 [cert0part7,cert0part8,cert0part9,cert0part10,cert0part11,cert0part12,cert0part13],.p 10 [cert0part14,cert0part15,cert0part16,cert0part17,.p 11 [.p 9 [.p 2 [.d [3,110,18,24],.d [3,7,13,19],.d [3,26,110,235],.d [40,222,243,264],.d [3,24,110,18]],.p 3 [.d [4,8,18,22],.d [4,0,233,250],.d [8,4,22,18],.d [1,7,13,19],.d [4,8,25,19]],.p 3 [.d [4,110,40,18],.d [8,4,110,18],.d [2,6,227,236],.d [227,70,204,250],.d [1,4,110,18]],.p 8 [.d [1,17,104,60],.d [6,16,71,200],.d [3,7,104,17],.d [3,15,19,41]]],.p 3 [.p 8 [.d [3,12,123,28],.d [13,81,124,23],.d [5,62,123,192],.d [9,12,123,22],.d [6,13,124,23]],.p 12 [.d [104,15,88,124],.p 4 [.d [7,23,80],.d [9,2,123],.d [3,7,23],.d [2,214,123],.d [1,5,123]],.p 219 [.p 17 [.d [232,14],.d [124,122],.d [207,192],.d [20,24],.d [9,25],.d [10,114]],.d [7,2,17],.d [3,205,5],.d [12,114,7],.d [8,232,44]],.d [10,13,117,0],.d [7,116,124,1]],.p 8 [.d [115,124,210,54],.d [2,6,12,123],.d [9,0,12,123],.d [6,13,2,124]],.p 8 [.d [4,13,44,124],.d [61,62,23,124],.d [9,51,82,123],.d [62,13,215,124]],.p 8 [.d [88,13,124,201],.d [0,206,123,230],.d [6,5,110,123],.d [5,115,37,236]]],.p 3 [.p 8 [.d [3,12,16,28],.d [6,12,16,22],.d [5,115,206,204],.d [9,104,86,22],.p 12 [.d [13,243,25],.d [5,7,232],.d [232,19,25],.d [10,13,5],.d [7,147,153]]],.p 12 [.p 14 [.d [13,243,0],.d [16,22,1],.d [9,7,20],.d [15,19,44],.d [12,138,44],.d [9,15,117]],.d [4,0,233,250],.p 13 [.d [19,246,1],.d [8,14,20],.d [14,18,0],.d [10,12,5],.d [8,232,219]],.d [10,232,5,1],.p 7 [.d [104,116,2],.d [9,219,243],.d [219,4,104],.d [87,61,204]]],.p 8 [.d [2,6,12,16],.d [7,13,253,192],.d [9,104,0,232],.p 0 [.d [2,12,156],.d [5,22,224],.d [7,260,254],.d [2,19,15],.d [2,12,25]]],.p 8 [.d [62,61,246,152],.d [61,115,199,194],.d [9,104,86,23],.d [97,214,233,200]],.p 8 [.p 12 [.d [13,25,243],.d [4,219,133],.d [14,256,34],.d [10,5,13],.d [219,133,206]],.d [6,0,12,16],.d [9,5,226,37],.d [6,15,30,48]]]],cert0part18,cert0part19],.p 3 [cert0part20,cert0part21,cert0part22,cert0part23,.p 8 [.p 10 [.p 8 [.d [0,62,23,12],.d [61,9,23,19],.d [61,62,23,19]],.p 61 [.d [0,62,23,17],.d [62,23,17,120],.d [2,62,23,234],.d [8,0,4,14],.d [10,4,119,183]],.d [2,62,12,23,156],.p 62 [.d [68,4,243,251],.d [9,7,23,19],.d [7,1,253,263],.d [8,9,23,19],.d [11,1,13,72]],.d [61,13,17,23,89]],.p 1 [.p 4 [.d [23,197,216,254],.d [1,19,101,132],.p 61 [.d [0,200,14],.d [4,2,14],.d [8,0,53],.d [10,13,260]],.d [61,2,14,20],.d [62,114,269,252],.d [11,7,21,127]],.p 62 [.d [68,4,15,19],.p 23 [.d [68,14,224],.d [4,26,14],.d [68,240,232],.d [15,68,21],.d [15,38,179]],.d [8,1,23,14],.d [11,7,13,23]],.p 2 [.d [22,107,234,186],.d [0,23,107,234],.d [1,21,206,221],.d [61,23,54,19],.p 10 [.d [9,23,19],.d [61,13,23],.d [12,185,250]]],.p 68 [.d [0,4,18,14],.d [61,20,14,209],.d [0,4,254,241],.d [0,4,18,14]],.p 2 [.p 4 [.d [206,255,259],.d [23,61,14],.d [2,61,23],.d [199,23,74],.d [11,53,23]],.d [0,4,21,15],.p 61 [.d [0,68,21],.d [4,21,15],.d [43,0,21],.d [55,53,77]],.d [10,4,21,268]],.d [8,62,12,164,267]],.p 10 [.p 61 [.d [68,210,243,251],.d [0,12,23,108],.d [0,214,200,236],.d [10,0,4,13]],.p 61 [.d [2,12,23,156],.d [0,23,221,139],.d [0,9,23,119],.d [10,0,4,13]],.p 0 [.d [7,13,22,1],.d [61,13,68,19],.d [2,13,19,23],.d [7,13,27,24],.d [7,68,13,19]],.p 61 [.d [210,68,15,19],.p 0 [.d [22,1,18],.d [7,2,17],.d [27,15,24],.d [68,19,15]],.d [2,12,18,181]]],.p 10 [.p 62 [.d [1,194,214,236],.d [9,23,96,19],.p 7 [.d [0,2,14],.d [61,224,26],.d [10,9,39],.d [12,26,233]],.d [11,104,72,185]],.d [62,2,12,23,156],.d [61,9,104,23,19],.p 9 [.d [1,223,229,123],.d [7,213,254,149],.d [11,112,23,90],.d [62,12,23,156]]],.p 10 [.p 1 [.p 9 [.d [1,13,190],.d [62,15,19],.d [10,2,229],.d [11,12,21],.d [4,13,19]],.d [62,23,120,17],.d [2,13,23,17],.d [0,9,13,23],.d [2,13,23,17]],.p 9 [.d [7,13,23,19],.d [62,2,12,16],.d [11,1,7,235],.d [1,4,13,17]],.p 61 [.d [0,210,116,150],.p 7 [.d [0,2,12],.d [9,62,116],.d [62,72,97],.d [1,236,253]],.p 2 [.d [39,22,16],.d [0,7,232],.d [4,108,116],.d [77,116,36]]],.p 13 [.d [15,1,72,19],.d [119,210,39,150],.d [234,210,240,39],.d [11,62,215,230]]]],cert0part24],.p 4 [cert0part25,cert0part26,cert0part27,cert0part28,cert0part29,cert0part30],.p 6 [cert0part31,cert0part32,cert0part33,cert0part34,cert0part35,.p 8 [.p 3 [.p 9 [.d [1,13,60,124],.d [10,25,125,185],.d [10,94,25,124],.d [14,224,23,191]],.p 9 [.d [1,60,107,124],.d [69,2,125,255],.p 94 [.d [2,224,204],.d [4,13,0],.d [110,217,37],.d [7,12,111]],.d [10,14,50,209]],.p 9 [.d [40,60,13,22],.d [225,205,246,267],.p 10 [.d [8,12,22],.d [210,94,22],.d [7,13,112]],.d [2,226,209,232]],.p 1 [.d [4,13,44,124],.d [2,13,23,124],.d [4,9,25,13],.d [4,9,0,13]]],.p 9 [.p 4 [.d [107,7,124,23],.d [5,205,124,15],.d [1,3,7,13],.d [104,217,232,186]],.p 1 [.d [7,13,124,23],.d [7,13,25,124],.d [13,198,17,38],.d [3,4,13,124]],.p 1 [.d [12,198,67,156],.d [198,13,124,68],.p 12 [.d [26,135,254],.d [41,7,13],.d [13,26,112],.d [10,191,210],.d [7,13,208]],.d [3,4,13,124]],.p 10 [.d [3,7,13,17],.d [1,5,14,235],.d [1,7,13,124]]],.p 7 [.p 9 [.d [4,224,208,204],.d [107,205,244,266],.d [7,10,1,124],.d [97,1,14,81]],.p 4 [.d [9,26,104,184],.d [205,0,125,242],.d [3,9,104,124],.d [1,5,9,124]],.p 5 [.d [81,104,205,124],.d [3,224,41,196],.d [81,4,0,83],.p 0 [.d [2,202,263],.d [41,209,265],.d [28,25,124],.d [3,41,124]]],.d [9,104,41,232,37]],.p 9 [.p 4 [.p 26 [.d [122,224,208],.d [7,0,122],.d [123,223,205],.d [0,223,196],.d [1,124,15]],.d [5,122,205,145],.d [1,3,12,122],.d [5,125,99,186]],.p 1 [.p 10 [.d [3,5,122],.d [9,7,67],.d [5,13,67],.p 111 [.d [13,110],.d [15,21],.d [112,67],.d [123,84],.p 11 []]],.d [10,0,122,145],.d [107,198,38,236],.d [3,4,122,248]],.p 7 [.d [10,1,111,237],.d [4,10,122,145],.d [10,110,205,202]],.p 1 [.p 14 [.d [13,122,257],.d [97,21,153],.d [237,116,156],.d [7,17,21]],.d [14,97,38,268],.d [14,198,38,239],.d [3,4,14,97]]]]],.p 12 [cert0part36,cert0part37,cert0part38,cert0part39,.p 10 [.p 13 [.p 3 [.p 18 [.d [16,233,25],.d [17,20,2],.d [19,23,2],.d [13,20,104],.p 21 [.d [20,26],.d [207,259],.d [19,126],.d [16,23],.d [173,45]],.d [10,17,224]],.p 104 [.d [10,246,223],.d [13,20,2],.d [5,97,18],.d [9,18,0]],.p 0 [.d [19,135,263],.d [5,22,18],.d [224,2,249],.d [259,158,244],.d [22,202,166],.d [5,104,224]],.p 4 [.d [51,18,181],.d [9,257,249],.d [61,1,18],.d [2,62,23]],.p 5 [.d [0,6,18],.d [13,25,2],.d [4,25,21],.d [8,0,214]]],.p 5 [.d [126,3,18,24],.d [4,126,8,18],.d [80,126,2,18],.d [3,6,16,241]],.p 126 [.d [133,3,241,259],.d [6,133,20,2],.p 19 [.d [238,3,248],.d [133,3,20],.d [133,66,199],.d [133,20,3]],.d [9,17,3,21]],.p 8 [.d [232,150,193,208],.d [10,3,222,249],.d [5,97,249,257],.d [3,9,127,41]]],.p 13 [.p 104 [.d [3,97,127,21],.d [13,97,246,254],.p 18 [.d [16,259,196],.d [127,0,21],.d [127,207,259],.d [127,21,0],.d [10,224,17]],.d [5,9,18,168]],.p 126 [.d [6,133,248,257],.p 9 [.d [4,127,40],.d [6,8,132],.d [10,97,111],.d [126,117,232]],.d [6,19,127,206],.d [9,17,201,212]],.p 104 [.d [3,133,20,97],.p 126 [.d [133,0,257],.d [97,107,20],.d [132,249,0],.d [9,240,21]],.d [5,9,20,249]],.p 5 [.d [126,18,216,76],.d [4,126,18,216],.d [3,88,238,248],.d [8,126,18,29]]],.p 9 [.d [97,118,211,143,191],.d [2,88,104,243,248],.p 97 [.d [230,6,118,0],.d [4,230,8,118],.d [6,104,2,162]],.d [97,117,80,240,207]],.p 13 [.p 127 [.p 126 [.d [9,97,21],.d [5,171,253],.d [9,17,5]],.d [16,18,216,191],.d [17,23,216,191],.d [13,16,219,257]],.p 8 [.d [3,126,246,41],.d [5,97,127,242],.p 9 [.d [230,4,106],.d [97,105,213],.d [105,200,46]],.d [13,230,6,134]],.p 5 [.p 18 [.d [126,20,24],.d [127,133,245],.d [127,133,165],.d [127,133,207]],.d [4,18,126,168],.d [3,6,18,259],.d [104,97,18,259]],.p 8 [.d [3,126,246,41],.d [219,137,249,28],.d [5,126,246,1]]]],cert0part40]]
private noncomputable def tree0 : Tree := cert0part41
theorem checkRoot0 : check rows masks syndrome logical 8 3325420910639540633099316419485080330066451859966099618442093890764105088260096 3 1 tree0 = true := by
  decide +kernel
private theorem columnsFromMasks : ∀ i : Fin 54, syndrome i.val =
    gatherBits (List.range 270) (fun r => (masks r).testBit i.val) := by
  decide +kernel

private theorem masksFromRows : ∀ r : Fin 270, masks r.val =
    gatherBits (rows r.val) (fun _ => true) := by
  decide +kernel

private theorem synBound : ∀ i : Fin 54, baseSyn i.val < 2 ^ 27 := by decide +kernel
private theorem logBound : ∀ i : Fin 54, logical i.val < 2 ^ 2 := by decide +kernel


private theorem fullBound : ∀ i : Fin 54, syndrome i.val < 2 ^ 270 := by decide +kernel

private theorem selectedFinite : ∀ (i : Fin 54) (r : Fin 270),
    (syndrome i.val).testBit r.val = pickParity (picks r.val) (baseSyn i.val) := by
  decide +kernel

private theorem selectedVerified (i : Fin 54) (r : Nat) :
    (syndrome i.val).testBit r = pickParity (picks r) (baseSyn i.val) := by
  by_cases hr : r < 270
  · exact selectedFinite i ⟨r, hr⟩
  · have ha : picksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    have hb : (syndrome i.val).testBit r = false :=
      Nat.testBit_lt_two_pow ((fullBound i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [picks, ha, hb, pickParity]

private theorem prefixPicks : ∀ r : Fin 27, picks r.val = [r.val] := by decide +kernel

private theorem syndromeZero (s : Finset Nat) (h : ∀ i ∈ s, i < 54) :
    foldBits syndrome s = 0 ↔ foldBits baseSyn s = 0 :=
  zeroEquivalent baseSyn syndrome picks synBound selectedVerified prefixPicks s h

private theorem maskCorrect (i : Fin 54) (r : Nat) :
    (masks r).testBit i.val = true ↔ i.val ∈ rows r := by
  by_cases hr : r < 270
  · rw [masksFromRows ⟨r, hr⟩, gatherBits_test]
    simp
  · have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    have hb : masksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 270 ≤ r
      omega)
    simp [rows, masks, ha, hb]

private theorem rowCorrect (i : Fin 54) (r : Nat) :
    i.val ∈ rows r ↔ (syndrome i.val).testBit r = true := by
  rw [columnsFromMasks i, gatherBits_test, List.mem_range, maskCorrect]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  by_contra! hr
  have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
    change 270 ≤ r
    omega)
  simp [rows, ha] at h

private theorem baseMasks : ∀ r : Fin 27, matXBits r = masks r.val := by decide +kernel

private theorem checkCoefficients : ∀ (r : Fin 27) (i : Fin 54),
    maskRow (checks r) i = bitZ ((baseSyn i.val).testBit r.val) := by
  intro r i
  have he : maskRow (checks r) i = bitZ ((matXBits r).testBit i.val) :=
    (congrFun (congrFun matchChecks r) i).symm
  rw [he, baseMasks r]
  apply congrArg bitZ
  have h : (masks r.val).testBit i.val = (syndrome i.val).testBit r.val :=
    Bool.eq_iff_iff.mpr ((maskCorrect i r.val).trans (rowCorrect i r.val))
  rw [h, selectedVerified i, prefixPicks r]; simp [pickParity]

private def logMask (r : Fin 2) : Nat :=
  matFullBits (finSumFinEquiv (Sum.inr r))

private theorem logColumns : ∀ i : Fin 54, logical i.val =
    gatherBits (List.range 2)
      (fun r => if hr : r < 2 then (logMask ⟨r, hr⟩).testBit i.val else false) := by
  decide +kernel

private theorem logCoefficients : ∀ (r : Fin 2) (i : Fin 54),
    maskRow (logs r) i = bitZ ((logical i.val).testBit r.val) := by
  intro r i
  have he : maskRow (logs r) i = bitZ ((logMask r).testBit i.val) := by
    have h := congrFun (congrFun matchFull (finSumFinEquiv (Sum.inr r))) i
    simpa [Matrix.submatrix_apply, Matrix.fromRows, logMask, matFull, binaryMatrix, binaryRow] using h
  rw [he, logColumns i]
  apply congrArg bitZ
  apply Bool.eq_iff_iff.mpr
  rw [gatherBits_test, List.mem_range]
  simp [r.isLt]

theorem _root_.solution
    (v : BBCode.Qubit 27 1 → ZMod 2)
    (hlog : BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B v)
    (hanchor : v (Sum.inl 0) ≠ 0)
    (hmin : ∀ w : BBCode.Qubit 27 1 → ZMod 2,
      BBCode.weight w < BBCode.weight v → ¬ BBCode.IsZLogical WalkingCat.q54A WalkingCat.q54B w) :
    10 ≤ BBCode.weight v := by
  let e := qubitIndex 27 1
  let f := grpIndex 27 1
  let X := (HX q54A q54B).submatrix f e
  let Z := (HZ q54A q54B).submatrix f e
  let M : Matrix (Fin 27 ⊕ Fin 2) (Fin 54) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrX : (HX q54A q54B).rank = 26 := by
    rw [← Matrix.rank_submatrix _ f e, matchX, rank_matX]
  have hrZ : Z.rank = 26 := by
    simp only [Z, Matrix.rank_submatrix, ← hz_from_hx, hrX]
  have hrM : M.rank = 28 := by
    rw [← Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl (Fin 54))]
    change ((Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
      finSumFinEquiv.symm (Equiv.refl (Fin 54))).rank = _
    rw [matchFull, rank_matFull]
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M
    · change (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
        ((HZ q54A q54B).submatrix f e)ᵀ = 0
      rw [matchZ]
      exact orthogonal
    · rw [hrM, hrZ, Fintype.card_fin]
  have characterize (w : Fin 54 → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      rw [show X = _ from matchX.trans matchChecks]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  let z := v ∘ e
  have hzW : weight z = weight v := weight_equiv e v
  have hh := (characterize z).mp ((indexZ q54A q54B v).mp hlog)
  have ha : z (0 : Fin 54) ≠ 0 := by
    change v (e (0 : Fin 54)) ≠ 0
    rwa [show e (0 : Fin 54) = Sum.inl 0 by decide]
  by_contra! hlt
  have hcard : weight z ≤ 8 + 1 := by omega
  apply reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect
    syndromeZero checkCoefficients logCoefficients synBound logBound 0 8 tree0 checkRoot0
    z ha hcard hh.1 hh.2
  intro a hal hA hL
  let w := a ∘ e.symm
  have he : w ∘ e = a := funext fun i => congrArg a (e.symm_apply_apply i)
  have hw : IsZLogical q54A q54B w := by
    apply (indexZ q54A q54B w).mpr
    change X *ᵥ (w ∘ e) = 0 ∧ (w ∘ e) ∉ rowSpace Z
    rw [he]
    exact (characterize a).mpr ⟨hA,hL⟩
  exact hmin w (by rw [show weight w = weight a from weight_equiv e.symm a, ← hzW]; exact hal) hw

end BBCode
