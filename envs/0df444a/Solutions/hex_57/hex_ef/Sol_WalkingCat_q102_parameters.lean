-- Prove2me | solution 1 for WalkingCat.q102_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:29:03.253538+00:00
-- url     : https://prove2.me/submissions/3c920391-cfed-4eec-bad0-72cf537de382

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

private def checks : Fin 51 → List (Fin 102) := ![[22, 26, 37, 50, 70, 79, 80, 86], [0, 23, 27, 38, 71, 80, 81, 87], [1, 24, 28, 39, 72, 81, 82, 88], [2, 25, 29, 40, 73, 82, 83, 89], [3, 26, 30, 41, 74, 83, 84, 90], [4, 27, 31, 42, 75, 84, 85, 91], [5, 28, 32, 43, 76, 85, 86, 92], [6, 29, 33, 44, 77, 86, 87, 93], [7, 30, 34, 45, 78, 87, 88, 94], [8, 31, 35, 46, 79, 88, 89, 95], [9, 32, 36, 47, 80, 89, 90, 96], [10, 33, 37, 48, 81, 90, 91, 97], [11, 34, 38, 49, 82, 91, 92, 98], [12, 35, 39, 50, 83, 92, 93, 99], [0, 13, 36, 40, 84, 93, 94, 100], [1, 14, 37, 41, 85, 94, 95, 101], [2, 15, 38, 42, 51, 86, 95, 96], [3, 16, 39, 43, 52, 87, 96, 97], [4, 17, 40, 44, 53, 88, 97, 98], [5, 18, 41, 45, 54, 89, 98, 99], [6, 19, 42, 46, 55, 90, 99, 100], [7, 20, 43, 47, 56, 91, 100, 101], [8, 21, 44, 48, 51, 57, 92, 101], [9, 22, 45, 49, 51, 52, 58, 93], [10, 23, 46, 50, 52, 53, 59, 94], [0, 11, 24, 47, 53, 54, 60, 95], [1, 12, 25, 48, 54, 55, 61, 96], [2, 13, 26, 49, 55, 56, 62, 97], [3, 14, 27, 50, 56, 57, 63, 98], [0, 4, 15, 28, 57, 58, 64, 99], [1, 5, 16, 29, 58, 59, 65, 100], [2, 6, 17, 30, 59, 60, 66, 101], [3, 7, 18, 31, 51, 60, 61, 67], [4, 8, 19, 32, 52, 61, 62, 68], [5, 9, 20, 33, 53, 62, 63, 69], [6, 10, 21, 34, 54, 63, 64, 70], [7, 11, 22, 35, 55, 64, 65, 71], [8, 12, 23, 36, 56, 65, 66, 72], [9, 13, 24, 37, 57, 66, 67, 73], [10, 14, 25, 38, 58, 67, 68, 74], [11, 15, 26, 39, 59, 68, 69, 75], [12, 16, 27, 40, 60, 69, 70, 76], [13, 17, 28, 41, 61, 70, 71, 77], [14, 18, 29, 42, 62, 71, 72, 78], [15, 19, 30, 43, 63, 72, 73, 79], [16, 20, 31, 44, 64, 73, 74, 80], [17, 21, 32, 45, 65, 74, 75, 81], [18, 22, 33, 46, 66, 75, 76, 82], [19, 23, 34, 47, 67, 76, 77, 83], [20, 24, 35, 48, 68, 77, 78, 84], [21, 25, 36, 49, 69, 78, 79, 85]]
private def logs : Fin 22 → List (Fin 102) := ![[0, 1, 3, 4, 5, 9, 11, 12, 15, 16, 17, 18, 21, 22, 24, 25, 27, 30, 31, 34, 35, 36, 38, 39, 40], [0, 2, 3, 6, 9, 10, 11, 13, 15, 19, 21, 23, 24, 26, 27, 28, 30, 32, 34, 37, 38, 41], [1, 3, 4, 7, 10, 11, 12, 14, 16, 20, 22, 24, 25, 27, 28, 29, 31, 33, 35, 38, 39, 42], [0, 1, 2, 3, 8, 9, 13, 16, 18, 22, 23, 24, 26, 27, 28, 29, 31, 32, 35, 38, 43], [1, 2, 3, 4, 9, 10, 14, 17, 19, 23, 24, 25, 27, 28, 29, 30, 32, 33, 36, 39, 44], [0, 1, 2, 9, 10, 12, 16, 17, 20, 21, 22, 26, 27, 28, 29, 33, 35, 36, 37, 38, 39, 45], [0, 2, 4, 5, 9, 10, 12, 13, 15, 16, 23, 24, 25, 28, 29, 31, 35, 37, 46], [1, 3, 5, 6, 10, 11, 13, 14, 16, 17, 24, 25, 26, 29, 30, 32, 36, 38, 47], [2, 4, 6, 7, 11, 12, 14, 15, 17, 18, 25, 26, 27, 30, 31, 33, 37, 39, 48], [0, 1, 4, 7, 8, 9, 11, 13, 17, 19, 21, 22, 24, 25, 26, 28, 30, 32, 35, 36, 39, 49], [0, 2, 3, 4, 8, 10, 11, 14, 15, 16, 17, 20, 21, 23, 24, 26, 29, 30, 33, 34, 35, 37, 38, 39, 50], [0, 1, 3, 4, 7, 9, 11, 12, 14, 22, 24, 25, 27, 28, 30, 32, 33, 35, 36, 39, 51], [0, 2, 3, 8, 9, 10, 11, 13, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 35, 37, 38, 39, 52], [0, 5, 10, 14, 15, 16, 19, 21, 23, 28, 29, 35, 53], [1, 6, 11, 15, 16, 17, 20, 22, 24, 29, 30, 36, 54], [2, 7, 12, 16, 17, 18, 21, 23, 25, 30, 31, 37, 55], [3, 8, 13, 17, 18, 19, 22, 24, 26, 31, 32, 38, 56], [4, 9, 14, 18, 19, 20, 23, 25, 27, 32, 33, 39, 57], [0, 1, 3, 4, 9, 10, 11, 12, 16, 17, 18, 19, 20, 22, 25, 26, 27, 28, 30, 31, 33, 35, 36, 38, 39, 58], [0, 2, 3, 9, 10, 13, 15, 16, 19, 20, 22, 23, 24, 25, 26, 28, 29, 30, 32, 35, 37, 38, 59], [1, 3, 4, 10, 11, 14, 16, 17, 20, 21, 23, 24, 25, 26, 27, 29, 30, 31, 33, 36, 38, 39, 60], [0, 1, 2, 3, 9, 16, 26, 28, 32, 35, 36, 37, 38, 61]]
private def matXBits : Fin 51 → ℕ := ![79185821777504965771657216, 158371643552758131729629185, 316743287105516263459258370, 633486574211032526918516740, 1266973148422065053837033480, 2533946296844130107674066960, 5067892593688260215348133920, 10135785187376520430696267840, 20271570374753040861392535680, 40543140749506081722785071360, 81086281499012163445570142720, 162172562998024326891140285440, 324345125996048653782280570880, 648690251992097307564561141760, 1297380503984192363329308598273, 2594761007968384726658617196546, 118919615023854099130235256836, 237839230047708198260470513672, 475678460095416396520941027344, 951356920190832793041882054688, 1902713840381665586083764109376, 3805427680763331172167528218752, 2540252960613746990148057301248, 9903520314578626109115466240, 19807040629157252218230932480, 39614081258312252636648179713, 79228162516624505273296359426, 158456325033249010546592718852, 316912650066498021093185437704, 633825300132993790386557190161, 1267650600265987580773114380322, 2535301200531975161546228760644, 151034968905458385032, 302069937810916770064, 604139875621833540128, 1208279751243667080256, 2416559502487334160512, 4833119004974668321024, 9666238009949336642048, 19332476019898673284096, 38664952039797346568192, 77329904079594693136384, 154659808159189386272768, 309319616318378772545536, 618639232636757545091072, 1237278465273515090182144, 2474556930547030180364288, 4949113861094060360728576, 9898227722188120721457152, 19796455444376241442914304, 39592910888752482885828608]
private def matX : Matrix (Fin 51) (Fin 102) (ZMod 2) := binaryMatrix matXBits
private def matZ : Matrix (Fin 51) (Fin 102) (ZMod 2) :=
  fun i => binaryRow (![1284520581332294852214784, 2569041162664589704429568, 5138082325329179408859136, 10276164650658358817718272, 20552329301316717635436544, 41104658602633435270873088, 82209317205266870541746176, 164418634410533741083492352, 328837268821067482166984704, 657674537642134964333969408, 1315349075284269928667938816, 2630698150568539857335877632, 5261396301137079714671755264, 10522792602274159429343510528, 21045585204548318858687021056, 42091170409096637717374042112, 84182340818193275434748084224, 168364681636386550869496168448, 336729363272773101738992336896, 673458726545543951678170988545, 1346917453091087903356341977090, 2693834906182175806712683954180, 317067411451436259238368772104, 634134822902872518476737544208, 1268269645805745036953475088416, 2536539291611490073906950176832, 2476182310064793626901217408, 4952364620129587253802434816, 9904729240256922707791184385, 19809458480511593615768683523, 39618916961023187231537367046, 79237833922046374463074734092, 158475667844092748926149468184, 316951335688185497852298936368, 633902671376370995704597872736, 1267805342752739739609382060225, 2535610685505479479218764120450, 618970098043604250529104644, 1237940196087208501058209288, 2475880392174417002116418576, 4951760784348834004232837152, 9903521568697668008465674304, 19807043137395336016931348608, 39614086274790672033862697216, 79228172549581344067725394432, 158456345099162688135450788864, 316912690198325376270901577728, 633825380396650752541803155456, 1267650760793301505083606310912, 2535301521586603010167212621824, 642260290666147426107392] i)
private def matFullBits : Fin 73 → ℕ := ![79185821777504965771657216, 158371643552758131729629185, 316743287105516263459258370, 633486574211032526918516740, 1266973148422065053837033480, 2533946296844130107674066960, 5067892593688260215348133920, 10135785187376520430696267840, 20271570374753040861392535680, 40543140749506081722785071360, 81086281499012163445570142720, 162172562998024326891140285440, 324345125996048653782280570880, 648690251992097307564561141760, 1297380503984192363329308598273, 2594761007968384726658617196546, 118919615023854099130235256836, 237839230047708198260470513672, 475678460095416396520941027344, 951356920190832793041882054688, 1902713840381665586083764109376, 3805427680763331172167528218752, 2540252960613746990148057301248, 9903520314578626109115466240, 19807040629157252218230932480, 39614081258312252636648179713, 79228162516624505273296359426, 158456325033249010546592718852, 316912650066498021093185437704, 633825300132993790386557190161, 1267650600265987580773114380322, 2535301200531975161546228760644, 151034968905458385032, 302069937810916770064, 604139875621833540128, 1208279751243667080256, 2416559502487334160512, 4833119004974668321024, 9666238009949336642048, 19332476019898673284096, 38664952039797346568192, 77329904079594693136384, 154659808159189386272768, 309319616318378772545536, 618639232636757545091072, 1237278465273515090182144, 2474556930547030180364288, 4949113861094060360728576, 9898227722188120721457152, 19796455444376241442914304, 39592910888752482885828608, 2047816997435, 2634386288205, 5268772576410, 9112809448207, 18225618896414, 36259128088071, 70543554491957, 141087108983914, 282174217967828, 563608549993363, 1126923815341341, 2252467064560283, 4504606762020621, 9007234430911521, 18014468861823042, 36028937723646084, 72057875447292168, 144115750894584336, 288231316185357851, 576461205285742093, 1152922410571484186, 2305843529240347151]
private def matFull : Matrix (Fin 73) (Fin 102) (ZMod 2) := binaryMatrix matFullBits

private theorem matchX : (HX q102A q102B).submatrix (grpIndex 51 1) (qubitIndex 51 1) = matX := by
  apply matrixByEntries
  decide +kernel

private theorem matchZ : (HZ q102A q102B).submatrix (grpIndex 51 1) (qubitIndex 51 1) = matZ := by
  apply matrixByEntries
  decide +kernel

private theorem matchChecks : matX = fun i => maskRow (checks i) := by
  apply matrixByEntries
  decide +kernel

private theorem matchFull : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
    finSumFinEquiv.symm (Equiv.refl (Fin 102)) = matFull := by
  apply matrixByEntries
  decide +kernel

private theorem rank_matX : matX.rank = 40 := by
  let minor : Fin 40 → ℕ := ![137510256640, 275020513281, 550041026562, 570425348, 1140850696, 2281701392, 4563402784, 9126805568, 18253611136, 36507222272, 73014444544, 146028889088, 292057778176, 584115556352, 68719484929, 137438969858, 274877939716, 549755879432, 131088, 262176, 524352, 1048704, 2097408, 4194816, 8389632, 16779265, 33558530, 67117060, 134234120, 268468241, 536936482, 1073872964, 2147745928, 4295491856, 8590983712, 17181967424, 34363934848, 68727869696, 137455739392, 274911478784]
  let inverse : Fin 40 → ℕ := ![741509270848, 176710815227, 1094897342134, 142044870487, 1024357360622, 744890290343, 183405753909, 366811507818, 733623015636, 162951833299, 993282146534, 78434671607, 156869343214, 986385867420, 101355118339, 565175989062, 512178549239, 1024357098478, 744889766055, 183404705333, 366809410666, 733618821332, 162943444691, 993298923750, 819876828855, 58635139605, 117270279210, 234540558420, 831378972136, 1044920315051, 250707362669, 928178506650, 468099501327, 936199002654, 477697256967, 493192925518, 313738670044, 269474976504, 538949953008, 370754635424]
  let selected : Fin 40 → ℕ := fun i => matXBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] i)
  let coefficients : Fin 51 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 948305369659, 435363032653, 870726065306, 316716425999, 633432851998, 1074755999239, 174810314293, 349620628586, 699241257172, 658596572051, 1023908498717]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matX.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 40) (Fin 40) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matXBits
    apply mulBinaryMatrix
    decide +kernel

private theorem rank_matFull : matFull.rank = 62 := by
  let minor : Fin 62 → ℕ := ![1126037417099264, 275020513281, 550041026562, 1100082053124, 2200164106248, 4400328212496, 8800656424992, 17601312849984, 35202625699968, 70405251399936, 140810502799872, 281621005599744, 563242011199488, 1126484022398976, 1168231112705, 2336462225410, 2256472738136068, 4512945476272136, 9025890952544272, 18051781905088544, 36103563810177088, 72207127620354176, 146666055054393600, 295583909922472448, 591167819844944896, 1180083839876204545, 2360167679752409090, 108649341077430276, 217298682154860552, 432345564496035857, 864691128992071714, 1729382257984143428, 3461016315781972104, 2310346613136556304, 9007207845724704, 18014415691449408, 36028831382898816, 72057662765797632, 144115325531595264, 288230651063190528, 2047816997435, 2634386288205, 5268772576410, 9112809448207, 18225618896414, 36259128088071, 70543554491957, 141087108983914, 282174217967828, 563608549993363, 1126923815341341, 2252467064560283, 4504606762020621, 9007234430911521, 18014468861823042, 36028937723646084, 72057875447292168, 144115750894584336, 288231316185357851, 576461205285742093, 1152922410571484186, 2305843529240347151]
  let inverse : Fin 62 → ℕ := ![1933434650966610031, 3864617314069527269, 511559771248296562, 672847873649067349, 1567367539704089371, 3134736178919806518, 4277029811084057556, 2127955715313965978, 4356316090985508030, 1431977037684928373, 2861702014714528977, 2619835154934408592, 2560602239212813609, 3118885255689770961, 4444799593744794512, 1660876407563743384, 3319502114825429296, 3971155321023196754, 364470407482339478, 726687111522515735, 1451123522742973998, 3396397798139475926, 3611454300255524884, 1083950857936542746, 1833343563797952901, 3666687127595905802, 693498337733710252, 1384745975165363032, 2378886606231444794, 2970434094265177670, 4478997983242764559, 1688615989800480300, 3004711382838675410, 4557483264519791143, 1309545649434801142, 2536748108882093661, 3269252107802632328, 3958597253029866643, 498101021753503535, 996202043507007070, 2072436993636820790, 4530966937868146150, 1268000868661347919, 2536001737322695838, 3268904145099435829, 3570488406940412003, 589905418824181455, 1671734770558569519, 3343468665835586149, 3503355037959743817, 967843630634378538, 532751328998873994, 695201804841875109, 1388152909381692746, 2442037525418744613, 2952569323488084035, 4443338261478731013, 1659995520194325938, 3319992139900279652, 3971028957138878657, 174926320232953402, 267501564406279621]
  let selected : Fin 62 → ℕ := fun i => matFullBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] i)
  let coefficients : Fin 73 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472, 274877906944, 549755813888, 948305369659, 435363032653, 870726065306, 316716425999, 633432851998, 1074755999239, 174810314293, 349620628586, 699241257172, 658596572051, 1023908498717, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 562949953421312, 1125899906842624, 2251799813685248, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 72057594037927936, 144115188075855872, 288230376151711744, 576460752303423488, 1152921504606846976, 2305843009213693952]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matFull.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 62) (Fin 62) (ZMod 2)) =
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
  have hz : matZᵀ = binaryMatrix ![35165569024, 70331138048, 140662276096, 281324552192, 562649104384, 1125298208768, 2250596417536, 4501192835072, 9002385670144, 18004771340288, 36009542680576, 72019085361152, 144038170722304, 288076341444608, 576152682889216, 1152305365778432, 52810917871617, 105621835743234, 211243671486468, 422487342972936, 844974685945872, 1689949371891744, 1128098930098241, 4398046511235, 8796093022470, 17592186044940, 35184372089880, 70368744179760, 140737488359520, 281474976719040, 562949953438080, 1125899906876160, 67073, 134146, 268292, 536584, 1073168, 2146336, 4292672, 8585344, 17170688, 34341376, 68682752, 137365504, 274731008, 549462016, 1098924032, 2197848064, 4395696128, 8791392256, 17582784512, 1126037417099264, 275020513281, 550041026562, 1100082053124, 2200164106248, 4400328212496, 8800656424992, 17601312849984, 35202625699968, 70405251399936, 140810502799872, 281621005599744, 563242011199488, 1126484022398976, 1168231112705, 2336462225410, 4672924450820, 9345848901640, 18691697803280, 37383395606560, 74766791213120, 149533582426240, 299067164852480, 598134329704960, 1196268659409920, 140737505134593, 281475010269186, 562950020538372, 1125900041076744, 268468241, 536936482, 1073872964, 2147745928, 4295491856, 8590983712, 17181967424, 34363934848, 68727869696, 137455739392, 274911478784, 549822957568, 1099645915136, 2199291830272, 4398583660544, 8797167321088, 17594334642176, 35188669284352, 70377338568704, 140754677137408, 281509354274816, 563018708549632] := by
    apply matrixByEntries
    decide +kernel
  have he : (matFull * matZᵀ) = 0 := by
    rw [hz, show (0 : Matrix (Fin 73) (Fin 51) (ZMod 2)) = binaryMatrix (fun _ => 0) by
      ext i j
      simp [binaryMatrix, binaryRow, bitZ]]
    apply mulBinaryMatrix
    decide +kernel
  ext i j
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.symm : Fin (51+22) ≃ _).surjective i
  have hh := congrFun (congrFun (matchFull) p)
  have hc := congrFun (congrFun he p) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hc ⊢
  simp_rw [← hh] at hc
  exact hc


open WalkCertificate
private def rowsData : Array (List Nat) := #[[22, 26, 37, 50, 70, 79, 80, 86], [0, 23, 27, 38, 71, 80, 81, 87], [1, 24, 28, 39, 72, 81, 82, 88], [2, 25, 29, 40, 73, 82, 83, 89], [3, 26, 30, 41, 74, 83, 84, 90], [4, 27, 31, 42, 75, 84, 85, 91], [5, 28, 32, 43, 76, 85, 86, 92], [6, 29, 33, 44, 77, 86, 87, 93], [7, 30, 34, 45, 78, 87, 88, 94], [8, 31, 35, 46, 79, 88, 89, 95], [9, 32, 36, 47, 80, 89, 90, 96], [10, 33, 37, 48, 81, 90, 91, 97], [11, 34, 38, 49, 82, 91, 92, 98], [12, 35, 39, 50, 83, 92, 93, 99], [0, 13, 36, 40, 84, 93, 94, 100], [1, 14, 37, 41, 85, 94, 95, 101], [2, 15, 38, 42, 51, 86, 95, 96], [3, 16, 39, 43, 52, 87, 96, 97], [4, 17, 40, 44, 53, 88, 97, 98], [5, 18, 41, 45, 54, 89, 98, 99], [6, 19, 42, 46, 55, 90, 99, 100], [7, 20, 43, 47, 56, 91, 100, 101], [8, 21, 44, 48, 51, 57, 92, 101], [9, 22, 45, 49, 51, 52, 58, 93], [10, 23, 46, 50, 52, 53, 59, 94], [0, 11, 24, 47, 53, 54, 60, 95], [1, 12, 25, 48, 54, 55, 61, 96], [2, 13, 26, 49, 55, 56, 62, 97], [3, 14, 27, 50, 56, 57, 63, 98], [0, 4, 15, 28, 57, 58, 64, 99], [1, 5, 16, 29, 58, 59, 65, 100], [2, 6, 17, 30, 59, 60, 66, 101], [3, 7, 18, 31, 51, 60, 61, 67], [4, 8, 19, 32, 52, 61, 62, 68], [5, 9, 20, 33, 53, 62, 63, 69], [6, 10, 21, 34, 54, 63, 64, 70], [7, 11, 22, 35, 55, 64, 65, 71], [8, 12, 23, 36, 56, 65, 66, 72], [9, 13, 24, 37, 57, 66, 67, 73], [10, 14, 25, 38, 58, 67, 68, 74], [11, 15, 26, 39, 59, 68, 69, 75], [12, 16, 27, 40, 60, 69, 70, 76], [13, 17, 28, 41, 61, 70, 71, 77], [14, 18, 29, 42, 62, 71, 72, 78], [15, 19, 30, 43, 63, 72, 73, 79], [16, 20, 31, 44, 64, 73, 74, 80], [17, 21, 32, 45, 65, 74, 75, 81], [18, 22, 33, 46, 66, 75, 76, 82], [19, 23, 34, 47, 67, 76, 77, 83], [20, 24, 35, 48, 68, 77, 78, 84], [21, 25, 36, 49, 69, 78, 79, 85]]
private def masksData : Array Nat := #[79185821777504965771657216, 158371643552758131729629185, 316743287105516263459258370, 633486574211032526918516740, 1266973148422065053837033480, 2533946296844130107674066960, 5067892593688260215348133920, 10135785187376520430696267840, 20271570374753040861392535680, 40543140749506081722785071360, 81086281499012163445570142720, 162172562998024326891140285440, 324345125996048653782280570880, 648690251992097307564561141760, 1297380503984192363329308598273, 2594761007968384726658617196546, 118919615023854099130235256836, 237839230047708198260470513672, 475678460095416396520941027344, 951356920190832793041882054688, 1902713840381665586083764109376, 3805427680763331172167528218752, 2540252960613746990148057301248, 9903520314578626109115466240, 19807040629157252218230932480, 39614081258312252636648179713, 79228162516624505273296359426, 158456325033249010546592718852, 316912650066498021093185437704, 633825300132993790386557190161, 1267650600265987580773114380322, 2535301200531975161546228760644, 151034968905458385032, 302069937810916770064, 604139875621833540128, 1208279751243667080256, 2416559502487334160512, 4833119004974668321024, 9666238009949336642048, 19332476019898673284096, 38664952039797346568192, 77329904079594693136384, 154659808159189386272768, 309319616318378772545536, 618639232636757545091072, 1237278465273515090182144, 2474556930547030180364288, 4949113861094060360728576, 9898227722188120721457152, 19796455444376241442914304, 39592910888752482885828608]
private def masks (q : Nat) := masksData[q]?.getD 0
private def syndromeData : Array Nat := #[570441730, 1140883460, 2281766920, 4563533840, 9127067680, 18254135360, 36508270720, 73016541440, 146033082880, 292066165760, 584132331520, 1168264663040, 2336529326080, 4673058652160, 9346117304320, 18692234608640, 37384469217280, 74768938434560, 149537876869120, 299075753738240, 598151507476480, 1196303014952960, 140806216220673, 281612432441346, 563224864882692, 1126449729765384, 1099645845521, 2199291691042, 4398583382084, 8797166764168, 17594333528336, 35188667056672, 70377334113344, 140754668226688, 281509336453376, 563018672906752, 1126037345813504, 274877941761, 549755883522, 1099511767044, 2199023534088, 4398047068176, 8796094136352, 17592188272704, 35184376545408, 70368753090816, 140737506181632, 281475012363264, 562950024726528, 1125900049453056, 285220865, 4307615744, 8615231488, 17230462976, 34460925952, 68921851904, 137843703808, 275687407616, 551374815232, 1102749630464, 2205499260928, 4410998521856, 8821997043712, 17643994087424, 35287988174848, 70575976349696, 141151952699392, 282303905398784, 564607810797568, 1129215621595136, 6631429505025, 13262859010050, 26525718020100, 53051436040200, 106102872080400, 212205744160800, 424411488321600, 848822976643200, 1697645953286400, 1143492092887553, 35184372089859, 70368744179718, 140737488359436, 281474976718872, 562949953437744, 1125899906875488, 65729, 131458, 262916, 525832, 1051664, 2103328, 4206656, 8413312, 16826624, 33653248, 67306496, 134612992, 269225984, 538451968, 1076903936, 2153807872]
private def syndrome (q : Nat) := syndromeData[q]?.getD 0
private def logicalData : Array Nat := #[2899563, 3427005, 2659706, 4005023, 1445717, 8385, 16770, 35588, 71176, 3021435, 1848566, 1335175, 297317, 594634, 1191316, 550211, 3994861, 1431473, 495881, 991762, 1983524, 1095203, 875053, 1750106, 1662687, 2001877, 4003754, 1448255, 2898558, 1602812, 1892243, 1409357, 2820762, 1449268, 1027, 2899565, 3426993, 2659682, 4002991, 1449781, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def logical (q : Nat) := logicalData[q]?.getD 0
private def rows (r : Nat) : List Nat := rowsData[r]?.getD []
private def baseSyn := syndrome
private def tree0 : Tree := .p 1 [.p 14 [.p 24 [.p 11 [.d [7,25,27,29],.d [0,15,29,37],.p 38 [.d [34,10,22],.d [2,22,27],.d [25,49,27],.d [22,25,29],.d [22,25,29],.d [22,25,29]],.d [1,38,27,35],.p 38 [.d [34,4,20],.d [2,10,49],.d [10,22,4],.d [10,29,47],.d [10,29,4],.d [10,29,4]],.d [38,5,12,21],.d [38,17,18,35]],.p 9 [.d [20,22,25,42],.d [37,5,25,42],.d [37,20,25,42],.d [37,0,20,25],.d [37,8,18,20],.p 37 [.d [13,10,27],.d [14,50,19],.d [10,3,19],.d [10,27,19],.d [10,27,19],.d [2,10,27]],.d [37,15,16,48]],.p 0 [.d [47,13,25,27],.d [4,25,29,37],.p 11 [.d [47,27,7],.d [27,13,15],.d [1,27,2],.d [4,20,10],.d [27,5,13],.d [13,15,18]],.d [27,35,38,13],.d [9,27,38,42],.d [1,27,38,13],.d [27,38,42,13]],.p 17 [.d [28,4,23,25],.d [23,25,33,45],.p 13 [.d [41,2,23],.d [9,23,40],.d [4,37,3],.d [37,48,23],.d [14,48,2],.d [20,23,37]],.d [6,21,23,44],.d [1,7,8,25],.p 10 [.d [16,26,34],.d [6,23,38],.d [14,33,38],.d [21,23,33],.d [1,0,25],.d [9,23,38],.d [4,11,20]],.d [11,18,23,37]],.p 18 [.p 33 [.d [9,22,27],.d [20,37,34],.d [37,48,5],.d [37,48,5],.d [37,42,5],.d [27,34,39]],.d [29,27,46,48],.d [14,29,3,34],.p 29 [.d [42,16,34],.d [2,6,27],.d [42,28,45],.d [42,22,38],.d [42,22,38],.d [42,13,20]],.d [9,29,8,27],.d [11,17,29,37],.p 27 [.d [3,28,31],.d [0,28,12],.d [23,28,42],.d [12,20,28],.d [12,29,34],.d [28,33,12]]],.p 25 [.p 12 [.d [35,8,27],.d [1,39,16],.d [23,48,31],.d [27,47,2],.d [11,48,5],.d [13,27,6],.d [18,28,48]],.d [40,30,31,48],.d [38,40,21,42],.d [35,38,40,19],.d [38,40,30,42],.d [9,31,40,48]],.d [14,25,8,27,29]],.p 10 [.p 38 [.d [2,23,34,48],.d [25,0,11,29],.p 25 [.d [12,24,36],.d [10,21,23],.d [48,18,23],.d [24,34,48],.d [24,34,48],.d [15,34,48]],.d [37,25,29,47],.p 25 [.d [29,12,24],.d [10,48,29],.d [29,32,50],.d [24,29,34],.d [24,29,34],.d [15,29,32]],.p 25 [.d [29,48,24],.d [10,29,21],.d [48,29,50],.d [48,24,29],.d [48,24,29],.d [48,15,29]]],.p 6 [.d [34,19,30,48],.d [42,2,24,50],.d [29,17,21,46],.d [29,24,41,46],.d [29,48,15,46],.d [29,48,50,24],.d [29,48,50,24]],.p 21 [.p 8 [.d [4,24,29],.d [48,12,24],.d [23,46,19],.d [24,29,32],.d [1,50,7],.d [50,2,18],.d [14,50,29]],.p 34 [.d [6,19,24],.d [7,11,29],.d [25,18,50],.d [24,27,29],.d [24,29,49],.d [24,29,41]],.p 6 [.d [34,17,19],.d [42,2,24],.d [48,29,17],.d [29,15,17],.d [29,50,7],.d [29,50,17]],.d [37,27,24,29],.p 5 [.d [33,11,12],.d [1,28,41],.d [29,32,9],.d [29,11,12],.d [29,46,12],.d [14,29,49],.p 6 [.d [34,29],.d [42,2],.d [29,48],.d [29,0],.d [29,11]]],.d [14,20,30,50],.p 15 [.d [30,2,22],.d [28,31,39],.d [38,11,0],.d [42,4,19],.d [6,5,24],.d [14,8,22],.d [25,50,16]]],.d [1,25,48,0,29],.p 25 [.d [48,9,19,40],.d [38,2,19,24],.d [34,48,9,29],.d [24,48,26,29],.d [19,24,48,50],.d [19,24,48,16]],.d [25,48,11,29,50],.d [25,48,17,29,50]],.p 37 [.p 3 [.d [27,9,22,41],.d [50,18,26,39],.d [7,9,29,41],.d [38,9,33,41],.d [2,12,24,41],.d [4,9,22,33],.p 10 [.d [38,18,23],.p 48 [.d [33,44],.d [12,8],.d [10,6],.d [38,39],.d [25,47],.d [6,25]],.d [33,19,21],.d [1,48,25],.d [48,4,25],.d [48,16,26]]],.p 3 [.d [27,13,16,31],.d [50,13,18,39],.d [26,7,24,29],.d [26,38,13,18],.d [26,12,24,29],.p 26 [.d [2,30,4],.d [22,4,24],.d [4,18,35],.d [27,25,20],.d [25,33,42],.d [10,16,17]],.p 9 [.d [10,13,5],.d [10,18,36],.d [13,10,47],.d [13,50,10],.d [13,10,8],.d [13,10,18]]],.d [27,41,21,24,29],.p 41 [.d [3,17,25,29],.d [1,28,30,5],.p 30 [.d [26,2,15],.d [3,6,18],.d [7,24,29],.d [3,18,23],.d [3,29,32],.d [14,3,21]],.p 25 [.d [30,50,18],.d [30,36,38],.d [10,21,40],.d [30,36,48],.d [18,24,26],.d [9,30,48]],.d [25,30,42,0],.p 25 [.d [30,12,46],.d [30,36,38],.d [48,10,21],.d [30,36,46],.d [18,24,26],.d [9,30,16]]],.p 38 [.d [10,41,18,23],.d [41,2,24,49],.d [25,0,3,11],.d [22,25,28,3],.p 25 [.d [29,41,3],.d [10,48,21],.d [29,34,3],.d [18,24,26],.d [18,24,3],.d [41,9,15]],.p 25 [.d [29,41,12],.d [10,21,29],.d [48,29,34],.d [48,18,24],.d [48,18,24],.d [41,9,15]]],.d [41,2,24,43,44]],.p 37 [.p 4 [.d [5,17,22,25],.d [27,0,5,22],.d [5,8,22,25],.d [42,5,19,22],.d [5,22,24,48],.d [3,5,13,25],.d [10,5,22,24]],.d [41,4,24,26,29],.p 27 [.d [3,5,24,49],.p 0 [.d [5,23,25],.d [38,5,24],.d [13,5,25],.d [41,24,42],.d [9,28,50],.d [1,10,24],.d [16,24,28]],.d [4,50,12,23],.d [4,26,5,24],.d [4,33,21,43],.p 4 [.d [18,11,32],.d [17,18,11],.d [17,18,11],.d [17,18,11],.d [3,13,18],.d [10,18,20]]],.p 4 [.d [28,17,25,46],.d [27,0,5,25],.d [5,8,25,30],.d [42,5,19,24],.d [5,24,36,48],.d [3,13,46,25],.d [10,5,24,36]],.p 38 [.d [10,5,23,31],.d [2,4,5,24],.d [25,49,0,5],.d [22,25,28,47],.d [25,29,49,4],.d [3,25,29,49]],.p 2 [.d [26,30,4,5],.d [38,4,5,24],.d [25,42,5,44],.d [13,25,5,17],.d [1,25,29,46],.d [3,25,29,47],.d [9,18,4,43]]],.p 37 [.p 7 [.p 9 [.d [5,13,23],.d [49,20,23],.d [13,23,25],.d [13,50,25],.d [13,18,8],.d [3,10,24],.d [13,15,16]],.d [3,22,24,43],.d [9,11,23,48],.d [18,13,23,45],.p 22 [.d [35,49,23],.d [11,42,9],.d [49,42,16],.d [49,23,42],.d [49,23,42],.d [49,23,31]],.p 22 [.d [35,50,13],.d [49,11,48],.d [48,0,29],.d [16,23,48],.d [16,23,48],.d [6,13,16]],.d [1,22,48,9]],.p 41 [.p 7 [.d [17,20,25],.d [3,17,25],.d [30,11,25],.d [18,22,30],.d [30,42,45],.d [30,45,48],.d [1,30,48]],.d [1,5,23,25],.p 7 [.d [20,23,35],.d [3,30,32],.d [31,11,23],.d [18,22,45],.d [31,49,23],.d [31,48,0],.d [1,17,31]],.d [25,50,7,29],.p 25 [.d [40,42,12],.d [38,42,24],.d [10,42,21],.d [18,34,48],.p 24 [.d [35,42],.d [9,42],.d [13,28],.d [0,17],.d [40,23],.d [14,0]],.d [9,26,35]],.p 25 [.d [40,6,23],.d [38,49,2],.d [48,10,21],.d [18,34,26],.p 24 [.d [6,11],.d [35,9],.d [13,35],.d [35,17],.d [35,40],.d [14,35]],.d [9,26,6]]],.p 13 [.d [9,27,49,28],.d [27,2,7,21],.d [27,7,21,29],.d [3,4,24,21],.d [22,24,27,48],.d [24,27,28,48]],.p 13 [.p 9 [.d [5,49,23],.d [49,20,23],.d [24,49,29],.d [18,49,23],.d [3,10,24],.d [24,49,16]],.d [36,2,7,24],.d [28,36,7,46],.d [3,4,24,36],.d [22,24,36,48],.d [24,36,48,19]],.p 13 [.d [9,36,38,7],.p 38 [.d [10,2,7],.d [49,23,31],.d [2,23,25],.d [2,22,25],.d [2,23,25],.d [2,23,25]],.p 28 [.d [4,17,38],.p 38 [.d [10,7],.d [49,2],.d [23,25],.d [28,0],.d [0,15],.d [0,3]],.d [1,41,5],.d [22,0,25],.d [38,29,7],.d [38,18,12]],.d [3,4,24,29],.p 22 [.d [24,38,46],.d [18,38,6],.d [49,24,26],.d [7,24,38],.d [28,7,23],.d [38,7,21]],.d [24,38,7,19]],.d [13,7,23,25,44]],.p 37 [.p 8 [.p 9 [.d [5,22,25],.d [13,32,49],.d [24,32,36],.d [32,36,50],.d [8,18,32],.d [3,10,32],.d [32,36,21]],.d [4,9,22,33],.p 9 [.d [5,32,35],.d [13,36,49],.d [24,12,15],.d [44,50,0],.d [8,18,2],.d [3,10,15],.p 12 [.d [25,36],.d [1,22],.d [50,16],.d [3,2],.d [5,21],.d [13,16],.d [18,16]]],.d [23,48,9,46],.d [48,50,29,43],.d [1,7,9,17],.p 18 [.d [5,48,2],.d [29,31,33],.d [7,29,33],.d [24,22,48],.d [17,22,25],.d [12,19,33]]],.p 13 [.d [9,41,49,29],.p 41 [.d [2,40,45],.d [1,5,25],.d [17,2,31],.d [17,25,50],.d [17,25,42],.d [17,25,29]],.d [24,41,8,15],.d [3,4,41,29],.p 22 [.d [41,8,15],.d [7,18,41],.d [49,41,11],.d [23,26,41],.d [26,28,38],.d [26,29,41]],.d [41,8,15,20]],.p 27 [.d [3,8,15,29],.d [4,0,21,29],.p 23 [.d [10,38,50],.d [0,8,25],.d [50,12,29],.d [8,16,22],.d [24,8,33],.p 8 [.d [32,36],.d [4,21],.d [21,50],.d [12,48],.d [1,50],.d [50,12]]],.d [26,8,20,28],.d [33,8,15,34],.d [18,11,17,48]],.p 8 [.d [21,29,32,46],.d [4,36,30,44],.p 36 [.d [15,29,46],.d [12,25,0],.d [13,9,49],.d [27,25,20],.d [12,25,30],.d [1,25,29]],.p 23 [.d [10,36,38],.d [48,0,19],.d [27,12,48],.d [36,22,32],.d [24,36,33],.d [36,48,15]],.d [36,46,48,15],.d [1,7,15,17],.d [9,18,48,2]],.p 38 [.d [10,23,15,34],.p 49 [.d [21,34,2],.d [13,9,36],.d [22,26,8],.d [33,2,31],.p 7 [.d [42,8],.d [3,30],.d [34,11],.d [22,18],.d [31,47],.d [1,31]],.d [48,50,2]],.d [25,0,8,11],.p 15 [.d [2,22,25],.d [22,25,8],.d [28,22,25],.d [28,22,25],.d [28,9,22],.d [25,28,8]],.d [15,29,8,47],.d [3,15,29,8]],.p 2 [.p 26 [.d [3,50,25],.d [22,30,49],.p 30 [.d [6,8],.d [41,19],.d [3,7],.d [19,39],.d [24,19],.p 14 []],.d [27,25,30],.d [25,30,33],.d [10,30,8]],.p 38 [.d [10,15,23],.d [49,0,29],.d [15,49,44],.d [15,29,49],.d [15,3,29]],.p 15 [.d [25,28,42],.d [38,25,42],.d [4,25,43],.d [42,5,25],.d [42,6,9],.d [25,42,6]],.d [13,15,8,40],.d [1,15,29,46],.d [3,15,29,47],.d [9,18,43,48]]],.p 24 [.p 37 [.d [9,11,29,48],.d [13,41,11,39],.d [27,25,28,30],.p 21 [.d [8,11,25],.d [36,11,39],.d [36,6,11],.d [10,36,39],.d [5,25,48],.d [11,25,48]],.d [21,30,38,20],.p 21 [.d [8,30,36],.d [30,49,20],.d [30,11,25],.d [10,30,44],.d [5,25,30],.d [11,25,30]]],.p 37 [.p 21 [.d [8,22,25],.d [49,29,34],.d [6,17,25],.d [10,22,30],.d [37,25,27],.d [5,11,25],.d [15,48,29]],.d [9,41,21,26],.d [9,27,28,30],.d [9,21,29,46],.d [9,21,30,38],.d [9,21,30,47]],.p 13 [.p 20 [.d [7,35,21],.d [41,21,26],.d [5,48,0],.d [27,41,29],.d [4,10,11],.d [13,26,41]],.d [37,20,49,0],.d [37,20,0,17],.d [37,3,4,25],.d [37,20,0,12],.d [37,48,0,19]],.d [20,23,37,17,25],.p 18 [.p 5 [.d [1,20,28],.d [9,20,21],.d [33,16,21],.d [20,37,34],.d [20,15,37],.d [20,37,12]],.d [20,37,42,34],.p 7 [.d [29,31,34],.d [20,3,37],.d [20,30,47],.d [20,42,30],.d [20,0,30],.d [1,20,8]],.d [8,9,20,2],.d [11,17,27,29],.d [20,28,12,30]],.p 20 [.d [7,25,37,29],.p 25 [.d [31,33,12],.d [31,33,2],.d [48,10,31],.d [35,21,33],.d [21,33,41],.d [31,9,40]],.p 5 [.d [18,33,25],.d [1,25,28],.d [9,29,31],.d [25,29,37],.d [15,29,37],.d [11,25,29]],.p 25 [.d [27,48,26],.d [27,36,38],.d [10,27,36],.d [35,21,40],.d [48,21,26],.d [31,48,9]],.d [4,10,11,37],.p 13 [.p 25 [.d [26,31],.d [26,31],.d [10,31],.d [35,21],.d [26,48],.d [26,31]],.p 37 [.d [33,25],.d [9,27],.d [9,30],.d [9,36],.d [9,31]],.d [37,17,25],.d [4,37,3],.d [37,48,40]]]]],.p 5 [.p 14 [.p 18 [.p 25 [.d [12,31,33],.d [2,27,41],.d [38,21,33],.d [18,24,38],.d [38,19,26],.d [38,27,46],.d [31,41,9]],.d [14,42,3,25],.d [41,7,22,27],.d [24,41,27,38],.d [25,42,8,27],.d [25,42,11,17],.p 25 [.d [27,41,19],.d [2,27,41],.d [12,38,41],.d [12,38,41],.d [12,19,31],.d [41,9,12]]],.p 37 [.p 9 [.d [5,10,18],.d [10,13,18],.d [24,10,22],.d [0,18,44],.d [50,2,10],.p 18 [.d [42,50],.d [14,50],.d [3,41],.d [24,3],.d [3,22],.d [3,22]],.d [10,18,50]],.d [33,13,18,50],.p 27 [.d [33,41,16],.d [33,41,4],.d [33,41,12],.d [26,41,20],.d [41,10,43],.d [33,41,11]],.d [28,33,41,36],.p 28 [.d [33,38,41],.d [33,38,41],.d [13,24,38],.d [29,22,33],.d [38,33,41],.d [38,33,41]],.d [28,33,41,2]],.p 3 [.p 27 [.d [0,4,25],.d [50,12,23],.d [16,28,31],.d [37,16,21],.d [28,16,31],.d [18,33,11]],.d [50,25,28,33],.d [7,25,28,30],.p 38 [.d [10,23,28],.d [2,28,33],.d [25,0,11],.d [29,25,22],.d [37,25,45],.d [25,28,33]],.d [2,12,33,47],.p 48 [.d [44,13,25],.d [12,33,4],.d [10,13,21],.d [38,33,4],.d [41,33,47],.d [7,25,33]],.p 10 [.d [38,9,19],.d [6,9,28],.d [48,9,19],.d [1,25,33],.d [4,25,33],.d [16,26,17]]],.d [5,18,41,4,33],.p 18 [.d [41,7,23,28],.p 41 [.d [37,23,25],.d [13,23,25],.d [13,31,45],.d [13,25,45],.d [42,13,25],.d [13,25,45]],.p 7 [.p 24 [.d [31,11],.d [31,35],.d [20,31],.d [13,28],.d [13,23],.d [14,31]],.d [3,24,41],.p 24 [.d [35,13],.d [11,41],.d [11,41],.d [11,13],.d [31,11],.d [14,11]],.d [42,24,34],.d [24,34,16],.d [1,24,34]],.d [7,25,13,23],.d [7,25,27,13],.d [7,25,13,23]],.p 18 [.d [24,41,8,15],.d [7,24,41,15],.d [41,8,15,33],.p 24 [.d [25,11,28],.d [25,20,28],.d [9,41,2],.d [9,23,28],.d [9,28,31]],.d [24,8,25,27],.p 24 [.d [8,11,25],.d [8,9,41],.d [28,8,13],.p 8 [.d [17,23],.d [4,23],.d [17,23],.d [12,17],.d [23,17],.d [1,7]],.d [8,25,33]]],.p 18 [.d [41,20,21,46],.d [7,41,21,33],.p 24 [.d [41,11,28],.d [41,9,21],.d [13,0,21],.d [20,23,28],.d [20,28,41]],.d [8,25,20,28],.d [25,27,11,17],.p 25 [.d [41,19,21],.d [2,38,41],.d [10,12,41],.d [12,41,20],.d [12,19,31],.d [41,9,12]]]],.p 29 [.d [9,14,28,40,45],.d [2,6,14,28,45],.p 9 [.d [33,37,25,45],.p 22 [.d [13,25,45],.d [18,7,32],.d [45,11,13],.d [16,45,13],.d [6,32,45],.d [13,32,45]],.d [22,24,20,38],.d [22,44,0,14],.p 2 [.d [18,8,26],.d [18,49,32],.d [13,18,38],.d [37,44,18],.d [1,18,38],.d [18,38,8]],.d [22,3,10,19],.p 16 [.d [3,22,27],.d [1,22,14],.d [5,20,22],.p 14 [.d [27,42],.d [37,10],.d [3,18],.d [5,38],.d [13,38],.d [24,8],.d [20,15]],.d [22,0,32],.d [22,10,32]]],.p 28 [.p 4 [.d [40,0,14],.d [44,8,25],.d [42,9,17],.d [9,14,17],.d [39,45,9],.d [5,39,45],.d [14,39,45]],.d [32,9,14,45],.d [24,32,0,13],.d [32,37,27,45],.d [32,44,14,34],.d [18,32,12,30]],.p 28 [.d [4,9,17,35],.d [32,9,14,35],.d [24,32,0,13],.d [32,37,27,35],.d [32,44,14,34],.p 18 [.d [32,35,9],.d [32,35,3],.d [45,14,22],.d [24,32,34],.d [2,14,32],.d [9,14,17]]],.p 28 [.p 45 [.d [30,4,9],.d [17,41,4],.d [17,22,41],.d [17,38,41],.d [17,39,41],.d [1,4,41]],.d [32,45,9,14],.p 24 [.d [39,35,9],.d [32,45,14],.d [9,17,20],.d [9,20,32],.d [9,20,32],.d [9,20,32]],.d [13,32,45,20],.d [13,32,35,44],.d [13,18,32,20]]],.p 29 [.p 14 [.d [20,25,28,42],.p 37 [.d [9,33,22],.d [10,13,43],.d [27,41,10],.d [28,41,10],.d [28,41,10],.d [28,41,2]],.d [18,3,20,40],.d [5,41,4,43],.d [41,7,23,28],.d [24,41,8,15],.p 41 [.d [37,13,25],.d [45,17,25],.d [30,32,44],.d [25,30,50],.d [25,30,42],.d [25,30,28]]],.p 16 [.d [2,6,14,28],.d [1,6,14,25],.d [32,2,6,14],.p 0 [.d [23,2,20],.d [27,40,4],.d [2,7,28],.d [24,2,7],.d [28,2,7],.d [9,28,41],.d [1,28,41]],.d [6,9,14,28],.d [6,25,14,28]],.p 16 [.d [3,20,22,25],.d [1,12,14,39],.p 32 [.d [28,4,17],.d [8,20,25],.d [14,19,47],.d [31,43,14],.d [25,33,41],.d [25,39,41]],.d [6,0,7,25],.p 9 [.d [33,37,15],.d [22,14,36],.d [22,24,38],.d [22,0,20],.d [22,2,20],.d [22,3,20]],.d [22,25,14,17]],.p 16 [.d [28,3,20,23],.d [1,28,14,25],.d [22,28,14,25],.d [6,23,28,20],.d [9,23,28,30],.d [23,25,28,20]],.d [16,28,45,14,36],.p 16 [.p 28 [.d [32,3,17],.d [39,13,15],.d [24,43,0],.d [13,43,21],.d [13,27,35],.d [13,18,43]],.d [1,28,14,25],.d [22,23,28,25],.d [6,28,7,25],.p 9 [.d [22,28,33],.d [28,36,14],.d [20,13,15],.d [0,44,14],.d [2,18,8],.d [3,28,10]],.p 25 [.d [12,36,40],.d [2,28,38],.d [28,48,14],.d [10,18,24],.d [10,28,41],.d [32,10,31]]]],.p 29 [.d [16,14,28,46,47],.p 40 [.d [2,6,14,28],.d [25,0,4,27],.d [25,6,14,28],.d [2,24,6,31],.d [2,33,14,28],.d [2,6,14,28]],.p 40 [.p 12 [.d [48,8,22],.d [1,16,14],.d [14,22,36],.d [2,3,22],.d [5,47,21],.d [6,13,38],.d [28,18,47]],.d [25,0,4,22],.p 2 [.d [25,13,17],.d [13,17,46],.d [25,37,43],.d [1,25,38],.d [25,12,38],.d [25,38,46]],.d [24,22,30,38],.d [25,33,14,39],.d [25,14,22,47]],.d [28,40,14,46,47],.d [28,40,45,14,47],.p 20 [.d [28,40,7,46],.d [28,33,48,14],.d [9,24,41,46],.d [28,36,14,26],.d [28,40,47,10],.d [28,30,47,25]]],.p 29 [.p 16 [.p 40 [.d [3,27,31],.d [25,0,3],.d [4,25,27],.d [4,24,27],.d [4,25,27],.d [4,25,27]],.p 1 [.d [40,43,42],.d [40,45,10],.d [40,46,11],.d [40,7,8]],.d [32,40,22,23],.d [40,6,7,28],.p 9 [.d [22,33,37],.d [40,15,44],.d [20,24,47],.p 0 [.d [47,23],.d [27,49],.d [40,4],.d [24,4],.d [40,4],.d [1,40]],.d [18,40,44],.d [3,40,10]],.p 25 [.d [12,4,26],.d [40,10,26],.d [40,48,21],.d [40,10,18],.d [40,10,28],.d [32,40,10]]],.p 2 [.p 4 [.d [32,6,49],.d [40,28,6],.d [28,6,8],.d [28,6,25],.d [15,42,45],.d [15,42,3],.d [15,20,42]],.p 4 [.p 32 [.d [6,8],.d [43,47],.d [16,22],.d [25,6],.d [26,33],.d [41,39]],.d [40,28,6],.d [28,6,8],.d [15,19,41],.d [28,42,45],.d [28,42,3],.d [20,28,42]],.d [40,6,28,42],.d [25,37,43,44],.d [1,25,46,49],.d [25,47,49,3],.d [9,18,4,6]],.p 4 [.d [28,32,17,49],.d [40,0,22,27],.d [44,8,22,25],.p 42 [.d [14,27,19],.d [18,31,46],.d [32,33,15],.d [0,19,22],.d [1,38,41],.d [38,41,7]],.d [45,46,25,39],.p 48 [.d [44,20,33],.d [8,3,13],.d [3,13,21],.d [32,39,13],.d [6,25,47],.d [42,25,3]],.d [20,10,11,41]],.p 28 [.p 32 [.d [8,21,36],.d [43,47,17],.d [16,22,30],.d [23,30,39],.d [23,25,41],.d [23,25,41]],.d [4,43,23,25],.d [4,24,41,49],.d [4,37,21,23],.d [4,23,25,30],.d [4,18,12,30]],.p 28 [.p 32 [.d [45,8,25],.d [36,45,19],.d [16,22,23],.d [36,45,31],.d [25,33,41],.d [25,39,41]],.p 4 [.d [40,43,45],.d [39,43,15],.d [39,42,19],.d [15,43,46],.d [39,45,15],.d [39,45,15]],.d [4,24,36,41],.d [4,37,21,35],.p 4 [.d [40,0,27],.d [45,8,25],.d [44,15,42],.d [39,44,46],.d [44,13,25],.d [44,10,11]],.d [4,18,35,36]],.p 20 [.p 28 [.d [32,35,7],.d [4,35,43],.d [4,24,7],.d [4,35,37],.d [4,7,25],.d [35,4,18]],.p 28 [.d [32,44,13],.d [4,33,25],.d [4,24,41],.d [4,33,21],.d [35,4,33],.d [44,13,18]],.d [9,24,47,4],.p 28 [.d [32,13,27],.d [4,36,26],.d [24,4,36],.d [4,36,26],.d [35,44,13],.d [4,18,36]],.d [28,10,11,41],.d [14,4,30,21]]],.p 14 [.p 29 [.d [16,40,28,42],.p 2 [.d [25,27,30],.d [15,49,27],.d [40,15,13],.d [15,37,44],.d [1,15,46],.d [15,47,3],.d [9,18,38]],.d [6,42,25,27],.d [6,28,38,42],.d [6,28,38,42],.d [6,20,28,38]],.p 29 [.p 16 [.d [27,3,6],.d [1,37,40],.d [32,37,40],.d [37,40,7],.d [6,9,40],.d [6,15,25]],.p 37 [.d [9,33,22],.d [42,2,10],.d [27,41,2],.d [28,41,46],.d [28,41,2],.d [28,41,10]],.p 6 [.d [37,10,15],.d [33,38,46],.d [10,37,15],.d [10,37,15],.d [16,37,0],.d [10,37,12]],.d [6,28,23,25],.d [6,28,45,25],.d [6,20,28,25]],.p 18 [.d [29,46,3,15],.d [29,50,7,15],.p 24 [.d [29,50,11],.d [9,20,47],.d [29,50,15],.d [28,33,50],.d [28,31,40],.d [14,28,50]],.p 9 [.d [37,22,25],.d [25,29,50],.d [24,20,25],.d [25,29,0],.d [50,10,29],.d [50,16,2]],.d [25,27,29,11],.p 25 [.d [29,50,15],.d [2,38,49],.d [10,12,29],.d [12,29,15],.d [41,12,19],.d [9,12,29]]],.p 29 [.p 16 [.d [3,27,41],.d [1,40,6],.d [32,40,6],.d [23,40,15],.d [6,7,9],.d [6,7,15]],.d [41,2,7,23],.p 6 [.d [38,41,7],.d [10,33,41],.d [38,41,7],.d [38,50,7],.d [16,41,38],.d [41,7,38]],.d [6,28,50,25],.d [6,23,28,45],.d [6,20,23,28]],.p 24 [.d [29,41,8,11],.d [9,20,41,28],.p 13 [.d [37,29,50],.d [9,41,29],.d [41,29,8],.d [41,3,4],.d [41,29,8],.d [20,41,8]],.d [23,28,33,41],.p 18 [.d [28,41,46],.d [7,28,41],.d [9,28,41],.d [8,11,27],.d [8,29,41]],.d [25,28,50,6]],.p 15 [.d [20,41,2,21],.d [20,30,50,21],.d [20,28,30,50],.d [4,29,41,21],.d [9,16,28,30],.d [20,25,28,30]]],.p 14 [.d [29,11,12,21,41],.p 29 [.d [16,37,40,11],.d [6,37,42,50],.p 37 [.d [9,33,38],.p 22 [.d [38,46],.d [50,18],.d [50,38],.d [16,50],.d [6,50],.d [50,11]],.d [28,22,27],.d [21,38,41],.d [21,41,11],.d [38,21,41]],.d [28,50,10,30],.d [28,45,50,11],.d [20,28,50,25]],.p 18 [.d [29,46,3,21],.d [29,3,11,21],.d [24,29,3,21],.d [9,29,8,11],.d [25,27,29,17],.d [11,25,29,3]],.d [29,41,7,12,21],.d [15,24,29,41,8],.p 20 [.d [7,29,41,12],.d [29,33,41,11],.d [24,9,29,41],.p 27 [.d [3,16,31],.d [4,29,41],.d [50,23,11],.d [21,37,12],.d [33,12,29],.d [18,29,41]],.d [4,10,29,41],.p 11 [.d [24,35,39],.d [7,47,13],.d [15,13,38],.p 13 [.d [37,49],.d [9,26],.d [26,41],.d [24,26],.d [4,26],.d [26,41]],.d [1,13,46],.d [18,27,13]]]]],.p 12 [.p 14 [.p 16 [.p 3 [.d [26,29,31],.d [39,7,36],.d [14,39,41],.d [39,31,36],.d [12,38,36],.d [38,4,13],.d [38,9,19]],.p 27 [.d [40,0,4],.d [12,23,42],.d [20,26,38],.p 28 [.d [4,36],.d [36,15],.d [0,24],.d [29,37],.d [36,38],.d [12,36]],.d [36,33,34],.d [36,11,17]],.d [5,27,38,42],.p 27 [.d [29,0,4],.d [12,40,29],.d [40,20,23],.d [40,23,28],.d [40,23,43],.d [40,23,11]],.p 27 [.d [29,4,7],.d [12,40,0],.d [40,0,20],.d [40,0,29],.d [40,0,29],.d [40,0,29]],.d [25,27,29,9],.p 27 [.d [0,29,4],.d [12,40,23],.d [40,20,38],.d [40,26,28],.d [40,26,29],.d [40,26,29]]],.p 37 [.p 9 [.d [5,10,22],.d [10,13,39],.d [24,36,10],.d [36,10,22],.d [36,50,2],.d [36,50,16],.d [25,36,50]],.d [41,10,13,39],.p 27 [.d [28,3,21],.d [16,28,21],.d [12,16,36],.d [16,28,50],.d [16,28,33],.d [16,28,36]],.p 10 [.d [38,16,30],.p 33 [.d [5,18],.d [29,48],.d [23,24],.d [26,29],.d [27,29],.d [29,49]],.d [25,21,46],.d [1,0,29],.d [9,46,3],.d [46,16,30],.d [26,46,17]],.d [36,38,16,50],.d [36,2,10,39]],.p 41 [.d [37,3,18,40],.p 3 [.d [27,29,31],.d [16,50,18],.d [16,39,18],.d [16,30,38],.d [12,16,30],.d [13,16,30],.d [10,30,9]],.d [25,3,29,32],.d [50,16,18,36],.d [40,42,3,35],.d [40,48,6,18]],.p 5 [.d [18,4,16,33],.p 29 [.p 4 [.d [28,9],.d [40,27],.d [32,9],.d [32,44],.d [32,44],.d [3,32],.d [10,32]],.d [16,40,42],.d [16,28,38],.d [16,40,36],.p 16 [.d [3,27],.d [5,39],.d [22,23],.d [6,32],.d [25,39],.d [9,32]],.d [16,36,39]],.p 29 [.d [16,4,36],.d [40,42,6],.d [28,38,40],.d [40,20,23],.p 39 [.d [24,45],.d [28,40],.d [3,35],.d [38,32],.d [33,35],.d [40,35]],.d [36,39,19]],.p 16 [.d [3,27,29],.d [40,36,44],.d [29,32,46],.d [29,0,7],.d [25,29,9],.d [29,10,17]],.d [16,50,4,36],.d [12,16,4,21]],.p 7 [.p 13 [.d [37,41,16],.d [49,9,23],.d [36,2,16],.d [24,28,36],.d [3,4,36],.d [12,36,40],.d [36,40,19]],.d [3,23,40,43],.d [11,13,16,34],.d [18,13,16,39],.d [42,48,49,16],.p 0 [.d [47,13,39],.d [4,23,36],.d [11,23,36],.d [23,28,36],.d [41,42,23],.d [13,23,44],.d [1,10,13]],.d [1,16,8,13]],.p 24 [.p 8 [.d [11,16,35],.d [4,36,16],.d [12,36,48],.d [23,35,11],.d [35,49,15],.d [1,7,15],.d [18,35,2]],.d [39,8,16,47],.d [13,28,0,8],.d [23,15,17,33],.d [25,18,39,34],.p 39 [.d [28,8,16],.d [3,15,8],.p 23 [.d [10,15],.d [0,47],.d [15,36],.d [12,50],.d [8,15]],.d [15,29,48],.d [40,15,33],.d [4,29,30]]],.p 16 [.d [3,27,29,31],.p 20 [.d [7,31,35],.d [48,30,33],.d [16,5,44],.d [24,44,36],.d [27,44,26],.d [4,10,36],.d [29,13,44]],.p 5 [.d [18,40,21],.d [29,40,9],.d [29,21,43],.d [29,40,15],.d [12,29,40]],.d [20,23,40,21],.d [7,29,40,21],.d [25,15,20,40],.d [10,29,40,26]]],.p 25 [.d [48,2,14,16,35],.p 8 [.p 36 [.d [0,14,29],.d [49,9,13],.d [10,27,29],.p 10 [.d [23,38],.d [6,14],.d [37,16],.d [1,0],.d [9,14],.d [14,45],.d [14,26]],.d [29,35,37],.d [1,29,35]],.d [21,4,16,35],.p 21 [.d [49,10,29],.d [44,6,14],.d [28,37,16],.d [12,5,10],.p 10 [.d [34,38],.d [6,23],.d [14,37],.d [1,23],.d [23,46],.d [4,11],.d [17,19]],.d [14,31,19]],.d [21,10,29,43],.d [1,21,7,29],.d [2,21,9,18],.d [21,24,10,29]],.d [48,24,16,18,34],.p 48 [.p 8 [.d [21,36,16],.d [4,16,33],.d [44,14,26],.d [19,44,49],.d [1,19,44],.d [2,18,9],.d [24,19,44]],.p 38 [.d [10,34,8],.d [8,16,42],.d [14,0,11],.d [14,28,16],.d [14,29,26],.d [14,29,26]],.d [39,41,6,8],.p 39 [.d [24,35,49],.d [28,49,7],.d [49,3,29],.d [26,7,19],.d [26,29,7],.d [49,29,7]],.d [39,8,13,16]],.p 48 [.d [35,8,16,33],.d [35,38,8,16],.d [32,35,6,14],.d [41,32,39,7],.d [41,32,39,31]],.p 48 [.p 35 [.d [31,7,9],.d [24,11,29],.d [20,39,8],.d [20,28,34],.d [20,39,44],.d [41,20,39]],.p 32 [.d [28,4,9],.d [21,35,38],.d [8,35,38],.d [5,8,35],.d [16,8,35],.d [8,26,33]],.d [41,39,6,8],.p 35 [.d [20,31,39],.d [24,7,49],.d [39,7,9],.d [39,7,44],.d [39,7,36],.d [41,39,7]],.d [35,3,4,13]]],.p 25 [.p 2 [.p 14 [.d [15,23,26],.d [27,38,30],.d [27,38,41],.d [5,27,38],.d [27,38,49],.d [8,24,27],.d [15,23,27]],.p 6 [.d [30,16,19],.d [10,27,39],.d [14,16,39],.d [48,41,16],.d [5,15,23],.d [50,7,27],.d [12,16,50]],.p 29 [.d [5,13,17],.d [13,17,38],.d [40,16,28],.d [40,16,38],.d [40,16,35],.d [40,16,38]],.p 29 [.d [5,37,18],.d [40,37,23],.d [16,28,14],.d [16,30,38],.d [16,35,36],.d [13,16,38]],.d [1,29,11,14],.d [12,29,3,47],.d [8,29,9,27]],.p 48 [.p 10 [.d [38,16,21],.d [23,6,20],.d [23,37,20],.d [1,14,33],.d [14,33,50],.d [14,33,50],.d [14,33,50]],.d [38,16,21,50],.d [39,41,6,27],.d [39,7,10,21],.d [39,10,13,21]],.p 24 [.d [35,11,14,16],.d [39,9,14,34],.p 28 [.d [39,0,13],.d [0,13,18],.d [39,21,37],.d [39,27,13],.d [35,39,27],.d [12,39,27]],.d [39,14,16,34],.p 23 [.d [10,38,40],.d [0,34,36],.d [8,34,39],.d [34,39,14],.d [16,34,14],.d [39,13,16]],.d [8,39,16,34]],.p 35 [.d [7,19,26,31],.d [24,11,16,19],.d [39,14,16,19],.d [28,34,14,16],.d [36,39,14,16],.p 29 [.d [5,18,39],.d [39,41,44],.d [2,16,39],.d [28,16,38],.d [16,41,42],.d [39,16,41]]],.p 41 [.p 26 [.d [2,14,16],.d [37,3,23],.d [37,39,13],.d [36,39,50],.d [27,39,50],.d [10,27,32]],.p 14 [.d [38,16,30],.d [37,10,29],.d [41,18,3],.d [5,27,49],.d [13,27,50],.d [24,8,27],.d [21,23,50]],.p 18 [.d [5,3,23],.d [29,3,32],.d [29,31,32],.d [2,8,9],.d [17,29,31],.d [12,19,27]],.d [14,34,40,32],.d [35,14,0,32],.d [48,14,6,31]],.p 9 [.p 37 [.d [41,26,13],.d [10,15,27],.d [14,28,50],.d [14,36,50],.d [14,31,50],.d [2,14,50]],.d [5,32,27,45],.d [36,49,13,15],.d [24,20,47,50],.p 0 [.d [36,47,14],.d [23,40,4],.d [23,27,44],.d [24,13,27],.d [35,41,15],.d [1,10,15],.d [16,15,7]],.d [2,8,18,39],.p 10 [.d [19,38,50],.d [19,33,50],.d [37,19,3],.d [1,50,0],.d [50,14,19],.d [16,50,14]]]],.p 25 [.p 3 [.d [27,29,31,49],.p 16 [.d [40,14,26],.d [5,20,38],.d [23,50,26],.d [29,50,7],.d [25,29,50],.d [29,50,17]],.d [16,39,14,47],.d [16,39,41,18],.d [14,16,39,47],.p 48 [.d [14,16,39],.d [25,14,39],.d [14,16,47],.d [38,39,41],.d [38,39,7]],.d [14,16,39,19]],.p 48 [.d [2,3,20,33],.d [2,38,16,21],.d [2,39,41,10],.d [2,39,47,10],.d [2,39,47,10]],.p 2 [.d [24,3,29,34],.d [24,3,6,42],.d [24,29,3,34],.d [24,29,37,3],.d [1,24,29,3],.d [8,29,3,34]],.p 2 [.d [35,3,15,47],.d [26,35,6,14],.d [26,29,14,47],.d [26,29,14,43],.d [1,26,29,14],.d [8,18,26,35]],.p 2 [.d [26,14,29,31],.p 41 [.d [26,37,6],.d [30,16,42],.d [18,6,32],.d [3,14,34],.d [35,3,14],.d [48,14,16]],.d [29,41,31,32],.d [29,37,3,32],.d [1,29,41,11],.d [8,18,9,39]],.p 2 [.d [26,9,14,29],.p 15 [.d [28,3,6],.d [38,0,11],.d [19,39,14],.d [5,39,42],.d [24,6,8],.d [6,14,31]],.d [15,29,3,17],.d [15,29,37,3],.d [1,15,29,3],.d [8,18,39,47]]],.p 5 [.p 25 [.d [2,14,16,33],.p 48 [.d [10,18,39],.d [33,38,16],.d [33,41,47],.p 33 [.d [37,39],.d [6,39],.d [10,24],.d [10,32],.d [10,27],.d [10,40]],.d [3,33,4]],.p 21 [.d [8,36,11],.d [24,49,16],.d [24,34,16],.d [24,27,37],.d [24,34,16],.d [14,34,16]],.d [18,21,35,16],.d [18,21,16,33],.p 18 [.d [21,9,11],.d [41,3,21],.d [14,9,11],.d [2,8,33],.d [9,14,17],.d [12,9,11]]],.p 25 [.d [2,14,16,39],.d [48,29,9,11],.d [18,21,24,29],.d [21,29,9,11],.d [21,29,41,9],.p 21 [.d [8,29,11],.d [32,29,34],.d [32,29,11],.d [32,27,29],.d [32,29,11],.d [32,14,29]]],.d [25,29,11,14,43],.p 16 [.d [3,25,27,29],.d [25,47,14,39],.d [29,40,25,47],.d [29,40,25,47],.d [29,40,9,11],.d [25,29,40,47]],.p 16 [.d [3,25,27,29],.d [40,25,11,44],.p 29 [.d [2,23,32],.d [23,25,28],.d [22,25,4],.d [23,22,25],.d [23,20,22]],.d [29,25,0,7],.d [29,9,4,21],.p 25 [.d [29,4,21],.d [29,48,11],.d [29,10,18],.d [29,10,21],.d [29,32,10]]],.p 14 [.d [16,50,11,21],.p 16 [.d [27,3,25],.d [40,25,37],.d [29,25,37],.d [29,25,37],.d [29,9,11],.d [25,29,15]],.d [50,16,18,21],.d [50,16,11,13],.d [50,16,24,21],.d [50,15,20,6]]],.p 25 [.p 2 [.d [6,13,22,39],.p 13 [.d [26,37,41],.d [36,9,14],.d [2,40,14],.d [24,28,49],.d [48,3,4],.p 23 [.d [49,10],.d [36,0],.d [8,38],.d [38,49],.d [24,16],.d [29,30]],.d [29,14,19]],.p 6 [.d [29,14,17],.d [29,10,46],.p 21 [.d [8,29],.d [29,34],.d [25,48],.d [27,28],.d [30,49],.d [14,29]],.d [48,17,29],.d [5,15,17],.d [17,29,0]],.d [6,13,22,39],.d [1,6,11,13],.d [6,8,13,18]],.p 48 [.d [21,10,13,39],.d [21,38,13,16],.d [21,39,41,47],.d [6,39,13,22],.d [3,6,4,22]],.p 24 [.d [11,35,6,13],.d [39,47,9,14],.p 28 [.d [39,0,14],.d [0,14,22],.d [21,39,27],.d [39,0,14],.d [35,39,6],.p 12 []],.d [13,39,6,18],.d [13,39,6,18],.d [8,13,39,6]],.p 35 [.d [6,13,22,39],.p 24 [.d [11,6,9],.d [11,28,6],.d [11,13,6],.d [11,13,31],.d [8,11,13]],.p 39 [.d [28,50,16],.p 3 [.d [27,31],.d [7,43],.d [16,18],.d [14,16],.d [48,14],.d [10,13]],.d [50,23,26],.d [48,50,26],.d [50,26,29],.d [50,26,29]],.d [22,34,39,13],.d [22,36,39,6],.d [22,39,41,0]],.p 41 [.p 26 [.d [2,14,16],.d [3,37,6],.d [11,37,49],.d [22,27,36],.d [22,39,6],.d [10,22,39]],.d [13,6,22,39],.d [3,18,6,32],.d [13,34,50,16],.d [35,13,6,32],.d [48,14,47,16]],.p 6 [.d [19,34,14,22],.d [2,14,22,39],.d [10,29,15,46],.d [21,29,9,17],.d [48,41,29,47],.p 5 [.d [18,33,50],.d [29,32,50],.d [16,9,14],.d [29,47,46],.d [29,9,4]],.d [16,15,7,9]]],.p 25 [.d [2,28,14,16,19],.p 48 [.d [21,10,18,39],.d [21,38,16,18],.d [6,28,41,47],.d [21,39,7,10],.d [3,13,21,4]],.p 24 [.d [11,28,14,16],.d [28,47,9,14],.d [13,39,0,34],.p 28 [.d [23,4,33],.d [17,23,15],.d [21,39,27],.d [39,17,22],.d [35,39,17]],.d [28,40,14,19],.p 28 [.d [8,39,16],.d [8,16,34],.d [21,39,27],.d [39,8,15],.d [35,39,8]]],.p 18 [.p 5 [.d [28,9,14],.d [28,14,26],.d [16,28,47],.d [16,28,49],.d [6,14,28]],.d [28,14,16,46],.p 3 [.d [27,29,31],.d [16,28,41],.d [16,28,41],.d [16,28,41],.d [48,13,16],.d [19,10,28]],.p 14 [.d [22,27,42],.d [10,22,7],.d [5,22,4],.d [13,22,39],.d [24,7,22],.d [21,7,29]],.d [2,8,28,9],.d [11,14,28,16]],.p 18 [.d [5,19,28,41],.d [19,28,41,16],.p 3 [.d [19,27,39],.d [31,16,19],.d [31,16,19],.d [31,16,19],.d [48,31,13],.d [31,10,28]],.d [41,14,19,22],.d [2,41,8,28],.d [41,11,14,19]],.p 18 [.d [5,19,28,33],.d [19,28,31,14],.p 41 [.p 3 [.d [16,31],.d [13,37],.d [26,13],.d [26,13],.d [48,26],.d [13,26]],.p 3 [.d [16,31],.d [26,19],.d [19,28],.d [19,28],.d [48,13],.d [10,28]],.d [3,28,40],.d [35,3,42],.d [48,6,28]],.d [14,19,22,39],.p 2 [.d [8,26,28],.d [6,8,28],.p 29 [.d [16,8],.d [22,40],.d [28,40],.d [28,40],.d [28,40]],.d [29,8,37],.d [1,29,11]],.d [9,11,14,28]]]],.p 14 [.p 25 [.p 12 [.d [48,8,27,29],.p 23 [.d [10,29,34],.d [36,38,40],.d [8,38,19],.d [16,38,50],.d [24,38,17],.d [38,30,50],.d [14,29,7]],.p 27 [.d [16,2,31],.d [3,0,2],.d [36,3,40],.d [3,28,37],.p 3 [.d [26,39],.d [43,40],.d [14,40],.d [40,45],.d [48,4],.d [38,40]],.d [3,40,11]],.p 5 [.p 27 [.d [3,16],.d [0,4],.d [36,40],.d [28,37],.d [21,40],.d [21,33]],.d [27,29,9],.d [16,11,21],.d [27,29,47],.d [14,27,29],.d [27,29,50]],.d [27,6,13,22],.p 27 [.d [3,16,28],.d [28,18,19],.d [36,28,40],.d [21,37,40],.d [28,40,18],.d [28,11,40]]],.p 36 [.p 2 [.d [8,21,26],.d [42,6,8],.d [29,8,21],.d [29,37,8],.d [1,29,43],.d [12,29,43],.d [29,43,9]],.d [0,2,23,49],.p 2 [.d [9,13,27],.d [42,6,9],.d [29,9,17],.d [13,9,27],.d [1,13,43],.d [12,29,43],.d [8,13,18]],.p 49 [.d [21,2,34],.d [2,20,22],.d [26,40,20],.d [42,48,7],.d [8,26,20],.d [14,5,26]],.d [27,49,2,35],.d [27,29,49,46]],.p 36 [.p 38 [.d [48,23,34],.d [10,48,15],.d [10,28,48],.d [10,29,48],.d [10,29,8],.d [48,10,29]],.p 21 [.d [38,49,27],.d [38,6,17],.d [28,37,48],.d [12,5,38],.d [14,27,38],.p 27 [.d [16,38],.d [31,48],.d [12,0],.d [36,0],.d [0,23],.d [0,17]]],.d [21,38,9,13],.d [21,38,26,43],.d [21,38,35,43],.d [21,29,48,10]],.d [24,36,38,18,43],.p 36 [.d [21,38,8,26],.d [38,19,26,35],.d [38,49,9,13],.p 38 [.d [10,23,34],.d [0,11,15],.d [28,20,22],.d [29,37,47],.d [48,29,32],.p 29 [.d [5,18],.d [16,40],.d [42,2],.d [23,39],.d [36,44],.d [13,35]]],.d [26,27,38,19],.d [26,27,29,35]],.p 36 [.d [21,38,41,8],.d [32,41,27,29],.d [32,41,49,27],.p 26 [.d [2,32,41],.d [13,32,37],.d [41,32,20],.d [41,49,32],.d [41,38,20],.d [32,41,10]],.p 27 [.d [16,35,38],.d [0,31,32],.d [12,23,31],.d [21,28,37],.d [31,32,34],.d [18,32,35]],.d [27,29,32,41]],.p 16 [.p 31 [.d [35,38,7],.d [42,18,36],.d [36,38,4],.d [24,36,38],.d [36,3,15],.d [38,21,9]],.p 27 [.d [36,38,4],.d [12,40,36],.d [40,26,38],.d [36,40,28],.d [36,40,38],.d [36,40,18]],.p 5 [.d [18,36,38],.d [29,27,32],.d [29,40,9],.d [14,29,9],.d [29,9,27],.d [12,29,9]],.d [27,29,32,15],.d [27,29,7,9],.d [10,26,29,43]]],.p 37 [.p 42 [.p 9 [.d [5,10,22],.d [10,13,18],.d [24,36,10],.d [36,10,18],.d [36,50,2],.d [18,36,50],.d [10,18,36]],.p 2 [.d [6,9,26],.d [38,6,9],.d [25,6,43],.d [37,25,6],.d [1,25,43],.d [12,43,9],.d [18,43,6]],.d [29,4,9,43],.d [29,9,26,43],.d [29,41,0,43],.d [29,48,7,9]],.p 41 [.d [42,10,13,30],.d [14,42,3,25],.d [42,10,13,43],.d [25,42,13,43],.p 25 [.d [12,40,10],.d [36,38,50],.d [36,48,50],.d [10,18,24],.d [10,36,50],.d [9,16,35]],.d [42,25,50,13]],.p 27 [.d [16,28,42,3],.d [28,42,10,36],.d [12,42,10,43],.p 26 [.d [28,42,50],.d [3,28,42],.d [50,28,42],.d [50,28,42],.d [50,25,28],.d [16,42,50]],.d [28,33,36,50],.d [28,36,42,50]],.p 42 [.d [10,18,30,50],.p 46 [.d [22,2,10],.d [33,50,2],.d [6,10,2],.d [6,10,39],.d [5,10,2],.d [1,6,11]],.p 29 [.d [5,18,33],.d [16,46,30],.d [28,22,38],.p 39 [.d [24,46],.d [28,46],.d [15,43],.d [38,43],.d [33,15],.d [15,43]],.d [36,30,46],.d [13,30,46]],.d [26,29,46,32],.d [41,29,46,0],.d [29,46,48,7]],.p 36 [.d [21,38,42,8],.d [12,38,42,40],.d [25,42,23,43],.d [9,13,38,42],.d [27,25,42,47],.d [25,42,47,45]],.p 36 [.p 21 [.d [42,8,10],.d [42,8,10],.p 42 [.d [31,46],.d [6,44],.d [2,29],.d [2,29],.d [41,2],.d [2,29]],.d [5,10,12],.d [14,10,25],.d [10,22,25]],.d [12,42,10,40],.d [25,42,47,23],.p 9 [.d [5,13,25],.d [47,13,25],.d [0,25,29],.d [8,13,25],.d [2,44,50],.d [2,10,44]],.d [27,25,42,20],.p 25 [.d [38,42,50],.d [21,2,48],.d [2,10,24],.d [26,19,44],.d [41,2,10],.d [9,16,35]]]],.p 41 [.p 37 [.d [42,3,22,25],.d [27,28,42,21],.p 42 [.d [3,25,29],.d [18,46,3],.d [18,46,3],.d [18,46,3],.d [41,18,26],.d [18,26,46]],.d [36,38,42,43],.p 36 [.d [21,42,3],.d [12,42,40],.d [25,42,47],.p 9 [.d [5,25],.d [47,24],.d [0,25],.d [8,25],.d [2,10],.d [2,16]],.d [27,13,25],.d [13,25,42]]],.p 42 [.d [3,17,25,29],.d [18,3,6,36],.d [18,3,15,36],.p 18 [.p 5 [.d [26,9],.d [16,45],.d [26,32],.d [14,4],.d [6,15],.d [12,26]],.d [29,26,33],.d [29,24,26],.d [29,2,33],.d [29,25,27],.d [29,12,17]],.d [41,18,0,3],.d [18,48,30,49]],.p 42 [.d [3,29,32,46],.d [18,31,6,32],.p 18 [.d [5,31,19],.d [29,31,32],.d [25,29,24],.d [29,2,31],.d [29,17,27],.d [29,12,31]],.d [18,26,31,43],.d [41,18,31,32],.d [18,31,32,49]],.p 25 [.p 12 [.d [42,50,34],.d [27,42,23],.d [50,42,34],.d [50,42,11],.d [50,13,42],.d [50,28,42]],.d [36,38,40,42],.d [10,36,40,42],.d [24,36,42,50],.d [18,26,34,40],.d [16,18,34,36]],.p 25 [.p 12 [.d [40,48,8],.d [50,27,23],.d [35,40,18],.d [3,5,35],.d [3,35,40],.d [3,28,40]],.p 36 [.d [32,0,2],.d [38,2,35],.d [0,2,35],.d [0,26,18],.d [0,49,2],.d [37,0,29]],.d [10,36,48,18],.d [24,34,36,3],.d [18,26,0,43],.d [16,18,35,15]],.p 42 [.d [25,31,6,43],.d [18,48,36,43],.d [6,18,48,36],.d [6,18,26,32],.d [6,18,3,36]]],.p 5 [.p 18 [.p 4 [.d [28,17,25],.d [27,0,25],.d [8,25,33],.d [42,31,19],.d [31,39,36],.d [3,46,48],.d [10,31,11]],.d [42,22,25,43],.d [42,24,34,36],.p 42 [.d [29,25,4],.d [2,8,9],.d [2,4,9],.d [41,2,4],.d [2,4,7]],.d [42,25,27,11],.p 42 [.d [29,2,4],.d [12,28,33],.d [4,12,19],.d [41,4,12],.d [4,7,12]]],.p 29 [.d [16,42,36,44],.d [2,4,6,36],.d [42,28,38,9],.d [42,39,9,23],.p 42 [.d [18,4,35],.d [9,32,35],.d [4,33,25],.d [41,4,9],.d [4,35,9]],.d [42,36,45,43]],.p 16 [.d [3,27,29,25],.p 42 [.d [18,31,36],.d [29,2,4],.d [15,19,36],.d [4,33,25],.d [41,4,35],.d [4,7,25]],.p 29 [.d [32,2,6],.d [42,28,38],.d [42,22,39],.d [42,22,23],.d [42,22,23]],.d [29,0,7,25],.p 29 [.d [6,9,4],.d [42,9,28],.d [42,9,23],.d [42,9,45],.p 42 [.d [18,31],.p 9 [.z,.z,.z,.z,.z,.z],.d [32,9],.d [41,0],.d [4,7]]],.d [29,10,17,26]],.p 29 [.d [16,42,43,36],.p 40 [.d [12,43,4],.d [25,27,0],.d [4,25,36],.d [2,4,24],.d [2,4,33],.d [41,2,4]],.d [42,28,38,40],.d [42,39,23,25],.d [42,40,43,45],.d [42,20,40,43]],.p 29 [.d [16,40,42,43],.p 43 [.d [28,39,2],.d [15,32,47],.d [3,15,7],.d [15,27,33],.d [37,15,44],.d [2,4,36]],.d [42,6,28,38],.d [42,6,39,23],.d [42,6,43,45],.d [42,6,20,43]],.d [12,29,43,4,21]],.p 42 [.d [18,13,23,31,43],.p 2 [.d [6,23,25,43],.p 38 [.p 10 [.d [46,49],.d [25,6],.d [1,6],.d [3,6],.d [4,6],.d [6,26]],.d [15,23,49],.d [29,28,49],.d [37,23,31],.d [23,48,43],.d [3,23,49]],.d [25,6,23,43],.d [37,25,6,23],.d [1,13,25,43],.p 3 [.d [12,16,31],.d [12,26,39],.d [12,30,47],.d [38,43,7],.d [43,4,7],.d [13,43,7]],.d [18,13,43,23]],.p 4 [.d [28,7,23,25],.d [27,29,0,25],.p 29 [.d [5,18,31],.d [16,40,8],.d [28,31,8],.d [31,39,44],.d [23,31,44],.d [23,31,44]],.d [29,46,7,15],.d [3,29,48,15],.d [10,13,7,15]],.p 29 [.d [5,18,13,23],.p 16 [.d [3,27,31],.d [5,33,7],.d [33,7,13],.d [6,23,32],.d [7,15,23],.d [7,10,32]],.d [28,33,38,7],.d [33,7,13,25],.d [23,7,13,25],.d [19,33,36,7]],.p 41 [.d [37,26,29,0],.d [13,7,23,25],.p 13 [.d [29,31,32],.d [2,17,29],.d [24,28,36],.d [4,3,29],.d [0,12,29],.d [0,19,31]],.d [13,25,50,7],.d [6,25,29,43]],.p 29 [.d [5,18,33,13],.p 16 [.d [3,27,31],.d [5,48,49],.d [32,49,44],.d [7,0,6],.d [15,23,48],.d [10,26,43]],.d [28,38,22,36],.d [39,13,25,30],.p 23 [.d [38,10,35],.d [36,0,35],.d [19,46,48],.d [12,27,49],.d [16,22,32],.d [33,24,17]],.p 19 [.d [6,23,30],.d [23,48,49],.d [36,43,48],.d [23,35,26],.d [23,3,25],.d [18,23,28]]]],.p 24 [.d [39,42,8,11,25],.d [42,8,20,25,47],.d [13,28,42,8,25],.d [23,42,17,25,43],.p 18 [.p 5 [.d [9,42,34],.d [16,20,42],.d [33,47,8],.d [33,50,36],.d [11,12,33]],.d [29,8,15,34],.d [42,8,22,34],.p 42 [.d [9,6,43],.d [29,2,4],.d [29,33,2],.d [29,41,0],.d [7,29,2]],.d [42,8,11,27],.p 28 [.d [17,42,12],.d [39,42,8],.d [27,37,42],.d [42,8,22],.d [29,8,15]]],.p 25 [.p 12 [.d [35,48,15],.d [23,27,42],.d [3,8,42],.d [5,8,11],.d [13,8,42],.d [18,28,19]],.d [36,38,40,42],.d [10,36,40,42],.p 35 [.d [7,20,40],.d [31,36,40],.d [12,48,31],.d [28,8,34],.d [8,40,42],.d [36,41,29]],.p 41 [.d [13,37,26],.d [17,36,42],.d [30,42,50],.d [35,40,30],.d [40,42,30]],.d [9,16,42,30]]],.p 42 [.p 18 [.d [5,25,30,33],.d [7,29,21,46],.d [24,29,21,43],.p 8 [.d [25,29,43],.d [4,21,29],.d [12,29,31],.d [21,23,2],.d [21,29,46],.d [1,7,21]],.d [25,27,29,11],.d [12,28,19,31]],.p 2 [.p 15 [.d [28,39,6],.d [38,43,0],.d [42,4,43],.d [5,50,25],.d [6,43,9],.d [6,25,43]],.d [30,38,49,20],.p 13 [.d [37,41,26],.d [49,25,30],.d [24,28,36],.d [3,4,25],.d [12,30,20],.d [29,6,25]],.d [37,25,6,20],.d [1,25,30,11],.p 3 [.d [12,16,30],.d [12,26,30],.p 7 [.d [31,12],.d [11,25],.d [18,20],.d [42,49],.d [16,12],.d [1,6]],.d [30,38,43],.d [13,30,43],.d [30,43,10]],.d [18,8,30,9]],.p 4 [.d [15,29,17,32],.p 15 [.d [2,27,29],.d [28,30,20],.d [27,29,25],.d [5,0,27],.d [0,27,29],.d [0,25,27]],.p 8 [.d [15,29,32],.d [12,15,29],.d [15,23,46],.d [15,19,36],.d [1,7,15],.d [18,2,21]],.p 15 [.d [2,29,21],.d [28,30,20],.d [39,0,43],.d [5,39,6],.d [39,16,46],.d [31,39,43]],.d [3,13,15,48],.p 10 [.d [15,23,34],.d [46,6,29],.d [48,15,29],.d [1,0,21],.d [3,15,29],.d [15,17,19]]],.p 29 [.p 5 [.d [18,20,21],.d [18,16,21],.d [18,20,32],.d [15,18,6],.d [18,20,32]],.d [16,33,21,30],.d [28,33,38,26],.d [23,39,20,21],.d [30,33,21,35],.d [13,19,33,21]],.d [41,29,0,21,43],.p 7 [.d [29,31,48,49],.p 3 [.d [31,16,27],.d [20,39,50],.d [20,38,21],.d [2,12,20],.d [4,13,21],.d [48,19,49]],.p 20 [.d [29,43,11],.d [5,48,16],.d [24,43,48],.d [43,48,26],.d [4,43,10],.d [43,48,11]],.d [18,20,30,49],.d [0,6,16,49],.d [1,8,20,30]]]],.p 0 [.p 36 [.p 8 [.d [4,21,23,47],.d [12,48,14,29],.p 10 [.d [23,19,21],.d [6,14,25],.d [37,19,45],.d [48,14,46],.d [14,25,46],.d [4,21,25],.d [14,16,19]],.p 23 [.d [43,14,25],.d [12,10,43],.d [10,43,22],.d [10,24,32],.d [10,32,30],.d [10,29,32]],.d [1,23,21,47],.d [23,2,9,18],.d [23,15,45,47]],.p 12 [.p 8 [.d [48,14,29],.d [48,14,19],.d [23,43,48],.d [1,23,48],.d [23,48,2],.d [23,48,15]],.d [10,27,29,47],.p 23 [.d [2,3,34],.d [8,10,29],.d [10,32,2],.d [10,24,2],.d [10,39,2],.d [10,29,7]],.d [5,21,23,11],.p 23 [.d [47,13,22],.d [8,10,47],.d [10,32,13],.d [10,22,24],.d [10,22,39],.d [10,22,47]],.d [23,28,47,18]],.p 25 [.p 2 [.d [9,13,30],.d [42,6,9],.d [29,9,14],.d [13,43,9],.d [1,13,9],.d [12,29,3],.d [8,13,47]],.d [21,48,9,23],.d [10,24,49,18],.d [10,49,13,35],.d [10,32,41,49],.d [10,49,13,15]],.p 25 [.d [49,2,10,27],.d [21,48,23,26],.p 10 [.d [24,38,18],.d [23,34,18],.d [23,34,37],.d [9,14,34],.d [14,34,26],.d [14,16,34]],.d [10,27,29,47],.d [10,32,41,27],.p 9 [.d [10,15,27],.d [32,5,10],.d [24,10,45],.d [0,10,45],.d [2,8,10],.d [16,19,45]]],.p 25 [.d [49,2,10,35],.p 21 [.d [45,49,23],.d [48,14,17],.d [27,28,37],.d [12,5,11],.p 20 [.d [48,23],.d [35,23],.d [5,48],.d [48,9],.d [10,48],.d [29,48]],.d [14,48,22]],.p 10 [.d [24,38,18],.d [23,34,18],.d [23,34,37],.d [9,14,34],.p 14 [.d [38,20],.d [3,20],.d [49,5],.d [4,18],.d [23,4],.d [21,23]],.d [14,16,26]],.p 10 [.d [26,34,38],.d [23,26,6],.d [23,26,47],.d [9,14,26],.d [14,19,26],.d [14,16,19]],.p 10 [.d [32,34,14],.d [23,35,6],.d [23,35,37],.d [9,14,19],.d [14,32,35],.d [26,14,16]],.d [9,16,35,14]],.p 25 [.p 29 [.d [5,37,18],.d [16,37,40],.d [37,42,45],.d [2,28,45],.d [2,38,49],.d [2,20,23]],.d [21,29,48,46],.d [10,24,29,45],.d [10,29,35,45],.d [10,29,32,41],.d [9,16,14,46]]],.p 4 [.p 28 [.d [39,43,10,15],.d [0,24,10,13],.d [37,17,25,29],.d [27,10,22,40],.d [27,29,10,32],.d [12,29,10,32]],.p 8 [.d [36,32,10,44],.d [12,48,14,29],.d [23,19,31,44],.d [43,10,29,31],.d [1,17,7,25],.d [2,9,14,31],.d [24,10,15,27]],.d [42,10,15,40,45],.p 39 [.d [24,10,27,29],.d [28,15,43,10],.d [3,25,29,46],.p 23 [.d [14,25,46],.d [8,10,27],.d [10,12,30],.d [10,27,32],.d [24,10,27],.d [10,27,7]],.d [29,32,48,14],.d [29,10,27,49]],.p 45 [.p 17 [.d [41,2,10],.d [13,40,48],.d [13,40,48],.d [1,8,13],.d [13,16,48],.d [10,13,40]],.d [48,3,13,34],.d [5,32,3,13],.p 48 [.d [44,7,10],.d [8,12,10],.d [21,3,13],.d [32,39,10],.d [41,10,47],.d [42,10,25]],.p 36 [.d [32,8,21],.p 12 [.d [8,3],.d [48,23],.d [48,27],.d [5,21],.d [48,3],.d [28,48]],.d [9,40,48],.d [13,25,3],.d [13,25,27]],.p 29 [.d [5,18,44],.d [16,48,13],.d [42,44,40],.d [28,22,40],.d [39,44,23],.d [44,19,38]]],.p 5 [.d [45,10,27,40],.d [29,32,9,27],.d [45,16,43,20],.d [45,46,47,25],.d [45,15,40,6],.p 45 [.d [12,17,29],.d [12,29,10],.d [12,21,29],.d [36,10,35],.d [29,3,21]]],.p 14 [.d [42,45,11,20],.d [10,27,45,40],.d [3,41,11,20],.d [13,23,45,11],.d [8,15,24,27],.p 27 [.d [3,16,31],.d [23,12,45],.d [20,36,11],.d [28,37,45],.d [21,43,29],.p 17 [.d [41,18],.d [13,45],.d [45,30],.d [23,21],.d [1,8],.d [10,16]]]]],.p 10 [.p 23 [.d [8,11,19,45],.d [12,27,15,29],.d [16,11,14,32],.p 24 [.d [39,14,17],.d [11,9,14],.d [0,11,28],.d [11,14,29],.d [11,25,14],.d [8,11,25]],.p 39 [.p 24 [.d [47,9],.d [0,28],.d [14,35],.d [25,34],.d [8,25]],.d [11,28,43],.d [11,15,3],.d [38,11,15],.d [11,15,33],.d [4,46,25]],.p 29 [.d [5,33,7],.d [16,40,11],.d [42,2,6],.d [38,22,28],.d [36,7,15],.d [19,45,11]]],.p 38 [.d [27,42,25,45],.d [14,2,33,45],.d [14,25,28,6],.d [14,25,29,47],.d [14,25,29,11],.d [14,25,29,11]],.p 37 [.d [33,38,9,11],.d [38,41,11,13],.p 27 [.d [16,28,3],.d [14,28,42],.d [23,38,12],.d [36,38,26],.d [33,38,34],.d [38,50,17]],.d [36,38,46,15],.p 47 [.d [43,11,19],.d [34,7,15],.d [9,11,29],.d [46,5,40],.d [41,6,11],.d [11,3,15]],.p 38 [.d [14,27,42],.d [43,11,29],.d [28,2,22],.d [2,25,39],.d [2,25,43]]],.p 14 [.p 27 [.d [16,42,3],.d [23,12,42],.d [36,42,11],.d [37,28,42],.d [21,33,43],.p 21 [.d [36,42],.d [34,42],.d [6,45],.d [11,12],.d [14,17],.d [17,31]]],.d [38,41,11,15],.p 38 [.d [25,4,5],.d [4,5,49],.d [37,4,5],.d [4,5,49],.p 48 [.d [3,5],.d [3,5],.d [41,47],.d [42,3],.d [49,5]]],.d [23,38,7,13],.p 38 [.d [25,48,2],.d [24,48,21],.d [37,24,29],.d [24,29,8],.d [48,24,29]],.p 38 [.d [25,48,2],.d [15,48,11],.d [37,15,29],.d [15,29,11],.d [48,15,29]]],.p 14 [.d [25,27,42,45],.d [38,41,9,11],.p 38 [.d [3,5,19],.d [25,3,5],.d [25,37,3],.d [25,48,5],.d [25,4,5]],.d [23,38,7,9],.p 38 [.d [3,24,49],.d [25,3,28],.d [25,37,3],.d [25,48,29],.d [25,29,8]],.p 38 [.d [3,15,49],.d [25,3,21],.d [25,37,3],.d [25,48,21],.d [25,21,29]]],.p 4 [.d [14,25,28,17],.p 14 [.d [25,27,42],.d [38,41,8],.d [4,38,5],.d [23,38,7],.p 38 [.d [24,49],.d [25,28],.d [25,37],.d [25,48],.d [3,25]],.d [38,8,15]],.p 14 [.d [19,27,45],.d [38,42,19],.d [4,38,42],.d [23,38,42],.d [15,38,42],.d [38,42,19]],.d [14,25,39,46],.d [48,3,15,13],.p 5 [.d [15,33,38],.d [9,29,32],.p 45 [.d [15,17],.d [15,29],.d [15,18],.d [36,15],.d [3,29]],.d [45,46,15],.d [45,6,20],.d [11,15,45]]],.p 11 [.d [14,16,39,17],.d [14,16,34,47],.p 14 [.d [16,42,17],.d [38,16,41],.d [4,38,5],.d [23,38,7],.d [24,38,16],.d [38,15,20]],.d [1,14,16,26],.d [5,12,21,26],.d [14,16,26,45]]],.p 24 [.d [11,28,13,25,45],.p 28 [.d [4,47,9,17],.d [39,15,43,10],.d [27,37,21,29],.p 38 [.d [23,47,9],.d [27,10,42],.d [10,47,13],.d [37,25,20],.d [39,47,10],.d [47,10,13]],.d [29,47,9,14],.d [12,29,9,14]],.d [23,28,25,33,45],.p 28 [.d [4,17,29,32],.d [39,15,43,10],.d [27,37,21,29],.p 38 [.p 23 [.d [8,13],.d [27,12],.d [16,32],.d [39,29],.p 22 [.z,.z,.z,.z,.z,.z]],.d [27,10,42],.d [25,14,34],.d [37,47,18],.d [39,10,32],.d [10,34,13]],.p 29 [.d [5,33,35],.d [16,18,35],.d [18,35,44],.d [39,23,18],.d [36,18,44],.d [35,18,44]],.d [12,29,34,14]],.p 25 [.d [36,12,10,31],.d [40,28,10,30],.d [40,28,48,14],.d [40,10,28,30],.d [40,10,28,30],.p 40 [.p 9 [.d [10,15],.d [5,10],.d [36,10],.d [0,10],.d [2,10],.d [13,15]],.d [16,2,28],.d [16,39,9],.d [16,41,9],.d [16,47,9]]],.d [15,8,10,13,45]],.p 41 [.d [13,37,42,25,45],.p 42 [.d [27,38,30,35],.d [14,17,25,29],.d [14,2,6,35],.p 4 [.d [28,14,25],.d [14,17,29],.d [45,14,17],.d [13,15,48],.d [5,17,19],.d [14,11,29]],.d [14,26,29,32],.d [14,29,48,17]],.p 42 [.d [14,27,38,35],.p 45 [.d [3,21,29],.d [5,3,25],.d [18,3,22],.p 36 [.d [21,32],.d [12,40],.d [13,9],.d [27,25],.d [37,25]],.p 38 [.d [23,34],.d [10,29],.d [28,10],.d [29,37],.d [29,10]],.d [3,29,35]],.d [18,3,6,35],.d [4,15,18,35],.p 18 [.p 5 [.d [26,9],.d [45,16],.d [45,26],.d [14,4],.d [15,45],.d [45,11]],.d [29,26,33],.d [24,29,26],.d [29,2,33],.d [27,29,11],.d [28,45,12]],.p 18 [.d [5,33,3],.d [29,48,49],.d [24,29,7],.d [29,2,7],.d [27,29,7],.d [28,45,7]]],.p 14 [.p 27 [.d [3,16,35],.d [12,23,31],.d [36,26,31],.d [28,37,45],.d [31,43,45],.d [11,17,18]],.d [37,42,45,50],.d [42,5,10,35],.d [13,42,10,45],.d [24,42,10,45],.d [42,10,30,45]],.p 14 [.p 25 [.d [36,12,38],.d [40,27,45],.d [38,40,27],.d [24,38,18],.d [38,40,26],.d [38,40,15]],.d [37,42,25,45],.d [42,5,10,35],.d [13,42,10,45],.d [24,42,10,45],.d [42,10,30,45]],.d [14,25,45,47,6]],.p 9 [.p 37 [.d [41,13,10,44],.p 22 [.d [50,35,33],.d [7,18,44],.d [11,26,45],.d [16,23,45],.d [28,38,33],.d [13,12,45],.d [15,29,21]],.d [28,10,14,50],.d [36,10,14,50],.d [10,14,47,50],.d [10,14,43,2]],.p 5 [.p 33 [.p 48 [.d [12,35],.d [14,32],.d [10,25],.d [41,10],.d [42,10],.d [4,13]],.d [44,14,25],.d [24,10,44],.d [42,10,44],.d [10,27,32],.d [10,32,40]],.p 16 [.d [27,29,3],.d [40,43,10],.d [29,43,10],.p 0 [],.d [9,29,15],.d [29,25,43]],.p 29 [.d [16,47,14],.d [40,42,44],.d [28,40,22],.d [40,23,44],.d [36,45,35],.d [40,20,19]],.d [4,29,25,50],.p 14 [.d [42,27,38],.d [37,50,15],.d [41,10,15],.d [10,13,15],.d [24,10,29],.d [15,10,29]],.d [11,12,14,29]],.d [36,13,10,44,49],.p 24 [.d [11,35,39,14],.d [23,33,45,47],.p 45 [.d [41,17,20],.d [47,49,10],.d [22,34,14],.d [36,35,18],.d [18,34,20],.d [39,4,18]],.d [25,45,47,14],.d [15,45,47,8]],.p 45 [.d [41,2,8,10],.d [49,10,18,44],.d [22,2,7,10],.d [36,18,35,2],.p 18 [.d [5,33,38],.d [29,3,8],.d [41,29,8],.d [24,29,3],.d [29,3,11],.d [28,3,14]],.d [4,18,39,2]],.p 45 [.p 41 [.d [13,37,25],.d [18,30,44],.d [3,14,32],.d [3,14,25],.d [47,14,25]],.d [49,3,19,21],.d [18,22,7,44],.p 36 [.d [8,21,32],.d [12,40,14],.d [20,25,27],.d [37,25,30]],.p 29 [.d [5,18,33],.d [44,16,38],.d [42,2,6],.d [22,28,14],.d [38,30,50],.d [13,38,20]],.d [3,29,25,46]],.p 10 [.d [15,16,38,34],.d [15,16,33,45],.d [37,15,16,45],.d [25,14,16,45],.d [4,11,16,50],.p 14 [.d [38,42,27],.d [41,3,15],.d [4,5,49],.d [13,23,15],.d [24,8,45],.d [15,20,45]]]],.p 16 [.p 27 [.p 42 [.d [38,6,7],.d [31,2,10],.d [4,6,29],.d [6,29,31],.d [6,29,31]],.d [12,14,29,31],.d [36,14,6,26],.d [28,14,6,25],.d [14,43,6,25],.d [11,14,6,25]],.p 40 [.d [36,12,44,7],.p 13 [.d [41,37,7],.d [36,9,44],.d [3,4,25],.d [12,25,44],.d [6,23,25],.d [29,7,14]],.d [24,31,6,45],.d [25,39,44,7],.d [41,44,50,7],.d [5,25,44,47]],.p 5 [.d [43,6,14,25],.d [29,9,43,14],.d [29,40,43,10],.d [29,4,43,25],.d [29,14,43,25],.d [29,11,12,14]],.p 23 [.p 29 [.d [5,38,7],.d [42,2,22],.d [28,6,7],.d [23,38,6],.d [36,38,6],.d [38,6,20]],.d [10,29,7,32],.d [27,10,12,29],.d [24,10,29,7],.p 10 [.d [33,46,7],.d [50,37,7],.d [6,14,39],.d [3,6,9],.d [4,6,11],.d [16,6,14]],.p 29 [.d [5,10,13],.d [42,10,13],.d [28,38,6],.d [36,6,35],.d [6,20,45]]],.p 9 [.d [15,29,37,7],.d [5,32,7,10],.d [36,13,15,10],.d [24,20,45,47],.d [15,29,7,10],.p 3 [.d [15,29,7],.d [43,29,14],.d [41,7,15],.d [44,7,15],.d [45,47,2],.d [13,45,15]]],.p 25 [.d [36,40,12,7],.p 29 [.d [5,38,2],.p 42 [.d [27,7],.d [38,14],.d [15,38],.d [38,14],.d [38,14]],.d [28,2,6],.d [23,2,6],.d [36,38,2],.d [38,2,6]],.d [10,29,48,17],.d [24,29,7,26],.p 29 [.d [5,18,35],.d [42,2,35],.d [28,38,6],.d [23,6,35],.d [36,6,7],.d [35,6,45]],.d [41,29,31,32]]]],.p 2 [.p 11 [.p 24 [.d [39,9,14,35],.d [0,28,13,25],.d [39,14,17,25],.p 39 [.d [28,43,14],.d [15,3,29],.d [15,23,26],.d [15,26,29],.d [15,26,29],.d [15,26,29]],.p 25 [.d [12,36,39],.d [2,39,14],.d [10,39,21],.d [39,14,19],.d [26,35,40],.d [9,16,35]],.p 25 [.d [12,30,40],.d [2,30,26],.d [10,30,48],.p 30 [.d [34,39],.d [17,19],.d [19,39],.p 19 [.z,.z,.z,.z,.z,.z],.d [36,39],.d [14,39]],.d [26,30,31],.d [15,9,16]]],.d [7,15,26,29,34],.d [0,14,25,29,46],.p 15 [.d [39,28,43,14],.d [42,4,19,22],.d [5,6,25,50],.p 24 [.d [47,8,20],.d [0,28,8],.d [8,22,25],.d [34,8,22],.d [25,8,22]],.d [14,16,9,46],.d [14,25,29,46]],.p 10 [.d [15,26,34,38],.p 15 [.d [39,28,43],.d [26,6,14],.d [4,26,29],.d [24,4,6],.d [4,6,26],.d [4,6,25]],.d [15,26,46,29],.d [14,26,46,48],.d [14,25,46,29],.d [14,16,46,17]],.p 5 [.d [12,15,26,30],.d [12,15,26,29],.d [12,15,20,46],.d [12,15,26,29],.d [4,12,26,29],.d [12,14,26,29]],.p 15 [.d [39,28,43,14],.d [4,26,18,30],.p 5 [.d [26,6,14],.d [18,26,29],.d [43,16,18],.d [18,26,29],.d [4,18,26]],.d [24,26,8,29],.d [14,16,9,46],.d [14,22,25,17]]],.p 11 [.p 24 [.d [39,9,14,35],.d [0,28,13,46],.d [39,14,17,35],.d [25,39,14,34],.p 30 [.d [34,39,6],.d [17,39,41],.p 39 [.d [28,15],.d [43,26],.d [30,43],.d [43,3],.d [43,3],.d [43,45]],.d [23,31,40],.d [39,29,37],.d [39,20,21]],.p 15 [.d [28,43,46],.d [0,11,39],.d [39,42,8],.d [39,5,6],.d [25,39,9],.d [39,31,21]]],.p 7 [.p 35 [.d [14,22,34],.d [12,46,48],.d [25,26,46],.d [28,46,14],.d [34,36,14],.d [0,29,34]],.p 30 [.d [43,3,6],.d [34,3,17],.d [39,34,14],.d [24,29,31],.d [29,34,37],.d [20,34,46]],.d [45,14,22,47],.p 42 [.d [48,27,29],.d [14,31,48],.d [2,14,38],.d [14,29,46],.d [14,26,29],.d [35,0,14]],.d [0,16,49,6],.p 1 [],.p 49 [.d [45,13,21],.d [34,36,9],.d [11,13,34],.d [39,13,34],.d [43,8,13],.d [14,5,13]]],.d [0,15,29,46,49],.p 26 [.p 37 [.d [38,41,9],.d [10,22,41],.p 14 [.d [22,41],.d [38,27],.d [38,41],.d [38,41],.d [15,24],.d [38,41]],.d [14,22,36],.d [14,22,47],.d [2,38,41]],.p 39 [.d [15,28,43],.d [30,38,50],.d [29,48,14],.d [38,49,33],.d [38,4,50]],.d [25,35,38,19],.p 36 [.d [38,8,20],.d [25,12,38],.d [0,38,20],.d [49,13,38],.p 35 [.d [7,38],.d [20,38],.d [12,8],.d [20,22],.d [0,41]],.p 37 [.d [9,29],.d [10,22],.d [14,22],.d [47,14],.d [2,38]]],.p 38 [.d [10,34,42],.p 27 [.d [3,16],.d [0,4],.d [12,23],.d [37,28],.d [34,43],.d [11,33]],.d [42,14,28],.d [37,42,47],.d [39,42,14],.d [42,3,22]],.p 10 [.d [16,34,14],.d [38,16,33],.d [37,16,50],.d [25,38,46],.d [38,16,19],.d [11,38,16]]],.p 10 [.d [34,4,20,23],.d [38,49,6,20],.d [38,46,49,20],.d [25,38,46,49],.d [38,46,49,20],.d [26,38,16,46]],.p 5 [.d [12,38,49,46],.d [12,29,49,32],.d [12,16,20,38],.p 12 [.d [25,29,47],.d [29,47,49],.d [29,47,49],.d [2,38,49],.d [47,22,40],.d [47,18,28]],.d [4,12,29,21],.d [15,49,12,29]],.p 38 [.p 10 [.d [34,14,17],.d [34,37,17],.d [25,14,46],.d [14,34,46],.d [26,14,16]],.p 42 [.d [49,17,29],.d [2,46,49],.d [15,4,18],.d [26,18,46],.d [0,18,35],.d [7,29,46]],.d [14,22,27,17],.d [14,27,29,47],.d [39,14,27,48],.d [14,27,29,17]]],.p 25 [.p 12 [.d [36,42,6,11],.d [36,42,6,11],.d [2,36,42,3],.p 5 [.d [29,42,6],.d [36,42,6],.d [16,36,42],.d [36,42,6],.d [36,40,42],.d [14,36,40]],.d [11,36,42,40],.d [6,11,28,36]],.p 10 [.p 38 [.d [48,11,23],.d [42,14,6],.d [29,42,11],.d [42,11,14],.d [42,11,14],.d [42,11,14]],.p 42 [.d [38,21,33],.d [46,14,48],.d [14,48,11],.d [14,26,48],.d [0,14,33],.d [14,33,11]],.d [6,37,42,11],.d [6,14,46,9],.p 6 [.d [14,19,34],.d [14,46,48],.p 14 [.d [38,21],.d [42,3],.d [41,5],.d [41,4],.d [41,4],.d [30,42]],.d [48,5,15],.d [48,0,14],.d [12,14,46]],.d [6,11,14,46]],.p 24 [.p 39 [.d [15,28,43],.d [26,3,6],.d [29,30,42],.d [48,38,18],.d [40,42,6],.d [42,45,6]],.d [11,42,6,9],.d [0,28,13,46],.d [11,42,6,23],.d [11,30,40,42],.d [11,42,6,8]],.p 26 [.d [37,41,11,13],.d [39,42,3,6],.p 42 [.d [38,49,6],.d [14,6,31],.p 14 [.d [10,37],.d [18,41],.d [5,22],.d [49,4],.d [24,49],.d [15,49]],.d [26,14,19],.d [41,0,19],.d [48,14,19]],.d [36,11,42,6],.d [11,6,14,32],.d [10,42,16,17]],.p 41 [.p 26 [.d [37,39,42],.d [37,42,6],.d [36,11,42],.d [11,37,6],.d [10,42,16]],.d [30,42,45,11],.d [18,3,6,32],.d [14,34,40,32],.d [0,14,35,32],.p 42 [.d [48,11,31],.d [14,18,48],.d [14,48,19],.d [26,14,48],.d [14,31,32]]],.p 15 [.d [16,28,39,42],.p 0 [.d [36,16,38],.d [16,38,4],.d [24,28,16],.d [41,16,35],.d [42,16,50],.p 42 [.d [9,27],.d [38,9],.d [15,38],.d [26,38],.d [38,9]]],.d [11,16,19,14],.p 42 [.d [38,5,27],.d [5,31,50],.p 26 [.d [41,5],.d [39,5],.d [5,50],.d [11,36],.d [10,5]],.d [0,41,5],.d [48,5,7]],.d [24,42,6,8],.d [42,6,11,9]]],.p 25 [.d [12,29,14,17,46],.p 10 [.d [29,48,11,14],.d [6,29,11,14],.d [29,37,48,11],.d [14,29,46,48],.d [14,29,46,48],.d [11,14,16,46]],.p 24 [.d [29,14,17,34],.d [11,29,9,14],.d [0,28,14,46],.p 11 [.d [13,40,18],.d [0,13,15],.d [13,34,18],.d [10,13,40],.d [12,5,21],.d [17,13,34]],.d [11,13,30,31],.d [40,11,13,8]],.p 26 [.d [29,37,41,11],.d [13,39,17,50],.d [13,40,17,35],.d [36,11,40,14],.d [42,11,13,40],.d [10,13,16,35]],.d [29,41,11,31,32],.p 15 [.d [16,28,39,9],.d [0,29,14,17],.d [42,11,16,19],.p 5 [.d [6,11,40],.d [29,6,11],.d [29,43,6],.d [16,9,11],.d [16,4,9],.d [12,16,9]],.p 24 [.d [39,16,35],.d [11,16,8],.d [0,11,28],.d [11,9,16],.d [11,9,16]],.d [11,14,16,9]]],.p 25 [.p 12 [.d [29,37,43,48],.d [29,37,43,11],.d [2,29,37,43],.p 5 [.d [36,40,43],.d [29,37,43],.p 29 [.d [36,14],.d [16,40],.d [16,40],.d [16,40],.d [16,36]],.d [29,43,37],.d [29,43,37],.d [29,43,6]],.d [6,11,13,40],.d [11,28,36,40]],.d [10,29,43,48,21],.p 24 [.p 29 [.d [5,37,39],.d [40,16,18],.d [18,37,39],.d [18,30,44],.d [36,39,18],.d [39,13,18]],.d [11,29,37,43],.d [0,13,28,46],.d [11,29,37,43],.d [40,11,30,31],.d [11,29,37,43]],.d [26,29,43,14,46],.p 29 [.d [5,18,37,44],.d [40,16,37,11],.d [28,38,41,22],.d [30,39,44,23],.d [36,35,43,45],.d [13,19,44,11]],.p 15 [.d [16,28,39,9],.d [43,0,29,37],.d [42,43,11,29],.d [43,6,11,29],.d [24,43,29,37],.d [43,11,14,29]]],.p 12 [.p 29 [.d [5,36,3,33],.d [16,36,44,11],.d [40,28,36,38],.d [40,36,3,11],.d [40,45,11,14],.d [36,40,3,11]],.d [25,29,3,8,11],.d [25,29,3,11,46],.p 25 [.p 48 [.d [5,10,44],.d [5,10,39],.d [5,10,41],.d [42,5,10],.d [5,10,13]],.d [5,21,24,3],.d [5,21,26,35],.p 5 [.d [18,21,33],.d [29,21,41],.d [29,43,21],.d [29,21,41],.d [29,21,41],.d [29,6,14]],.p 5 [.d [15,16,18],.d [29,15,32],.d [29,43,9],.d [16,9,15],.d [16,9,15],.d [16,9,14]]],.p 25 [.d [48,10,21,29],.p 6 [.d [11,13,30],.d [10,13,18],.d [21,11,13],.d [48,11,29],.d [5,11,13],.d [0,16,34]],.p 6 [.d [11,13,30],.d [10,13,35],.d [21,11,13],.d [48,11,19],.d [5,11,13],.d [0,16,19]],.d [6,11,13,31],.p 6 [.d [11,13,16],.d [10,13,15],.d [21,11,13],.d [48,41,11],.d [5,11,13],.d [15,13,46]]],.d [25,11,28,3,46]],.p 25 [.d [12,29,9,14,46],.p 10 [.d [29,48,9,11],.d [6,29,8,9],.d [37,29,48,11],.d [3,29,46,11],.d [9,14,29,46],.d [9,11,14,29]],.p 24 [.d [29,8,9,34],.p 11 [.d [29,7,46],.d [47,15,29],.d [47,26,29],.d [10,47,29],.d [12,47,20],.d [18,47,17]],.d [0,13,28,8],.d [9,11,29,8],.d [40,9,11,30],.d [9,11,29,46]],.p 18 [.p 5 [.d [26,45,8],.d [43,9,26],.d [40,9,26],.d [9,26,46],.d [6,9,14],.d [12,9,14]],.d [29,42,8,9],.d [29,3,41,46],.d [29,14,26,46],.d [29,14,17,46],.d [12,29,14,26]],.p 18 [.d [5,41,8,33],.d [29,42,8,9],.d [29,3,46,11],.d [29,41,14,31],.d [29,41,14,31],.d [12,29,41,14]],.p 15 [.p 43 [.d [16,18,39],.d [3,28,30],.d [5,28,39],.d [16,18,34],.d [16,18,39]],.d [0,18,38,8],.d [42,11,16,19],.p 5 [.d [6,11,8],.d [9,18,29],.d [43,18,29],.d [16,18,47],.d [16,18,4],.d [12,16,14]],.p 24 [.d [39,16,18],.d [9,11,16],.d [0,11,28],.d [11,16,33],.d [11,40,30]],.d [8,11,14,16]]]],.p 7 [.p 8 [.p 36 [.d [12,14,17,29],.d [0,25,14,17],.p 25 [.d [2,14,31],.d [10,48,29],.d [21,24,18],.d [21,9,13],.d [21,35,9],.d [16,21,35]],.d [25,14,17,29],.p 20 [.d [25,45,14],.d [5,16,43],.d [9,24,47],.d [10,11,45],.d [29,13,25],.p 25 [.d [2,45],.d [10,21],.d [24,45],.d [35,19],.p 41 [.z,.z,.z,.z,.z,.z],.d [9,16]]],.d [20,25,37,46]],.p 4 [.p 28 [.d [32,14,29],.d [0,24,32],.d [21,32,37],.d [32,14,35],.d [29,32,14],.d [12,29,32]],.d [0,17,14,25],.d [17,42,15,19],.d [17,39,46,14],.d [17,48,3,29],.p 5 [.d [17,20,25],.d [32,45,9],.d [16,43,35],.d [46,17,20],.d [15,17,20],.d [11,12,21]],.p 10 [.d [11,14,25],.d [46,11,14],.d [11,37,25],.d [14,48,11],.d [14,11,19],.d [14,11,16]]],.d [12,31,48,14,17],.p 31 [.d [16,35,3,27],.p 35 [.d [11,24,39],.d [46,42,17],.d [42,17,20],.d [19,25,44],.d [36,19,45],.d [0,19,25]],.p 46 [.d [24,19,22],.d [35,10,6],.d [35,37,17],.d [35,4,30],.d [35,5,30]],.d [46,32,41,20],.d [46,25,14,17],.d [46,21,15,23]],.d [31,35,43,14,17],.d [2,31,35,9,14],.p 24 [.p 11 [.d [7,31,39],.d [0,31,39],.d [15,49,17],.d [4,10,31],.d [12,5,21],.d [15,18,20]],.d [35,9,31,17],.d [35,20,31,17],.d [35,20,23,31],.d [35,17,20,31],.d [35,17,20,15]]],.p 43 [.p 28 [.p 39 [.d [11,24,35],.d [4,25,29],.d [3,8,25],.d [3,29,30],.d [3,29,30],.d [3,29,30]],.d [0,17,39,8],.d [17,37,39,8],.d [17,39,8,22],.d [17,29,3,8],.d [12,17,29,14]],.d [3,8,17,25,29],.p 5 [.p 16 [.d [20,31,17],.d [29,3,8],.d [3,20,32],.d [7,0,3],.d [3,15,20],.d [3,20,25]],.d [16,20,45,8],.p 16 [.d [20,31,17],.d [3,20,46],.d [29,32,3],.d [7,29,0],.d [29,3,15],.d [29,3,25]],.p 16 [.d [20,31,17],.d [3,20,40],.d [29,32,3],.d [7,29,0],.d [29,3,15],.d [29,3,25]],.p 14 [.d [15,20,3],.d [10,15,29],.d [15,18,20],.d [7,3,15],.d [3,20,6],.d [15,3,8]],.d [11,12,14,16]],.d [3,8,17,25,29],.p 2 [.d [15,37,3,17],.p 30 [.d [19,34,37],.d [37,45,8],.d [39,17,37],.d [17,29,31],.d [17,29,46],.d [20,37,17]],.d [25,30,42,3],.d [25,29,37,3],.d [12,17,29,37],.d [3,17,25,29]],.p 3 [.d [16,27,31,49],.d [39,14,17,25],.p 41 [.d [37,26,13],.d [45,50,25],.d [31,17,50],.d [17,25,30],.d [50,17,25],.d [50,17,25]],.d [14,44,45,25],.d [2,12,14,47],.d [14,48,17,29],.p 10 [.d [14,19,9],.d [14,19,33],.d [37,19,17],.d [14,48,50],.d [14,50,11],.d [16,14,50]]]],.p 11 [.p 24 [.d [20,35,39,9],.d [0,28,8,13],.d [35,39,47,14],.d [17,35,39,47],.d [17,25,34,39],.d [17,25,34,39]],.d [0,8,17,25,29],.d [8,17,22,25,47],.p 10 [.d [20,38,4,23],.d [20,34,46,17],.d [20,34,37,4],.d [14,34,48,17],.d [3,20,25,8],.d [14,16,26,34]],.p 5 [.d [12,14,17,34],.d [12,29,9,14],.d [20,43,12,16],.d [12,29,46,14],.d [4,12,29,49],.d [12,14,29,17]],.d [8,25,27,29,47]],.p 45 [.p 30 [.p 2 [.d [41,8,22],.d [25,42,6],.d [17,25,29],.d [43,25,29],.d [3,12,29],.d [25,29,14]],.p 34 [.d [10,41,8],.d [45,41,8],.d [24,41,19],.d [43,18,25],.d [18,25,6],.d [18,25,6]],.d [39,41,8,22],.p 24 [.d [11,39,29],.d [20,31,9],.d [0,28,31],.d [17,23,29],.d [34,29,31],.d [15,18,40]],.d [29,37,46,25],.d [20,41,8,22]],.p 17 [.p 28 [.d [43,39,14],.d [0,24,13],.d [34,37,4],.d [21,34,4],.d [21,29,4],.d [34,12,29]],.d [2,34,13,21],.p 34 [.d [30,8,22],.d [6,8,25],.d [6,24,44],.d [43,6,18],.d [28,6,25],.d [41,40,8]],.d [21,24,23,33],.d [10,16,8,26],.d [11,34,8,29]],.d [5,17,8,22,25],.p 17 [.p 28 [.d [43,35,36],.d [0,24,32],.d [21,35,37],.d [29,32,35],.d [34,22,36],.d [35,32,4]],.d [2,35,36,14],.d [21,35,6,18],.p 24 [.d [11,36,39],.d [35,9,20],.d [28,0,13],.d [34,36,14],.d [30,35,18],.d [35,18,36]],.d [10,16,35,36],.p 11 [.d [24,36,39],.d [35,36,14],.d [35,36,14],.d [10,35,4],.d [5,21,35]]],.d [3,17,29,8,25],.d [17,29,46,14,25]],.p 42 [.p 48 [.d [20,8,17,25],.d [12,35,17,38],.d [8,10,27,29],.d [8,25,39,17],.d [8,25,47,6],.d [3,8,25,13]],.d [14,31,46,48,17],.p 2 [.p 14 [.d [10,30,8],.d [18,3,30],.d [5,30,48],.d [7,30,48],.d [24,48,49],.d [8,15,20]],.p 14 [.d [10,37,8],.d [18,3,41],.d [49,5,38],.d [7,38,8],.d [15,24,48],.d [30,8,20]],.p 14 [.d [10,37,49],.d [18,3,41],.d [5,25,4],.d [7,49,25],.d [49,15,24],.d [30,49,20]],.d [43,14,17,25],.d [3,12,17,47],.p 18 [.d [29,5,17],.d [3,17,25],.d [14,17,34],.d [11,14,25],.d [12,14,17]]],.p 14 [.d [10,29,37,8],.d [18,3,41,15],.d [5,48,17,19],.d [7,4,29,49],.d [4,24,29,49],.d [4,15,29,49]],.p 14 [.d [10,29,37,8],.d [18,3,41,49],.p 4 [.d [5,28,48],.d [0,5,17],.d [31,5,17],.d [45,46,39],.d [3,5,8],.d [10,11,8]],.d [7,29,48,49],.d [15,24,29,48],.d [8,20,30,25]],.d [0,14,29,48,17]],.p 0 [.p 16 [.d [3,31,36,6],.d [36,47,14,17],.d [43,5,20,17],.d [22,36,47,14],.d [23,36,47,15],.d [10,29,47,8]],.p 16 [.p 3 [.d [31,39,6],.d [18,41,4],.d [45,14,31],.d [47,2,12],.d [48,14,31],.d [4,6,9]],.d [27,4,6,25],.d [43,5,20,17],.d [22,23,40,4],.d [27,29,40,4],.d [10,27,29,40]],.d [11,16,6,8,38],.p 16 [.d [3,24,27,6],.p 24 [.d [11,28,40],.d [47,20,28],.d [23,28,40],.d [17,34,8],.d [31,17,14],.d [40,15,44]],.d [43,5,20,17],.p 22 [.d [23,28,6],.d [23,28,6],.d [11,23,28],.d [23,6,25],.d [28,29,24],.d [28,29,31]],.d [15,29,9,17],.d [10,24,28,13]],.p 42 [.d [16,35,38,41],.d [14,16,35,6],.d [2,14,16,35],.d [4,6,16,35],.d [6,14,16,35]],.p 16 [.d [3,27,31,6],.p 40 [.d [36,12,14],.d [2,13,50],.d [24,31,30],.d [17,25,39],.d [41,34,8],.d [47,5,17]],.d [43,5,20,17],.d [22,23,44,25],.p 15 [.d [2,30,26],.d [43,28,39],.d [42,4,19],.p 5 [.d [18,44],.d [9,29],.d [29,40],.d [4,29],.d [11,29]],.d [24,6,50],.d [22,31,14]],.d [9,25,29,44]]],.p 8 [.p 36 [.p 12 [.d [8,48,35],.d [13,21,32],.d [2,3,23],.d [11,5,23],.d [6,22,40],.d [13,18,21]],.d [0,25,47,17],.p 23 [.d [10,34,29],.d [8,25,46],.d [12,25,17],.p 16 [.d [3,22],.d [22,25],.d [43,5],.d [22,17],.d [10,22]],.d [24,32,49],.d [17,25,39]],.p 13 [.d [20,23,25],.d [2,20,23],.d [0,17,20],.d [48,3,17],.d [12,6,20],.p 17 [.d [28,4],.d [41,45],.d [6,23],.d [24,21],.d [16,10],.d [11,23]]],.d [45,13,23,25],.p 13 [.p 23 [.d [10,29],.d [8,25],.d [12,46],.d [16,46],.d [46,24],.d [46,17]],.d [37,23,25],.d [0,37,17],.d [37,48,3],.d [12,37,6],.d [20,37,17]]],.p 31 [.p 16 [.d [3,17,25],.d [43,3,5],.d [3,22,32],.d [3,23,15],.d [3,23,25]],.d [42,18,46,13],.d [24,30,4,44],.p 32 [.d [28,41,23],.d [43,4,17],.d [45,5,9],.d [16,4,22],.p 42 [.d [14,17],.d [2,4],.d [17,19],.d [0,17]],.d [48,17,39]],.d [25,37,47,4],.p 21 [.d [45,22,25],.d [6,25,4],.d [48,10,22],.d [25,37,17],.d [11,25,5],.d [14,25,30]]],.p 48 [.d [12,20,35,17],.p 10 [.d [12,34,17],.d [6,23,35],.d [14,12,35],.d [3,21,23],.d [11,20,4],.d [16,12,35]],.d [12,32,35,38],.p 6 [.d [12,30,34],.d [42,2,23],.d [10,12,29],.d [21,44,25],.d [5,17,25],.d [17,22,25]],.d [3,4,25,23]],.p 46 [.d [31,42,18,13],.d [35,22,17,50],.p 6 [.d [10,30,13],.d [42,2,10],.p 10 [.d [23,34],.d [14,19],.d [48,19],.d [21,3],.d [11,19],.d [16,17]],.d [48,17,19],.d [5,10,13],.d [12,22,10]],.p 36 [.d [12,30,37],.d [0,23,25],.d [25,30,37],.d [13,25,30],.d [35,45,13]],.d [45,4,39,25],.d [5,47,13,25]],.p 43 [.d [23,28,49,15],.p 19 [.d [6,23,49],.d [42,4,15],.d [35,23,49],.d [3,10,32],.d [12,28,18],.d [20,23,25]],.p 16 [.d [31,3,5],.d [5,20,23],.d [32,20,22],.d [23,5,20],.d [23,5,20]],.p 23 [.d [10,49,27],.d [0,34,36],.d [12,34,17],.d [16,32,34],.d [34,27,13],.d [34,39,17]],.d [2,23,37,44]],.p 2 [.d [18,23,9,26],.p 49 [.d [45,18,21],.d [36,18,38],.d [11,9,13],.d [9,13,18],.d [14,4,5]],.d [42,6,23,25],.d [18,23,9,40],.d [43,13,17,25],.d [12,3,17,29]],.p 14 [.d [42,23,13,25],.d [10,24,37,50],.d [18,3,23,41],.d [49,4,5,23],.p 20 [.d [48,23,44],.d [43,5,16],.d [9,21,23],.d [24,36,21],.d [4,10,11],.d [24,19,21]]]]]]
theorem checkRoot0 : check rows masks syndrome logical 7 570441730 2899563 1 tree0 = true := by
  decide +kernel
private def tree1 : Tree := .p 16 [.p 3 [.p 22 [.p 9 [.d [5,23,26,31],.d [32,13,27,49],.d [32,20,23,37],.p 32 [.d [0,17,31],.d [36,8,21],.d [47,19,27],.d [0,25,33],.d [31,0,39],.d [26,31,33]],.d [32,50,2,18],.p 3 [.d [32,50,7],.d [18,32,50],.d [32,44,45],.d [2,32,50],.d [13,32,50]],.p 16 [.d [32,44,50],.d [32,50,1],.d [5,20,32],.d [0,32,50],.d [10,32,15]]],.p 23 [.d [10,27,31,39],.d [0,26,31,39],.d [8,19,27,39],.d [50,46,12,26],.d [27,46,24,32],.d [27,46,29,32],.d [27,39,7,13]],.d [50,7,18,26,39],.p 50 [.d [37,10,14,32],.p 11 [.d [35,24,32],.d [7,39,34],.d [39,0,31],.d [39,2,31],.d [10,39,20],.d [39,5,21],.d [27,12,17]],.d [23,27,31,49],.p 23 [.d [10,27,8],.d [27,8,39],.d [27,46,19],.d [8,27,39],.d [8,27,29],.d [7,14,39]],.d [9,23,27,31],.d [23,27,49,6]],.d [26,50,28,29,31],.p 26 [.d [50,2,30,32],.d [37,6,12,32],.d [13,35,50,25],.d [13,50,31,39],.d [13,27,6,31],.d [16,13,27,32]],.p 26 [.d [50,2,21,39],.d [13,15,37,32],.d [15,35,21,23],.d [15,20,23,32],.p 15 [.p 27 [.d [28,33],.d [28,33],.d [12,33],.d [37,23],.d [28,50],.d [28,33]],.d [11,33,38],.d [19,27,39],.d [6,27,39],.d [50,33,42],.d [16,50,25]],.d [16,27,32,10]]],.p 7 [.p 20 [.d [22,23,32,44],.d [16,5,22,23],.d [43,9,23,35],.p 26 [.d [43,22,23],.d [30,43,13],.d [30,43,11],.d [22,30,43],.d [22,30,43],.d [16,22,30]],.d [27,10,22,30],.d [27,13,19,29],.p 27 [.d [43,21,23],.d [4,43,0],.d [14,43,12],.d [14,43,22],.d [14,21,33],.d [43,11,14]]],.p 31 [.p 11 [.d [35,39,18],.d [0,15,18],.d [26,18,23],.d [22,1,2],.d [20,22,4],.d [22,5,23],.d [22,17,34]],.d [4,8,22,30],.d [11,23,32,40],.d [30,11,25,43],.p 30 [.d [26,2,15],.d [32,6,11],.d [32,34,11],.d [32,34,11],.d [23,32,11],.d [20,23,32]],.p 30 [.d [26,47,21],.d [15,32,23],.d [15,32,34],.d [15,32,34],.d [15,23,32],.d [15,20,23]]],.p 31 [.p 23 [.d [34,10,32],.d [47,0,30],.d [8,19,27],.d [46,12,32],.d [27,46,24],.d [27,39,29],.d [7,27,30]],.d [18,4,23,43],.d [18,23,32,40],.p 18 [.d [30,5,25],.d [3,30,25],.d [24,30,27],.d [8,25,30],.d [11,25,30],.d [25,27,30]],.p 18 [.d [30,32,27],.d [3,30,32],.d [24,25,30],.d [8,30,47],.d [11,30,32],.d [27,30,32]],.d [22,18,30,32]],.p 22 [.d [31,9,23,43],.p 31 [.d [18,35,50],.d [35,46,50],.d [35,46,50],.d [30,35,50],.d [30,32,35],.d [22,30,32]],.d [11,26,31,23],.d [31,49,23,28],.d [31,49,6,12],.d [49,15,23,32]],.d [16,22,0,30,32],.p 22 [.d [31,1,9,17],.d [31,35,50,1],.d [11,26,31,49],.p 31 [.d [18,42,46],.d [1,4,23],.d [8,1,17],.d [8,30,1],.d [8,30,47],.d [22,8,30]],.d [6,31,1,13],.p 1 [.d [29,8,17],.d [37,48,15],.d [28,5,8],.d [16,12,39],.d [42,8,17],.d [0,43,45],.d [11,43,46]]],.p 22 [.d [31,9,14,33],.d [31,35,50,13],.d [11,26,31,49],.d [31,13,14,43],.d [6,31,12,14],.p 13 [.d [26,37,41],.d [49,9,27],.d [17,2,14],.d [0,28,14],.d [3,48,4],.d [20,29,15]]]],.p 14 [.p 1 [.d [18,23,32,37],.d [5,22,23,25],.d [16,39,41,12],.d [41,43,18,23],.p 41 [.d [26,37,0],.d [30,0,10],.d [45,0,10],.d [25,31,32],.d [25,31,32],.d [0,25,31]],.d [41,2,11,23],.d [7,41,8,27]],.p 18 [.d [29,5,31,33],.p 22 [.d [33,9,37],.d [50,32,35],.d [18,7,46],.d [26,46,38],.d [29,46,28],.d [38,46,12],.d [31,46,15]],.p 7 [.d [42,20,23],.d [31,42,11],.d [31,23,45],.d [16,31,42],.d [31,42,17],.d [14,31,42]],.d [22,25,42,23],.p 22 [.d [31,33,2],.d [9,31,42],.d [9,26,31],.d [29,9,31],.d [9,31,42],.d [9,38,42]],.d [27,22,42,17],.p 22 [.d [9,31,33],.d [31,42,46],.d [11,26,31],.d [29,31,12],.d [28,31,42],.d [12,28,38]]],.p 27 [.d [50,4,18,37],.p 10 [.d [23,38,12],.d [6,18,32],.d [25,21,48],.d [0,1,18],.d [3,9,19],.d [4,11,20],.d [16,26,17]],.d [50,23,26,18],.d [50,23,18,21],.d [50,23,37,18],.d [50,23,37,11]],.p 27 [.p 0 [.d [5,22,36],.d [23,5,22],.d [23,5,22],.d [23,42,5],.d [50,9,31],.d [1,10,18],.d [16,7,41]],.p 50 [.d [4,5,35],.d [4,22,40],.d [4,22,41],.d [0,4,22],.d [4,22,41]],.d [4,23,26,5],.d [4,23,37,5],.d [4,23,43,18],.d [4,23,5,22]],.p 7 [.d [27,13,32,35],.p 27 [.d [4,0,18],.d [23,50,31],.d [20,26,31],.d [31,11,13],.d [31,43,11],.d [31,34,13]],.d [27,31,13,45],.p 18 [.d [5,22,27],.d [22,27,32],.d [31,42,27],.d [31,42,27],.d [31,42,11],.d [27,31,42]],.d [16,18,22,0],.d [1,18,22,32]],.p 23 [.d [10,27,38,8],.d [27,8,15,24],.d [27,15,24,32],.d [50,12,24,32],.d [27,8,15,41],.d [27,8,24,29]],.d [23,18,20,21,41]],.p 22 [.p 9 [.p 5 [.d [18,23,37],.d [33,41,1],.d [16,33,31],.p 33 [.d [20,23],.d [44,10],.d [44,46],.d [32,23],.d [43,23],.d [23,44]],.d [14,33,4],.d [33,50,15],.d [33,11,12]],.d [32,45,13,27],.d [32,45,20,23],.p 32 [.d [45,50,28],.d [36,50,21],.d [43,45,47],.d [41,23,25],.d [26,31,45],.d [31,33,45]],.d [18,32,44,23],.d [3,32,44,45],.d [16,32,45,15]],.p 50 [.d [14,37,10,32],.p 12 [.d [25,36,40],.d [8,38,45],.d [16,35,1],.d [3,35,2],.d [35,5,21],.d [22,35,6],.d [18,35,32]],.d [23,27,41,44],.d [23,27,31,45],.d [9,23,27,31],.d [23,27,44,5]],.p 7 [.d [18,35,20,23],.d [18,23,32,44],.d [18,23,32,44],.d [16,18,0,6],.d [18,1,23,32],.d [14,18,13,32]],.d [26,45,11,23,31],.p 45 [.p 30 [.d [26,2,15],.d [41,17,19],.d [39,41,17],.d [23,29,41],.d [23,29,31],.d [14,31,17]],.p 49 [.d [38,2,21],.d [9,13,21],.d [33,39,21],.d [7,21,29],.d [50,43,8],.d [14,4,5]],.d [9,5,23,31],.p 32 [.d [17,35,4],.d [21,35,23],.d [28,36,31],.d [41,36,44],.d [26,28,31],.d [38,28,36]],.d [29,32,46,27],.d [29,32,0,10]],.d [38,45,6,12,13],.p 38 [.d [45,15,27,44],.d [14,45,42,44],.d [23,45,2,25],.d [11,23,45,44],.d [31,15,23,37],.d [15,23,45,44]]],.p 2 [.d [26,30,12,15,47],.p 38 [.d [10,12,31,34],.p 14 [.d [23,1,22],.d [10,23,22],.d [23,25,4],.d [7,25,13],.d [23,15,49],.d [23,25,49]],.d [15,23,11,32],.d [23,25,28,49],.p 22 [.p 23 [.d [47,0],.d [27,8],.d [50,25],.d [27,12],.d [27,30],.d [14,27]],.d [23,37,25],.d [7,18,37],.d [26,11,23],.d [23,37,49],.d [15,31,12]],.p 22 [.d [23,31,37],.d [23,31,48],.d [7,18,39],.d [26,11,23],.d [23,31,49],.d [15,12,47]]],.p 6 [.d [30,12,32,34],.d [10,12,29,31],.d [44,12,17,42],.p 41 [.d [26,12,29],.d [30,17,45],.d [1,5,22],.d [25,22,23],.d [31,32,34],.d [31,32,0]],.d [15,47,50,29],.d [16,7,0,32],.p 47 [.d [19,43,31],.d [0,32,29],.d [7,32,34],.d [23,32,20],.p 38 [.d [34,10],.d [23,32],.d [0,15],.d [22,23],.d [23,42]],.d [5,23,31]]],.p 12 [.d [25,13,17,47],.d [40,8,13,35],.d [16,39,1,13],.p 40 [.d [16,29,44],.d [27,50,4],.d [30,50,13],.d [39,31,49],.d [31,13,17],.d [50,31,13]],.d [23,27,5,22],.d [6,23,27,31],.d [13,18,40,32]],.p 43 [.d [15,39,44,27],.p 44 [.d [16,29,40],.d [12,20,33],.d [4,8,22],.d [6,17,31],.d [28,31,23],.d [31,50,0]],.d [16,32,47,22],.d [32,44,47,12],.d [27,32,44,47],.d [27,32,44,47]],.p 1 [.d [14,25,29,11],.d [37,11,23,32],.d [41,5,22,23],.d [16,39,22,27],.p 43 [.d [39,12,15],.p 12 [.d [25,40],.d [36,42],.d [36,42],.d [5,23],.d [6,11],.d [28,11]],.d [16,5,42],.d [12,32,47],.d [12,32,47]],.d [12,45,0,10],.d [7,12,17,46]],.p 18 [.d [29,5,8,27],.d [42,46,9,12],.p 7 [.d [45,8,20],.d [31,11,45],.d [31,42,45],.d [16,31,6],.d [31,1,17],.d [31,13,14]],.d [22,25,8,27],.d [11,17,31,9],.d [22,27,8,47]]],.p 4 [.p 13 [.d [26,41,23,37],.d [9,17,28,31],.d [2,22,23,40],.d [17,0,22,48],.p 12 [.d [17,28,36],.d [17,28,31],.d [16,28,48],.d [17,28,48],.d [17,28,48],.d [17,48,19]],.p 7 [.d [14,17,22],.d [14,17,22],.d [14,17,28],.d [22,14,17],.d [16,22,0],.d [22,14,48]],.d [17,22,19,20]],.p 32 [.d [0,8,21,40],.p 43 [.d [28,39,47],.d [16,47,13],.d [27,47,13],.d [36,1,19],.d [2,44,47],.d [8,47,50]],.d [45,5,9,23],.d [41,22,23,25],.d [26,31,0,33],.p 31 [.d [7,38,39],.d [18,38,39],.d [4,8,38],.d [30,38,13],.d [47,39,13],.d [38,21,39]]],.p 27 [.d [14,32,44,22],.p 12 [.d [32,40,22],.d [32,44,13],.d [16,8,39],.d [8,44,5],.p 8 [.d [21,36],.d [23,32],.d [32,44],.d [32,50],.d [32,50],.d [14,32]],.d [8,13,22]],.p 23 [.d [38,26,44],.d [0,26,47],.d [26,36,44],.d [8,26,44],.d [8,26,39],.d [14,7,26]],.d [23,28,32,37],.d [23,32,44,22],.d [17,18,32,11]],.p 27 [.d [14,31,19,48],.p 12 [.d [31,50,13],.d [8,31,13],.d [16,31,39],.d [31,48,50],.d [31,48,50],.d [13,18,32]],.d [23,26,31,48],.d [23,28,31,48],.d [23,31,43,48],.d [17,18,32,11]],.d [27,31,39,45,13],.p 14 [.d [27,31,1,13],.d [31,5,13,48],.d [27,31,5,10],.p 27 [.d [23,50,7],.d [7,26,5],.d [7,28,32],.p 7 [.d [20,32],.d [31,43],.d [31,45],.d [31,34],.d [16,31],.d [31,1]],.p 7 [.d [17,18],.d [31,17],.d [31,45],.d [18,11],.d [16,18],.d [18,1]]],.d [27,8,13,15],.d [27,13,30,32]],.p 27 [.d [14,31,11,48],.p 12 [.d [31,50,11],.d [8,31,10],.d [16,39,31],.d [5,31,48],.d [11,31,48],.d [11,13,31]],.d [23,26,31,48],.d [20,23,28,32],.d [20,23,32,11],.d [17,18,20,32]]],.p 9 [.p 10 [.p 38 [.d [14,19,31],.d [2,27,19],.d [27,15,32],.d [22,27,19],.p 27 [.d [0,4],.d [23,12],.d [26,47],.d [37,28],.p 43 [.z,.z,.z,.z,.z,.z],.d [11,18]],.d [27,31,39]],.p 23 [.d [47,0,36],.d [6,8,27],.d [12,46,32],.d [33,19,46],.d [19,27,39],.d [7,13,14]],.d [14,33,50,19],.p 23 [.d [33,37,0],.d [33,37,8],.d [50,12,33],.d [19,27,48],.d [33,19,37],.d [14,33,7]],.p 23 [.d [33,37,45],.d [0,33,37],.d [50,12,33],.d [0,19,37],.d [33,0,19],.d [14,33,0]],.d [4,23,37,11],.d [16,23,26,31]],.d [22,5,10,19,27],.d [13,32,10,27,49],.d [22,32,10,24,27],.p 22 [.d [32,44,0,46],.d [45,50,7,18],.d [50,26,44,0],.d [50,32,44,0],.d [13,50,32,44],.d [50,32,44,0]],.p 2 [.d [18,26,30,8],.d [18,32,49,10],.d [18,32,6,23],.d [13,18,32,10],.d [44,18,32,37],.d [18,32,1,23]],.p 16 [.d [44,22,32,10],.d [12,32,1,15],.d [5,20,22,32],.d [0,7,32,6],.p 22 [.d [50,26,17],.d [7,18,45],.d [32,49,11],.d [26,29,38],.d [12,13,6],.p 26 [.d [2,15],.d [13,32],.d [32,35],.d [20,25],.d [19,25]]]]]],.p 22 [.p 9 [.p 5 [.d [18,23,37,40],.p 29 [.d [33,14,25],.d [1,33,28],.d [22,1,33],.d [1,28,33],.d [1,23,28],.d [1,23,28]],.d [16,29,33,37],.p 29 [.d [1,33,14],.d [33,2,45],.d [22,28,33],.d [33,30,47],.d [23,35,37],.d [20,23,45]],.d [29,33,4,37],.d [29,33,15,37],.d [29,33,11,12]],.p 32 [.d [4,17,28,36],.d [8,13,21,33],.p 36 [.d [12,25,33],.d [40,19,37],.d [23,40,20],.d [23,40,45],.d [23,40,43],.d [23,37,40]],.d [31,36,13,33],.d [36,13,44,49],.d [33,36,13,38]],.d [32,20,23,37,40],.p 32 [.d [0,17,29,37],.d [36,8,21,33],.d [47,19,33,50],.d [31,0,25,33],.p 0 [.d [36,47,50],.d [4,23,26],.d [23,40,11],.d [13,24,28],.d [23,40,26],.d [23,40,42],.d [16,23,40]],.p 33 [.d [5,0,18],.d [44,20,0],.d [29,48,0],.d [17,24,29],.d [23,43,48],.p 23 [.d [10,29],.d [36,47],.d [0,8],.d [27,29],.d [39,0],.d [29,0]]]],.d [32,44,18,23,40],.d [3,32,10,29,40],.d [16,32,44,15,23]],.p 23 [.p 10 [.d [33,6,35,38],.d [37,14,32,34],.d [46,50,21,25],.d [46,50,29,32],.d [3,9,46,29],.d [46,50,20,32],.d [16,46,50,17]],.p 0 [.d [27,4,29,47],.d [38,40,11,15],.p 40 [.d [12,24,29],.d [36,2,17],.d [13,31,28],.d [13,24,28],.d [13,24,28],.d [13,24,50]],.d [40,29,32,44],.p 9 [.p 35 [.d [31,5],.d [11,24],.d [40,8],.d [40,19],.d [44,28],.p 40 [.z,.z,.z,.z,.z,.z]],.d [13,32,35],.d [24,32,20],.d [32,35,40],.d [3,10,32],.d [16,15,32]],.d [10,35,40,1],.d [16,35,40,6]],.p 8 [.d [36,19,21,50],.d [31,4,29,50],.d [32,44,12,29],.p 32 [.d [4,35,17],.d [35,47,49],.d [9,35,43],.d [31,19,43],.p 19 [.d [33,35],.d [4,33],.d [25,33],.d [9,35],.d [35,12],.d [35,26]],.d [19,38,43]],.d [32,35,50,1],.d [9,35,2,18],.p 32 [.d [4,17,35],.d [35,43,47],.d [9,35,5],.d [31,19,44],.d [19,33,50],.d [19,38,48]]],.d [27,46,12,29,32],.p 33 [.d [46,50,17,24],.d [29,46,50,17],.d [10,29,44,24],.d [46,29,44,24],.d [27,46,29,32],.d [46,29,32,44]],.p 46 [.d [31,50,18,42],.d [33,10,6,35],.p 36 [.d [8,37,39],.d [12,32,37],.d [9,37,40],.d [27,32,50],.d [29,32,37],.d [32,35,37]],.d [30,50,4,35],.d [30,39,47,5],.p 30 [.p 39 [.d [24,50],.d [11,35],.d [3,11],.d [16,50],.d [50,1],.d [33,50]],.d [2,19,34],.d [2,39,45],.d [2,39,7],.d [31,2,24],.d [40,1,11]]],.d [29,46,50,7,32]],.p 7 [.p 31 [.d [35,46,20,32],.d [18,35,4,23],.d [18,35,20,23],.d [18,35,40,20],.d [18,32,35,37],.d [22,18,32,35]],.p 3 [.d [50,18,26,39],.d [14,32,40,44],.d [18,23,32,40],.d [18,44,45,23],.d [18,44,45,13],.d [9,10,19,40]],.d [11,23,32,40,44],.d [18,23,32,40,44],.d [16,0,6,18,32],.p 1 [.p 8 [.d [14,17,25],.d [31,4,23],.d [35,32,12],.d [32,44,46],.d [23,32,44],.d [9,23,2],.d [18,23,32]],.d [29,37,48,17],.p 29 [.d [33,8,28],.d [5,18,23],.d [22,5,18],.d [5,18,30],.d [35,5,18],.d [5,18,23]],.d [16,29,8,40],.p 29 [.d [5,33,8],.d [6,18,43],.d [22,42,28],.d [42,30,39],.d [35,18,23],.d [42,20,23]],.d [0,29,8,10],.d [11,29,46,32]],.p 13 [.d [37,18,26,40],.p 9 [.d [49,18,36],.d [20,32,45],.d [0,32,49],.d [8,45,2],.d [3,32,49],.d [16,18,32]],.p 17 [.d [2,4,28],.d [30,32,18],.d [6,32,14],.d [23,32,44],.d [16,26,44],.d [11,27,32]],.p 0 [.d [23,36,47],.d [27,4,24],.d [40,11,14],.d [35,40,42],.d [9,40,14],.d [40,1,44]],.d [3,40,48,29],.d [22,6,40,14],.d [20,40,18,32]]],.p 11 [.p 35 [.d [7,31,20,39],.d [8,12,26,29],.d [19,24,39,44],.d [26,23,28,40],.d [26,44,23,40],.d [26,29,44,24]],.d [7,26,29,34,47],.d [0,15,29,32,49],.p 46 [.d [18,31,1,23],.p 33 [.d [18,1,6],.d [29,10,32],.d [24,29,44],.d [23,42,44],.d [23,26,32],.d [23,26,32]],.p 1 [.d [2,14,19],.d [24,29,37],.d [29,8,26],.d [16,29,8],.d [29,8,26],.d [0,10,29],.d [7,29,17]],.d [23,37,32,40],.d [23,45,2,4],.d [23,1,2,32]],.p 4 [.d [10,20,28,40],.d [0,27,32,29],.d [31,8,10,29],.d [15,32,40,44],.d [46,32,44,29],.d [3,32,40,20],.d [32,40,44,10]],.p 5 [.p 18 [.d [46,31,12],.d [3,33,14],.d [24,34,12],.d [2,9,33],.p 11 [],.d [33,19,21]],.d [1,21,23,26],.d [9,29,12,21],.d [16,20,32,23],.d [46,29,32,12],.d [4,29,12,21],.d [15,29,32,40]],.p 18 [.p 5 [.d [1,27,32],.d [9,27,45],.d [16,20,32],.d [46,27,32],.d [4,33,14],.d [15,27,32]],.d [46,27,29,31],.d [3,27,29,17],.d [24,27,29,32],.d [2,9,27,8],.d [12,29,17,49]]],.p 23 [.p 10 [.d [33,46,6,28],.d [37,50,14,32],.p 21 [.d [8,25,28],.d [32,49,44],.d [6,32,40],.d [37,27,32],.d [11,28,25],.d [14,28,20],.d [22,28,31]],.p 45 [.d [0,1,30],.d [21,49,0],.d [9,34,1],.d [29,32,34],.d [38,3,34],.d [46,32,34]],.d [3,9,19,40],.p 11 [.d [35,4,24],.d [7,4,47],.d [38,0,34],.d [46,1,34],.d [21,4,12],.d [18,27,17]],.d [16,26,17,34]],.p 38 [.d [27,14,32,44],.d [49,0,2,25],.d [11,15,32,40],.p 0 [.p 27 [.d [23,31],.d [26,31],.d [31,36],.d [37,28],.d [11,37]],.p 31 [.d [7,35],.d [18,37],.d [4,37],.d [37,32],.d [40,24],.d [22,40]],.d [28,31,36],.d [9,28,31],.d [10,28,31],.d [16,7,28]],.d [0,47,36,39],.p 0 [.d [27,3,32],.d [3,32,40],.d [3,28,40],.d [44,3,32],.d [3,28,40],.d [16,45,3]]],.p 38 [.d [27,46,8,19],.d [46,49,19,44],.d [0,11,8,19],.p 31 [.d [7,35,37],.d [18,37,42],.p 46 [.d [10,33],.d [36,47],.d [37,45],.d [37,4],.d [11,37]],.d [46,8,44],.d [46,8,25],.d [22,46,8]],.p 46 [.d [31,18,42],.d [10,33,6],.d [37,36,19],.p 45 [.d [30,4],.d [49,34],.d [32,9],.d [29,36],.p 38 [],.d [0,10]],.d [47,39,5],.d [11,2,1]],.p 3 [.d [26,39,50],.d [7,32,46],.d [14,18,32],.d [47,2,45],.d [32,46,48],.d [9,10,28]]],.p 27 [.p 50 [.d [3,26,28],.d [10,37,12],.d [14,34,12],.d [8,40,28],.d [0,9,14],.d [14,40,44]],.d [38,50,4,12],.d [38,26,36,20],.p 38 [.d [37,40,21],.d [0,11,37],.d [31,47,50],.d [37,40,21],.d [37,3,32]],.d [38,28,33,50],.p 38 [.d [11,18,40],.d [0,18,40],.d [11,37,18],.d [11,18,40],.d [11,3,28]]],.p 33 [.d [29,18,38,5],.p 38 [.d [27,14,32],.d [49,2,20],.d [0,11,15],.d [31,37,47],.d [17,20,39],.d [44,3,32]],.d [46,10,38,6],.p 26 [.d [38,17,24],.d [37,13,41],.d [50,3,17],.d [19,35,38],.d [27,20,36],.d [16,10,38]],.p 27 [.d [32,34,42],.d [38,34,4],.d [26,38,20],.d [38,34,17],.d [18,38,40]],.d [32,44,49,24]],.p 29 [.p 38 [.d [27,1,25],.d [14,1,32],.d [0,11,14],.d [14,25,47],.d [14,25,1],.d [3,25,45]],.d [33,18,38,5],.d [38,6,28,40],.p 35 [.d [7,31,36],.d [11,24,36],.d [8,12,38],.d [19,25,26],.d [34,36,38],.d [0,36,39]],.d [19,38,13,20]],.p 7 [.d [31,35,13,14],.p 3 [.d [50,26,38],.d [18,30,38],.d [14,45,13],.d [38,12,30],.d [38,30,44],.d [38,9,10]],.d [11,34,47,13],.p 38 [.d [27,49,32],.d [14,42,13],.d [11,49,0],.d [31,47,49],.d [49,42,28],.d [3,49,32]],.d [16,0,6,14],.d [8,17,38,1]]],.p 29 [.p 1 [.d [37,6,12,24],.d [28,5,23,25],.d [16,13,32,44],.d [12,6,13,32],.d [12,45,0,10],.d [11,46,2,14],.p 7 [.d [12,31,6],.d [3,43,6],.d [11,6,8],.d [12,42,49],.d [16,0,12],.d [6,12,32]]],.p 18 [.d [31,33,5,13],.d [3,14,33,41],.d [25,33,5,13],.d [9,33,2,8],.d [11,27,6,13],.p 28 [.p 17 [.d [33,41],.d [2,33],.d [13,33],.d [6,13],.d [33,1],.d [16,33]],.d [32,6,13],.d [1,32,6],.d [5,24,0],.d [27,5,13],.d [5,13,33]]],.p 2 [.d [26,12,15,30],.p 25 [.p 38 [.d [49,10],.d [14,27],.d [11,15],.d [23,31],.d [23,42],.d [3,23]],.d [12,38,40],.d [18,38,40],.d [26,12,38],.d [12,31,49],.d [16,9,15]],.p 12 [.d [25,40,17],.d [35,8,48],.d [16,1,23],.d [27,50,32],.d [2,3,23],.d [5,11,23],.d [18,23,28]],.p 13 [.d [26,40,23],.d [37,49,9],.d [37,40,23],.d [37,3,40],.d [37,7,40],.d [29,37,40]],.d [1,11,13,40],.d [3,40,23,32],.d [18,9,40,8]],.p 6 [.d [12,13,32,34],.d [33,30,10,12],.d [30,12,13,32],.d [30,44,12,13],.d [5,30,44,13],.d [16,7,44,32]],.d [6,23,35,45,40],.d [6,23,20,32,40]],.p 29 [.p 31 [.d [7,35,15,20],.d [18,46,15,21],.d [1,4,21,23],.d [44,1,14,25],.d [40,44,1,14],.d [25,32,37,23]],.p 18 [.p 33 [.d [46,15,20],.d [6,10,32],.d [46,44,15],.d [46,26,44],.d [46,27,32],.d [46,32,42]],.d [31,3,14,33],.p 31 [.d [7,25,33],.d [25,33,4],.d [25,33,5],.d [24,40,44],.d [25,24,32]],.d [31,9,33,2],.d [31,11,27,17],.d [31,12,28,33]],.p 6 [.d [31,2,19,21],.d [33,31,2,10],.p 31 [.d [7,35,2],.d [18,46,15],.d [44,42,8],.d [30,42,24],.d [25,42,17],.d [32,37,40]],.d [21,31,2,23],.d [5,31,50,2],.d [16,7,21,44]],.p 31 [.d [7,35,15,20],.d [18,42,46,21],.p 4 [.d [28,8,30],.d [27,32,0],.d [42,40,8],.d [46,15,32],.d [3,13,15],.d [5,14,39],.d [11,20,32]],.p 44 [.d [33,20,15],.d [6,17,39],.d [35,21,15],.d [2,21,24],.d [3,21,38],.d [9,21,50]],.d [25,30,44,39],.d [30,32,40,44]],.p 23 [.d [31,45,15,36],.p 31 [.d [7,45,15],.d [18,35,45],.d [35,45,15],.d [35,30,32],.d [35,40,45],.d [35,38,37]],.d [31,36,45,15],.d [12,27,31,45],.d [33,31,36,45],.d [7,13,14,45]],.p 13 [.d [23,26,31,21],.d [9,23,31,49],.d [2,23,31,21],.p 23 [.d [28,31,0],.d [36,28,31],.d [0,28,31],.d [0,12,31],.d [33,0,17],.d [13,0,14]],.d [3,23,31,15],.d [7,14,40,19]]]],.p 1 [.p 29 [.p 5 [.d [1,12,14,32],.d [9,12,14,39],.d [16,32,12,14],.d [32,40,14,22],.p 32 [.d [28,17,25],.d [4,12,33],.d [4,43,47],.d [4,41,12],.d [4,25,22],.d [4,25,33]],.p 14 [.d [27,32,6],.d [32,6,15],.d [3,32,6],.d [18,32,50],.d [18,23,32],.d [15,18,20]],.p 14 [.d [27,32,22],.d [32,50,10],.d [3,32,11],.d [18,32,13],.d [15,18,23],.d [18,20,23]]],.p 2 [.d [6,14,25,39],.p 6 [.d [30,12,32],.d [33,10,12],.d [44,12,14],.d [12,14,32],.d [5,15,23],.d [16,0,7],.p 13 [.d [26,41],.d [9,14],.d [2,17],.d [0,49],.d [3,48],.d [7,32],.d [29,14]]],.d [25,6,14,39],.d [25,44,14,22],.d [1,25,6,11],.d [3,25,6,23],.d [12,9,14,39]],.p 12 [.d [40,14,28,36],.p 25 [.d [2,14,28],.d [38,8,28],.d [18,38,24],.d [38,8,26],.d [31,48,14],.d [16,32,35]],.p 25 [.d [2,27,32],.d [27,48,10],.d [18,38,24],.d [27,35,19],.d [27,31,39],.d [16,27,32]],.d [2,3,23,28],.d [5,23,25,11],.d [22,6,23,25],.p 18 [.d [23,25,42],.d [3,23,25],.d [22,14,25],.d [14,19,39],.d [2,8,9],.d [25,27,11]]],.p 22 [.d [33,9,12,14],.d [12,14,32,46],.p 18 [.d [31,42,46],.p 3 [.d [39,50],.d [12,32],.d [7,30],.d [2,7],.d [7,12],.d [7,9]],.d [14,12,32],.d [2,9,14],.d [14,25,11],.d [14,25,28]],.p 11 [.d [39,35,14],.d [7,12,26],.d [38,0,12],.d [1,2,46],.d [4,10,12],.d [5,21,26],.d [18,27,17]],.p 6 [.p 13 [.d [26,37],.d [9,49],.d [2,40],.d [28,0],.d [3,4],.d [23,7],.d [29,14]],.d [33,30,10],.d [30,44,13],.d [30,13,25],.d [5,30,50],.d [16,7,0]],.p 12 [.d [31,14,36],.d [25,8,30],.d [23,25,27],.d [2,3,31],.d [5,11,25],.d [18,21,15]]],.p 22 [.d [23,39,9,37],.p 23 [.d [38,10,12],.d [39,0,12],.d [36,39,14],.d [27,39,25],.d [33,12,50],.d [12,39,7]],.d [18,23,35,32],.p 23 [.d [35,38,10],.d [35,45,14],.d [35,36,45],.d [27,35,45],.d [33,12,45],.d [7,12,39]],.d [6,23,35,45],.d [12,31,39,14]],.d [22,23,39,20,25]],.p 12 [.p 25 [.d [40,22,23,32],.p 40 [.d [27,0,4],.d [2,10,13],.d [31,10,30],.d [24,49,10],.d [24,10,21],.d [24,5,10]],.d [40,48,18,23],.d [24,48,19,22],.d [24,48,22,36],.d [16,24,32,22]],.p 8 [.p 36 [.d [0,21,39],.d [23,9,21],.d [23,20,22],.d [29,21,24],.d [23,35,21],.d [1,23,35]],.d [31,44,4,23],.p 32 [.d [4,17,22],.d [22,24,43],.d [19,5,22],.d [25,31,39],.d [19,22,24],.d [48,19,22]],.p 23 [.d [32,10,22],.d [36,32,0],.d [12,27,32],.d [32,50,49],.d [29,24,32],.d [14,32,7]],.d [1,23,32,22],.d [23,32,2,18],.d [14,32,15,35]],.p 27 [.p 14 [.d [48,22,24],.d [3,37,18],.d [37,48,50],.d [23,37,48],.d [8,37,48],.d [24,37,48]],.d [40,48,0,22],.d [36,48,22,24],.p 48 [.d [20,44,22],.d [25,10,22],.d [21,38,24],.d [21,39,41],.d [21,39,42],.d [3,4,21]],.p 37 [.d [48,9,34],.d [22,33,34],.d [14,22,33],.d [36,22,33],.d [22,33,34],.d [22,33,2]],.d [37,48,11,17]],.d [3,23,2,22,32],.d [23,48,5,11,37],.p 23 [.p 48 [.d [44,10,13],.d [25,21,13],.d [10,13,34],.d [10,32,38],.d [6,32,38],.d [3,6,32]],.d [36,47,0,39],.d [8,48,19,37],.p 48 [.d [44,13,32],.d [25,10,21],.d [33,38,13],.d [47,33,13],.d [6,32,39],.d [3,6,32]],.d [29,24,48,37],.p 14 [.d [27,24,38],.d [10,24,50],.d [3,24,37],.d [5,24,37],.d [8,37,39],.d [24,21,7]]],.p 22 [.d [23,48,9,28],.d [23,35,37,48],.d [23,37,48,45],.d [11,23,37,48],.d [29,37,48,24],.d [18,21,23,15]]],.p 5 [.p 29 [.d [2,6,23,28],.p 12 [.d [25,40,23],.d [48,8,35],.d [27,32,50],.d [2,3,23],.d [5,23,11],.d [22,6,23],.d [28,23,41]],.p 22 [.d [28,9,30],.d [28,33,30],.d [28,33,7],.d [18,33,30],.d [6,18,13],.d [12,31,33]],.d [22,23,28,41],.d [22,23,28,20]],.p 9 [.d [33,37,12,45],.p 22 [.d [12,39,41],.d [18,7,36],.d [45,11,13],.d [29,49,12],.d [28,45,6],.d [12,13,31]],.d [22,24,20,41],.d [22,44,0,39],.d [18,2,8,39],.d [3,22,10,19],.d [16,22,25,23]],.p 16 [.d [32,0,6,7],.d [9,25,15,23],.p 32 [.d [4,12,26],.d [17,28,10],.d [17,28,10],.d [25,17,28],.d [17,28,10],.d [17,26,28]]],.p 32 [.p 40 [.d [25,4,17],.d [12,0,17],.d [4,12,41],.d [4,12,17],.d [4,12,17],.d [4,12,17]],.d [28,40,8,47],.p 28 [.d [40,15,23],.d [43,24,0],.d [43,21,39],.d [29,43,40],.d [43,22,39],.d [43,18,39]],.d [25,28,31,23],.p 28 [.d [43,40,47],.d [24,41,12],.d [21,27,37],.d [29,33,41],.d [22,39,41],.d [18,19,33]],.d [28,40,47,46]],.p 14 [.p 27 [.d [40,32,0],.d [4,22,41],.d [4,12,23],.d [4,12,23],.d [4,12,23],.d [4,12,23]],.d [32,37,10,12],.d [3,18,32,23],.p 32 [.d [41,7,12],.d [4,28,41],.d [4,28,41],.d [4,25,28],.d [41,4,28],.d [41,4,28]],.d [23,32,15,49],.d [20,23,32,22]],.p 32 [.p 4 [.d [40,27,0],.d [31,44,8],.p 6 [.d [12,17],.d [29,2],.d [19,33],.d [44,19],.d [17,19],.d [16,0],.d [17,19]],.d [15,45,46],.d [3,15,48],.d [15,20,6]],.d [28,6,8,36],.p 28 [.d [47,19,22],.d [43,15,39],.d [43,15,39],.d [29,43,15],.d [43,15,39],.d [43,15,18]],.d [25,28,31,6],.p 28 [.d [43,41,12],.d [15,33,41],.d [15,27,37],.d [29,15,33],.d [15,33,41],.d [15,18,33]],.p 28 [.d [39,43,41],.d [15,41,12],.d [15,27,37],.d [29,15,41],.d [15,41,44],.d [15,18,48]]],.p 32 [.p 4 [.d [40,27,0],.d [31,44,8],.d [15,17,19],.p 45 [.d [46,21],.d [17,41],.d [17,41],.d [29,17],.d [44,3],.d [1,0]],.d [3,48,11],.d [20,39,10]],.d [28,8,11,36],.d [21,43,47,19],.p 21 [.d [25,28,31],.d [6,17,25],.d [28,31,48],.d [25,27,31],.d [14,25,28],.d [25,28,11]],.d [21,33,41,11],.d [21,41,11,23]]],.p 12 [.d [25,40,22,23,42],.p 36 [.d [48,22,23,43],.d [8,32,0,22],.d [8,32,13,35],.d [8,27,32,20],.p 29 [.d [5,8,48],.d [8,32,6],.d [8,28,42],.d [8,22,32],.d [23,20,22]],.d [8,32,35,37]],.p 27 [.d [14,36,22,39],.d [40,36,42,22],.d [42,20,22,39],.d [36,28,42,50],.d [36,42,22,34],.d [36,42,43,11]],.d [3,23,2,22,32],.d [5,23,11,21,42],.p 23 [.d [36,6,38,43],.p 47 [.d [0,19,39],.d [11,32,34],.d [24,32,43],.d [31,37,38],.d [5,40,42],.d [48,41,43]],.p 36 [.d [21,13,39],.d [8,32,6],.d [8,27,13],.d [8,29,32],.d [8,13,32]],.d [36,24,6,43],.p 29 [.d [5,36,33],.p 36 [.d [8,21],.d [2,32],.d [27,2],.d [29,2],.d [2,32]],.d [22,36,6],.d [6,35,13],.d [36,6,42]],.d [36,14,39,6]],.p 22 [.d [23,28,9,42],.d [23,28,50,18],.d [23,28,42,45],.d [11,23,28,26],.p 29 [.d [5,23,42],.d [18,6,23],.d [18,36,19],.d [18,23,35],.d [18,23,39]],.p 28 [.d [18,21,23],.d [18,21,23],.d [13,15,18],.d [27,37,15],.d [21,35,15]]]],.p 0 [.d [36,10,22,39,47],.p 23 [.d [27,40,4,22],.d [10,27,40,8],.d [10,40,22,32],.d [27,10,12,24],.d [27,29,10,12],.d [27,10,12,39]],.p 23 [.p 11 [.d [24,12,32],.d [39,47,7],.d [34,39,12],.d [1,22,34],.d [10,4,22],.d [5,22,34],.d [27,22,39]],.p 10 [.d [38,6,8],.d [14,37,11],.d [25,46,48],.d [3,46,8],.d [4,38,12],.d [16,11,19]],.d [27,10,15,32],.d [10,12,24,38],.d [29,10,12,15],.d [10,12,38,7]],.p 23 [.d [24,28,13,45],.d [10,24,28,13],.d [27,10,24,13],.p 10 [.d [12,46,17],.d [12,14,33],.d [12,33,17],.d [3,19,33],.d [4,11,33],.d [16,12,33]],.d [24,29,10,12],.d [24,10,12,7]],.p 23 [.p 38 [.d [27,14,22],.d [42,25,22],.d [28,29,41],.d [42,22,41],.d [42,22,41],.d [42,3,22]],.d [10,41,42,8],.d [27,10,41,22],.d [24,10,12,41],.d [29,10,12,41],.d [10,12,39,41]],.p 23 [.d [38,9,12,34],.d [10,44,12,32],.d [27,10,44,22],.d [24,10,12,44],.d [29,10,12,44],.d [10,12,39,44]],.p 16 [.d [5,23,43,20],.d [9,15,23,25],.d [23,6,26,45]]],.p 2 [.p 11 [.d [24,12,26,46],.d [39,7,12,34],.p 0 [.d [36,39,47],.d [23,40,4],.d [24,28,13],.d [23,35,41],.d [23,44,9],.d [16,7,39]],.d [15,12,30,32],.d [10,15,12,20],.d [5,22,26,23],.d [12,15,26,30]],.p 25 [.p 36 [.d [40,8,11],.d [0,32,22],.d [23,32,40],.d [23,26,40],.d [29,32,40],.d [23,32,37]],.d [10,12,32,49],.d [12,24,32,34],.d [12,26,38,46],.d [12,31,41,39],.d [16,12,15,32]],.p 29 [.d [5,42,22,23],.p 28 [.d [38,4,6],.d [15,32,12],.d [0,24,32],.d [27,32,37],.d [32,44,11],.d [18,32,6]],.p 22 [.d [30,33,9],.d [30,42,11],.d [18,30,32],.d [26,30,49],.d [11,30,42],.d [6,11,31]],.d [22,23,39,42],.d [22,23,39,42]],.p 40 [.p 25 [.d [10,36,48],.d [24,36,18],.d [26,19,35],.d [31,36,41],.d [16,15,32]],.p 0 [.d [36,12,4],.d [12,15,38],.d [11,23,28],.d [42,11,13],.d [11,13,44],.d [16,6,11]],.d [12,24,30,31],.d [12,49,17,46],.d [12,39,41,34],.d [5,39,13,17]],.d [37,43,44,11,23],.p 3 [.p 26 [.d [37,13,41],.d [49,23,32],.d [25,11,22],.d [11,22,36],.d [42,11,22],.d [16,10,17]],.p 43 [.d [15,28,30],.d [39,7,19],.d [16,39,5],.d [39,27,47],.d [39,47,50]],.d [14,39,41,18],.p 44 [.d [38,45,20],.d [31,39,8],.d [6,17,38],.d [28,45,11],.d [0,39,50]],.p 13 [.d [26,37,41],.d [36,39,9],.d [0,24,28],.d [12,6,39],.d [14,7,39],.d [29,48,4]],.d [10,39,9,19]],.p 12 [.d [25,40,36,11],.d [48,9,11,23],.d [8,27,9,39],.d [5,8,22,39],.d [6,8,11,13],.d [8,11,28,9]]],.p 7 [.d [31,12,17,20,39],.p 3 [.p 43 [.d [39,28,8],.d [8,17,22],.d [16,5,20],.d [27,32,22],.d [2,32,37],.d [32,12,30]],.d [14,39,41,12],.p 39 [.d [11,24,35],.d [28,45,8],.d [29,43,12],.d [43,23,30],.d [43,23,30],.d [43,23,30]],.d [2,39,22,47],.p 12 [.d [25,36,39],.d [35,43,4],.d [48,8,27],.d [48,5,8],.d [48,8,17],.d [48,8,13]],.d [10,12,39,9]],.p 11 [.p 24 [.d [20,35,9],.d [0,28,8],.d [35,47,33],.d [17,23,25],.d [31,17,23],.d [14,17,34]],.d [0,39,8,17],.d [39,8,17,34],.d [10,20,22,39],.d [5,22,39,8],.p 12 [.d [22,25,27],.d [35,27,39],.d [8,22,39],.d [3,27,2],.d [27,8,39],.d [22,27,8]]],.p 45 [.p 30 [.d [2,41,15],.d [34,6,8],.d [29,41,8],.d [31,23,39],.d [23,37,39],.d [14,20,39]],.d [17,34,8,39],.d [5,17,8,39],.d [29,17,35,36],.d [3,17,8,38],.p 17 [.p 28 [.d [39,43],.d [0,24],.d [21,27],.d [29,22],.d [34,35],.p 46 [.z,.z,.z,.z,.z,.z]],.d [32,2,4],.d [32,44,46],.d [32,4,24],.d [16,32,4],.d [11,32,23]]],.p 22 [.d [37,42,48,9],.d [35,46,17,49],.d [11,42,48,23],.d [29,28,48,49],.d [42,48,49,17],.d [31,12,49,15]],.d [16,0,22,8,39],.p 14 [.d [42,22,27,8],.d [10,22,8,39],.d [3,18,22,41],.p 5 [.d [18,29,49],.d [45,22,8],.d [16,43,20],.d [22,32,40],.d [6,32,49],.d [11,32,13]],.p 22 [.d [37,24,12],.d [24,46,50],.d [11,49,26],.d [29,24,38],.d [6,24,32],.d [31,12,13]],.d [8,20,22,30]]]],.p 5 [.p 29 [.p 1 [.d [14,22,25,43],.d [5,18,20,23],.p 14 [.d [27,22,25],.d [37,42,10],.d [3,41,20],.d [5,18,4],.d [18,13,32],.d [18,23,15],.d [18,23,21]],.d [43,0,10,18],.d [43,11,14,25],.d [43,14,17,22]],.d [2,6,20,23,32],.p 18 [.d [31,42,23,28],.d [3,14,28,33],.d [22,7,28,38],.d [25,20,23,28],.d [2,8,9,28],.p 27 [.d [14,42,11],.d [38,40,4],.d [12,38,17],.d [23,11,28],.d [20,23,32],.d [20,23,28]],.d [12,19,33,38]],.p 22 [.p 39 [.d [9,11,30],.d [28,9,30],.d [3,20,32],.d [38,43,9],.d [33,40,9],.d [32,18,20]],.d [33,18,30,35],.p 33 [.d [39,44,7],.d [6,20,39],.d [23,20,39],.d [20,39,42],.d [20,32,34],.d [20,32,40]],.p 18 [.d [31,33,11],.d [3,14,33],.d [25,33,11],.d [2,9,33],.d [27,39,17],.d [11,28,33]],.d [6,12,39,13],.d [18,33,15,21]],.p 22 [.d [23,9,35,37],.d [23,18,20,32],.p 23 [.d [33,35,38],.d [33,35,47],.d [33,35,36],.d [12,27,50],.d [35,36,17],.d [33,14,35]],.d [18,23,35,45],.d [6,12,45,13],.d [18,23,35,45]],.p 22 [.p 23 [.d [38,9,34],.d [36,0,18],.d [8,13,46],.d [12,27,9],.d [33,19,13],.d [14,19,7]],.d [23,35,18,32],.p 23 [.d [33,38,7],.d [33,36,45],.d [33,45,7],.d [12,27,45],.d [19,45,7],.d [33,14,19]],.d [18,23,26,43],.p 6 [.d [12,30,33],.d [12,46,10],.p 33 [.d [20,12],.d [44,12],.d [23,44],.d [23,44],.d [23,39]],.d [33,12,41],.d [5,33,18],.d [16,33,7]],.d [13,18,33,15]]],.p 1 [.p 29 [.d [2,6,14,28],.p 14 [.d [27,42,25],.d [38,20,41],.d [3,18,20],.d [5,38,41],.d [38,41,7],.d [23,41,15],.d [23,41,21]],.d [22,28,14,25],.d [22,23,28,20],.d [22,23,28,25]],.p 20 [.p 31 [.d [18,23,32],.d [44,4,7],.d [40,7,28],.d [24,7,37],.d [24,32,41],.d [24,32,37]],.p 33 [.d [44,23,32],.d [22,37,23],.d [22,37,17],.d [22,23,24],.d [22,23,24],.d [22,23,24]],.d [48,9,23,28],.d [24,27,48,22],.d [24,48,22,43],.d [29,24,48,19],.d [14,48,22,30]],.p 20 [.d [31,7,28,36],.d [33,44,48,36],.p 24 [.d [35,39,9],.d [0,13,32],.d [33,28,36],.d [18,23,25],.d [31,23,28],.d [14,28,8]],.p 27 [.d [14,22,32],.d [40,42,22],.d [12,42,50],.d [23,37,42],.d [33,43,34],.d [18,23,11]],.d [36,4,10,11],.p 29 [.d [36,2,6],.p 36 [.d [42,8],.d [12,25],.d [32,0],.d [9,23],.d [29,13],.d [13,32]],.d [22,28,36],.d [22,23,28]],.p 14 [.d [27,36,22],.d [10,36,42],.d [3,18,36],.d [5,4,36],.d [7,13,21],.d [24,36,41]]],.p 43 [.d [39,0,10,22],.p 28 [.d [32,0,10],.d [24,10,13],.d [0,37,19],.d [29,0,10],.d [0,22,10],.d [0,12,18]],.d [3,28,7,30],.d [27,32,10,22],.d [28,2,10,41],.d [28,8,10,41]],.p 43 [.d [39,2,20,22],.d [28,2,11,23],.d [3,28,7,30],.d [27,32,2,22],.d [28,11,23,41],.d [2,28,11,23]],.p 43 [.d [39,7,8,17],.d [28,7,8,41],.d [3,28,8,20],.p 7 [.d [27,31,33],.d [11,28,33],.d [18,20,32],.d [20,22,32],.d [16,0,20],.d [14,22,32]],.d [2,7,28,41],.p 7 [.d [28,31,23],.d [11,28,47],.d [18,20,32],.d [20,22,32],.d [16,0,20],.d [14,22,32]]]],.p 9 [.p 33 [.p 44 [.d [31,4,8],.d [6,17,21],.d [28,23,35],.d [2,23,45],.d [3,37,23],.d [9,37,43]],.d [20,6,23,37],.p 20 [.d [31,7,35],.d [9,17,37],.d [24,27,26],.d [10,24,4],.d [29,24,17],.d [24,17,43]],.d [32,20,23,37],.d [20,23,37,45],.d [20,23,40,43]],.p 22 [.d [13,35,43,46],.p 18 [.d [31,46,13],.d [3,41,14],.d [7,24,25],.d [9,2,7],.p 27 [.d [14,42],.d [40,0],.d [12,50],.d [23,11],.d [20,23],.d [33,34]],.d [12,28,7]],.d [45,11,13,43],.p 29 [.d [1,28,49],.d [28,45,2],.d [28,45,20],.d [23,28,49],.d [45,23,28]],.d [12,45,6,20],.d [13,31,45,15]],.p 22 [.p 23 [.d [10,24,38],.p 36 [.d [32,0],.d [12,40],.d [20,27],.d [29,0],.d [35,37],.d [1,35]],.d [47,8,45],.d [12,27,46],.d [33,47,50],.d [29,24,46],.d [13,46,50]],.p 18 [.d [31,46,42],.d [3,41,14],.p 7 [.d [20,31],.d [3,23],.d [43,11],.d [34,42],.d [16,34],.d [1,34],.d [13,14]],.d [9,24,2],.d [24,27,7],.d [12,24,7]],.d [45,11,23,26],.p 29 [.d [1,28,14],.d [28,45,2],.d [28,45,47],.p 23 [.d [28,36],.d [28,38],.d [36,28],.d [36,28],.d [33,36],.d [36,7]],.d [20,45,13]],.d [12,13,45,6],.d [31,45,15,23]],.p 20 [.p 22 [.d [31,0,43],.d [18,35,50],.d [7,31,35],.d [29,7,28],.d [7,12,31],.d [7,35,50]],.d [33,22,0,48],.d [44,22,27,36],.p 44 [.d [31,0,8],.d [4,22,10],.d [4,22,10],.d [4,22,37],.d [3,22,0]],.d [29,44,13,19],.d [44,22,0,14]],.p 18 [.d [20,22,2,8],.d [3,20,22,41],.p 20 [.d [31,2,23],.d [33,44,7],.d [7,27,36],.d [7,2,4],.d [29,7,19],.d [7,2,21]],.d [22,20,24,45],.d [22,20,45,2],.d [22,20,45,2]],.p 3 [.p 20 [.d [22,39,10],.d [33,44,22],.d [22,27,36],.d [22,39,19],.d [29,10,13],.d [10,19,22]],.p 20 [.d [22,10,19],.d [33,44,7],.d [7,26,27],.d [7,4,30],.d [29,7,10],.d [7,10,19]],.d [18,20,41,43],.d [44,22,10,19],.d [2,12,20,45],.d [13,43,45,48]],.d [16,20,22,23,25]],.p 32 [.p 28 [.d [39,15,17,20],.d [40,43,20,22],.p 27 [.d [40,43,14],.d [0,43,17],.d [40,4,43],.d [40,4,23],.d [40,4,23],.d [40,43,4]],.d [29,40,43,38],.d [22,40,43,20],.d [12,18,43,4]],.p 40 [.d [12,20,25,43],.d [4,27,0,22],.d [17,36,2,22],.p 31 [.d [36,7,21],.d [18,20,23],.d [4,36,44],.d [32,8,20],.d [8,20,22],.p 8 [.d [12,20],.d [20,15],.d [46,20],.d [1,17],.d [18,46],.d [46,20]]],.d [33,36,39,8],.d [36,41,8,21]],.p 40 [.p 12 [.d [8,36,22],.d [27,19,22],.d [47,3,2],.d [5,21,23],.d [23,6,20],.d [28,18,23]],.d [4,27,0,22],.p 17 [.d [41,45,2],.d [21,44,6],.d [33,2,13],.d [1,8,7],.d [16,23,2],.d [27,18,11]],.p 31 [.d [7,19,24],.d [18,20,23],.d [4,8,44],.d [32,20,25],.d [47,46,38],.d [20,46,15]],.d [33,39,19,49],.p 41 [.d [13,26,34],.d [17,30,45],.d [3,18,14],.d [32,31,25],.d [0,19,22],.d [47,6,48]]],.d [31,41,43,23,25],.p 33 [.d [9,40,43,23],.d [22,40,43,47],.d [20,22,40,43],.d [17,20,22,43],.d [20,22,23,40],.d [43,20,22,23]],.p 39 [.d [40,43,47,22],.d [28,40,47,15],.d [43,26,40,47],.d [29,43,40,47],.p 33 [.d [43,9,23],.d [43,22,23],.d [43,20,22],.d [43,17,20],.d [23,20,22]],.d [40,43,23,45]]],.p 32 [.p 28 [.d [39,14,17,22],.d [43,0,13,24],.p 27 [.d [43,17,20],.d [4,40,0],.d [12,14,43],.d [14,43,17],.d [14,33,34],.d [43,14,11]],.d [29,43,17,38],.d [22,43,14,17],.d [12,18,43,20]],.p 4 [.d [40,27,0,8],.d [31,44,14,36],.d [8,20,22,42],.d [8,39,45,20],.d [3,8,13,21],.d [8,10,11,36]],.p 4 [.d [40,27,47,19],.p 8 [.d [12,31,44],.d [31,44,14],.d [43,19,23],.d [1,17,19],.d [9,18,23],.d [19,23,31]],.p 47 [.d [0,36,14],.d [23,11,42],.d [9,23,42],.d [31,23,37],.d [20,23,41],.d [3,12,20]],.d [19,39,45,47],.p 3 [.d [39,19,47],.d [43,19,47],.d [18,41,20],.d [44,45,14],.d [12,14,2],.d [47,14,22]],.d [19,47,14,22]],.d [4,41,43,22,23],.p 4 [.d [40,27,0,22],.d [31,8,33,26],.p 19 [.d [33,14,26],.d [8,33,26],.d [23,25,43],.d [3,9,23],.d [28,12,18],.d [29,26,33]],.d [33,42,45,26],.d [3,33,42,13],.p 33 [.d [9,42,11],.d [20,44,22],.d [46,43,6],.d [10,22,42],.d [27,10,22],.d [40,39,10]]],.p 4 [.d [40,27,0,22],.d [31,8,39,44],.d [19,39,42,22],.d [43,45,46,14],.p 39 [.d [3,11,13],.d [28,3,15],.d [43,26,14],.d [3,29,49],.d [40,3,33]],.d [39,48,14,22]]],.p 32 [.p 4 [.d [40,27,0,22],.d [28,31,6,8],.d [28,6,20,23],.d [15,45,46,20],.d [3,15,6,20],.p 15 [.d [28,2,10],.p 39 [.d [6,23],.d [3,11],.d [29,11],.d [32,11],.d [40,11]],.d [28,43,6],.d [28,8,11],.d [16,28,9],.d [28,31,11]]],.p 6 [.d [8,20,22,34],.d [29,2,21,42],.d [33,46,10,15],.d [17,44,15,36],.d [21,41,47,8],.d [16,21,0,7],.p 12 [.d [40,21,8],.d [21,36,50],.d [8,21,36],.d [47,2,3],.p 5 [],.d [21,8,36]]],.p 47 [.d [36,0,19,22],.p 23 [.d [6,11,50],.d [8,34,46],.d [12,27,7],.d [17,19,33],.d [29,34,39],.d [14,19,11]],.p 9 [.d [23,6,15],.d [36,22,23],.d [0,22,23],.d [8,18,2],.d [3,22,23],.d [16,19,22]],.d [20,23,6,15],.d [20,23,41,15],.d [3,6,20,23]],.d [31,41,43,23,25],.p 33 [.d [9,43,6,23],.d [22,43,23,48],.d [20,22,43,23],.p 6 [.d [17,19,22],.d [29,17,43],.d [44,20,22],.d [17,47,22],.d [16,20,22],.d [17,12,20]],.d [6,20,23,15],.d [40,43,6,20]],.p 39 [.d [43,6,11,23],.d [28,6,20,23],.d [43,15,6,20],.d [29,43,15,48],.d [33,40,15,49],.d [4,43,23,45]]],.p 12 [.p 40 [.d [4,27,0,22],.p 32 [.d [4,28,2],.d [17,2,13],.d [17,36,2],.d [17,31,36],.d [17,25,36],.d [17,25,36]],.d [31,11,23,43],.d [32,49,20,23],.p 32 [.d [4,17,28],.d [41,50,11],.d [21,36,41],.d [31,36,50],.d [33,41,21],.d [39,41,21]]],.p 32 [.p 4 [.d [40,27,0],.d [28,31,11],.d [8,28,11],.d [8,28,45],.d [3,8,28],.d [8,28,48]],.p 36 [.d [47,0,22],.d [9,23,49],.d [23,11,43],.d [29,45,11],.d [20,23,22],.d [1,20,23]],.d [8,21,47,35],.d [8,21,41,11],.d [8,21,33,11],.d [8,21,39,38]],.p 27 [.p 14 [.d [1,29,25],.d [32,10,22],.d [50,18,32],.d [23,50,32],.d [50,15,32],.d [50,32,11]],.d [40,4,0,21],.p 32 [.d [4,28,36],.p 8 [.d [4,31],.d [23,46],.p 49 [.z,.z,.z,.z,.z,.z],.d [1,50],.d [50,18],.d [14,15]],.d [36,21,50],.d [36,21,41],.d [36,21,33],.d [36,21,26]],.p 20 [.d [28,31,50],.d [28,33,48],.d [9,28,47],.p 4 [.d [50,17],.d [28,31],.d [28,32],.d [28,32],.d [28,32]],.d [29,11,32],.d [14,21,11]],.p 20 [.d [21,33,35],.d [21,50,11],.d [33,21,47],.d [4,33,21],.d [29,33,11],.d [14,33,11]],.d [18,20,32,50]],.d [3,23,32,2,20],.p 6 [.p 23 [.d [32,10,13],.d [47,36,0],.d [8,34,46],.d [19,33,11],.d [29,32,34],.d [14,19,34]],.p 29 [.d [1,14,25],.d [22,2,23],.d [2,32,20],.d [23,2,32],.d [23,2,32]],.p 23 [.d [32,34,46],.d [47,10,33],.d [8,10,33],.d [46,10,32],.d [29,33,46],.d [33,46,10]],.d [23,32,44,11],.p 47 [.d [19,21,41],.d [32,43,0],.d [23,32,43],.d [23,32,9],.d [23,32,11]],.d [16,21,23,11]],.p 18 [.d [22,23,32,20],.d [3,14,22,32],.d [23,28,45,11],.d [22,23,25,20],.d [22,2,8,20],.d [22,27,23,32]]]],.p 0 [.p 6 [.p 7 [.p 20 [.d [31,19,33],.d [31,9,34],.d [27,31,19],.d [31,36,10],.d [29,31,13],.d [19,31,36]],.p 3 [.d [39,19,22],.d [43,14,18],.p 43 [.d [39,44],.d [44,22],.d [19,27],.d [1,19],.d [19,32],.d [44,19]],.p 12 [.d [40,43],.d [35,43],.d [23,27],.d [5,36],.d [6,36],.d [18,36]],.d [43,4,13],.d [43,9,10]],.p 30 [.d [2,15,26],.d [11,19,36],.d [23,29,39],.d [31,40,11],.d [11,19,37],.d [20,14,21]],.p 30 [.d [34,47,15],.d [34,47,17],.d [23,29,39],.d [31,34,19],.p 34 [.d [23,45],.d [47,18],.d [45,24],.d [43,45],.d [45,18],.d [40,45]],.d [20,34,14]],.d [22,30,34,47],.d [1,22,30,34],.d [23,22,47,14]],.p 29 [.d [1,14,22,25],.d [5,2,7,33],.d [2,7,28,36],.d [23,22,30,39],.p 22 [.d [33,2,7],.d [2,7,32],.d [18,35,32],.d [7,45,2],.d [6,7,12],.d [7,45,2]],.d [19,20,22,2]],.p 7 [.p 20 [.d [31,10,35],.d [31,33,10],.d [27,31,10],.d [31,33,36],.d [29,10,31],.d [10,30,33]],.d [3,30,43,22],.p 34 [.d [23,11,32],.d [10,22,32],.d [10,18,24],.d [43,10,27],.d [10,33,35],.d [10,33,36]],.d [47,10,18,36],.d [22,42,47,10],.d [1,22,47,8],.d [23,22,47,14]],.p 44 [.p 20 [.d [31,33,35],.d [7,33,21],.d [7,27,26],.d [7,10,33],.d [29,7,19],.d [7,33,36]],.p 31 [.d [20,8,22],.d [7,46,21],.d [7,40,21],.d [7,4,21],.d [7,32,37],.d [7,32,15]],.d [34,17,22,36],.p 2 [.d [30,15,26],.d [43,17,21],.d [40,43,13],.d [1,46,11],.d [3,12,17],.d [8,47,18]],.d [3,17,21,38],.d [0,7,9,21]],.p 7 [.p 20 [.d [44,33,36],.d [47,48,9],.d [27,31,48],.d [10,31,36],.d [29,19,31],.d [21,30,14]],.d [3,30,43,22],.d [47,34,11,36],.p 18 [.d [29,5,33],.d [31,42,46],.d [3,14,32],.d [34,24,25],.d [2,41,8],.d [11,17,27],.d [12,19,41]],.p 22 [.d [33,9,37],.d [35,46,32],.p 11 [.d [35,39],.d [0,15],.d [46,1],.d [20,10],.d [5,12],.d [17,18]],.d [29,42,49],.d [6,12,42],.d [31,21,15]],.d [1,17,22,8],.d [23,22,48,14]],.d [5,7,15,36,50],.p 12 [.p 40 [.d [0,27,47],.p 2 [.d [15,17],.d [17,47],.d [44,17],.d [1,46],.d [12,3],.d [47,17]],.d [13,30,31],.d [13,33,39],.d [13,34,50],.d [5,13,46]],.p 36 [.d [21,47,13],.d [8,32,35],.d [8,13,27],.d [29,8,32],.d [8,13,30],.d [1,13,32]],.d [23,27,47,50],.p 2 [.d [3,15,36],.d [3,25,36],.d [40,3,17],.d [44,13,43],.d [1,3,46],.p 3 [.d [50,13],.d [30,43],.d [7,36],.d [44,7],.d [48,8],.d [13,8]]],.p 5 [.d [29,47,21],.d [47,1,21],.d [47,21,13],.d [40,21,46],.d [47,21,4]],.d [47,36,18,28]]],.p 23 [.d [27,40,4,6,7],.d [27,40,4,6,7],.p 12 [.d [36,4,6,7],.d [40,8,6,35],.d [40,3,6,32],.d [40,4,6,7],.p 40 [.d [2,4,7],.d [13,31,30],.d [13,39,33],.d [13,34,32],.d [5,47,13]],.d [40,6,22,4]],.d [27,40,4,6,7],.p 27 [.p 29 [.d [1,38,40],.d [5,33,38],.d [14,38,40],.d [6,14,39],.d [38,6,14],.d [38,6,14]],.d [20,36,39,6],.d [29,39,7,21],.p 29 [.d [1,14,33],.d [5,34,39],.d [33,34,43],.d [33,38,28],.d [33,36,34],.d [20,6,39]],.p 17 [.d [28,40,6],.d [4,29,32],.d [4,29,30],.d [40,4,21],.d [40,1,4],.d [16,40,4]]],.p 27 [.d [38,40,4,6],.d [14,36,6,26],.d [14,40,6,28],.d [14,33,34,43],.p 14 [.d [29,1,40],.d [10,37,40],.d [3,17,11],.d [5,17,22],.d [4,18,40],.d [20,17,18]]]],.p 23 [.p 6 [.d [7,10,15,32],.d [29,34,2,10],.d [34,15,32,46],.d [10,34,15,32],.d [10,34,15,32],.d [5,10,34,22],.d [10,12,15,34]],.p 38 [.d [27,6,7,32],.p 2 [.d [6,7,25],.d [15,29,7],.d [40,6,7],.d [6,43,11],.d [1,6,32],.d [3,6,11],.d [6,11,9]],.d [29,7,15,32],.p 22 [.d [31,47,33],.d [31,37,47],.d [31,37,47],.d [7,37,6],.d [7,12,37],.d [6,7,37]],.d [22,39,8,19],.d [3,22,32,44]],.d [27,12,7,15,32],.p 38 [.d [27,6,7,24],.d [2,7,24,32],.d [29,7,15,32],.p 22 [.d [31,47,17],.d [31,33,37],.d [31,33,37],.d [7,33,37],.d [12,7,33],.d [6,7,37]],.d [22,39,17,48],.d [3,22,32,44]],.p 29 [.p 1 [.d [24,38,6],.d [5,38,7],.d [36,38,43],.d [0,10,38],.d [38,46,7],.d [8,11,38]],.d [5,33,38,7],.p 38 [.d [27,14,39],.d [25,39,42],.d [29,2,39],.d [2,22,39],.d [2,22,42],.d [39,2,22]],.p 6 [.d [19,34,39],.d [33,10,30],.d [17,39,44],.d [30,39,47],.d [5,30,39],.d [12,22,30]],.d [38,6,36,7],.p 38 [.d [27,6,14],.d [2,6,20],.d [6,20,39],.p 6 [.d [20,22],.d [19,33],.d [19,17],.d [19,20],.d [5,19],.d [12,15]],.d [39,6,20]]],.p 38 [.p 27 [.d [20,36,6],.d [6,11,28],.d [33,34,43],.d [17,15,18]],.d [14,2,22,32],.d [29,11,15,32],.p 14 [.d [29,1,22],.d [10,22,47],.d [3,22,32],.d [4,5,22],.d [8,22,24],.d [15,20,37]],.d [39,14,22,48],.d [3,22,32,44]]],.p 23 [.p 38 [.d [27,6,7,24],.d [2,7,10,24],.d [29,7,10,24],.d [22,28,47,10],.d [22,28,10,24],.d [3,22,28,24]],.p 6 [.d [34,8,13,30],.d [19,2,7,24],.d [10,7,24,28],.d [19,44,46,7],.d [19,46,7,24],.d [5,15,7,50],.d [12,46,7,24]],.d [27,12,7,24,32],.p 6 [.d [19,34,17,22],.d [29,2,7,32],.d [10,46,7,28],.p 33 [.d [29,5,44],.d [44,7,21],.d [20,22,32],.d [44,22,42],.d [27,34,22],.d [40,44,22]],.p 17 [.d [4,33,47],.d [28,30,32],.d [40,2,28],.d [1,8,13],.d [16,10,7],.d [27,7,32]],.d [5,15,17,50],.p 12 [.d [40,36,7],.d [8,33,28],.d [47,2,3],.d [5,11,21],.d [19,17,33]]],.p 24 [.d [11,29,30,32],.d [39,1,6,37],.d [39,20,47,9],.p 39 [.d [15,29,34],.d [3,28,50],.d [38,34,48],.d [40,28,33],.d [4,29,34]],.p 39 [.d [40,15,29],.d [40,3,28],.d [38,40,48],.d [28,31,33],.d [40,4,29]],.d [39,8,29,30]],.p 24 [.d [39,11,6,14],.d [1,6,32,37],.d [20,47,9,28],.d [34,14,22,32],.d [40,30,31,28],.p 8 [.p 15 [.d [30,2],.d [39,36],.d [4,19],.d [5,36],.d [16,6],.d [31,6]],.d [31,4,44],.d [12,15,32],.d [15,32,49],.d [1,7,15],.d [9,18,2]]]],.p 23 [.p 38 [.d [27,6,7,32],.d [42,10,22,34],.d [28,29,7,10],.d [22,42,47,10],.d [22,39,42,10],.d [3,22,32,44]],.p 6 [.d [34,8,22,30],.d [19,2,7,41],.d [10,42,8,22],.d [19,44,46,7],.p 19 [.d [42,8,22],.d [47,4,15],.d [42,47,8],.d [10,42,47],.d [42,47,28],.d [29,42,47]],.d [5,15,7,50],.p 12 [.d [40,19,36],.p 13 [.d [19,46],.d [36,41],.d [40,2],.d [41,4],.d [23,41],.d [29,41]],.d [23,27,8],.d [47,2,3],.d [5,8,11],.d [8,13,28]]],.d [27,12,7,32,50],.p 24 [.p 11 [.d [34,39,47],.d [7,39,6],.d [1,22,39],.d [4,7,10],.d [12,5,7],.d [27,7,39]],.d [1,35,6,32],.d [20,47,9,17],.d [34,17,22,25],.p 40 [.d [12,25,36],.d [13,31,2],.d [39,17,31],.d [34,17,31],.d [47,5,17]],.d [8,15,14,33]],.p 29 [.d [1,39,6,14],.p 5 [.d [1,28,33],.d [33,41,7],.d [40,32,46],.d [4,14,33],.d [15,32,50],.d [12,11,32]],.d [39,2,7,41],.d [38,6,28,7],.d [6,36,39,7],.d [6,20,39,42]],.p 13 [.p 6 [.d [19,30,34],.d [29,2,32],.d [10,33,46],.d [17,42,44],.d [41,42,47],.d [5,15,50],.d [13,12,42]],.d [36,41,9,49],.d [40,17,2,14],.d [3,4,6,35],.p 12 [.d [40,36,14],.d [8,41,42],.d [3,2,35],.d [5,11,21],.d [19,28,14]],.d [29,19,20,41]]],.p 23 [.p 38 [.d [27,42,44,9],.d [44,7,9,50],.d [28,29,7,9],.d [22,44,47,10],.d [22,39,44,10],.d [3,22,32,34]],.p 44 [.p 20 [.d [31,35,6],.d [7,24,6],.d [27,7,9],.d [4,7,9],.d [7,9,29],.d [7,9,6]],.d [4,31,6,9],.p 8 [.d [36,7,19],.d [12,32,35],.d [21,32,7],.d [1,21,32],.d [7,17,21],.d [7,9,17]],.p 6 [.d [8,28,30],.d [34,8,19],.d [34,8,10],.d [34,8,19],.d [34,5,8],.d [34,8,13]],.p 6 [.d [34,8,22],.d [8,19,22],.d [2,10,33],.d [2,19,41],.d [2,5,19],.d [2,19,50]],.d [38,3,6,8]],.d [27,12,44,7,9],.d [24,44,50,7,32],.d [29,39,44,7,9],.p 13 [.d [41,44,9,26],.p 36 [.p 8 [.d [4,31],.d [12,44],.d [44,14],.d [7,44],.d [9,44],.d [24,44]],.d [12,40,32],.d [27,20,26],.d [29,32,35],.d [30,32,37],.d [1,32,44]],.d [40,9,17,14],.p 3 [.d [39,9,26],.d [7,50,4],.d [41,4,9],.d [38,50,4],.d [12,44,50],.d [44,50,19]],.d [12,9,44,50],.d [29,9,44,50]]],.p 1 [.p 23 [.p 29 [.d [5,38,7],.p 38 [.d [27,2],.d [42,14],.d [29,42],.d [42,2],.d [42,2],.d [42,44]],.d [6,28,7],.d [23,38,6],.d [38,6,35],.d [38,6,20]],.d [10,29,7,32],.d [27,10,12,29],.d [10,24,29,7],.p 10 [.d [33,46,7],.d [50,7,25],.d [6,14,39],.d [3,6,9],.d [4,6,11],.d [16,6,14]],.p 29 [.d [5,10,13],.d [10,13,42],.d [38,6,28],.d [6,35,36],.d [6,20,45]]],.p 23 [.d [24,38,6,7],.d [10,24,7,32],.d [27,10,12,24],.p 10 [.d [46,7,32],.d [50,14,33],.d [6,25,33],.d [3,6,9],.d [4,6,11],.d [16,6,33]],.d [24,29,10,7],.d [24,10,13,32]],.p 5 [.d [29,41,7,10],.d [9,23,28,41],.d [40,23,28,45],.d [4,14,6,49],.d [15,23,32,45],.d [6,11,23,28]],.d [23,36,42,43,22],.p 11 [.d [24,35,39,2],.p 23 [.p 38 [.d [27,42],.d [25,47],.d [28,29],.d [2,22],.d [39,47],.d [44,47]],.d [10,34,47],.d [27,10,12],.d [24,10,2],.d [29,39,10],.d [7,10,13]],.d [7,2,10,32],.p 4 [.d [28,7,2],.d [44,7,32],.d [42,15,20],.d [39,7,2],.d [3,13,32],.d [5,7,2]],.d [5,7,10,12],.d [27,7,10,2]],.p 23 [.p 38 [.d [27,42,14],.d [2,25,22],.d [28,29,8],.d [22,47,8],.d [22,39,48],.d [44,3,22]],.p 10 [.d [17,19,22],.d [46,6,14],.d [46,6,25],.d [46,3,6],.d [11,46,6],.d [16,46,6]],.d [27,8,10,22],.d [24,10,22,32],.d [29,8,10,39],.d [7,8,10,13]]]],.p 9 [.p 15 [.p 2 [.p 23 [.d [10,30,32],.d [0,26,30],.d [38,8,19],.d [12,27,30],.d [38,17,24],.d [29,39,37],.d [7,33,38]],.d [6,25,23,37],.p 25 [.d [29,1,40],.d [12,17,36],.d [40,10,13],.d [40,13,17],.d [40,13,17],.d [40,26,23]],.d [25,43,44,23],.d [1,11,23,32],.d [3,12,37,32],.d [9,25,37,8]],.p 39 [.d [43,11,23,25],.d [3,26,23,28],.p 29 [.d [1,30,32],.d [5,25,30],.d [2,6,28],.d [22,25,30],.d [25,28,30],.d [20,25,28]],.d [23,43,25,28],.d [23,32,40,37],.p 23 [.d [32,38,10],.d [0,32,37],.p 32 [.d [33,8],.d [4,28],.d [4,28],.d [9,43],.d [43,4],.d [26,43]],.d [12,27,32],.d [24,32,46],.d [33,7,4]]],.d [0,11,25,33,37],.p 4 [.d [28,17,25,42],.d [0,27,32,40],.p 31 [.d [7,20,32],.d [32,44,18],.d [40,30,32],.d [42,44,8],.d [32,25,44],.d [15,22,32]],.d [39,19,37,42],.p 3 [.d [39,26,50],.d [43,7,30],.d [32,13,18],.d [44,32,13],.d [2,12,32],.d [9,10,42]],.d [5,14,19,49],.d [11,20,32,10]],.d [5,6,23,25,37],.p 8 [.p 14 [.d [1,29,21],.d [25,27,42],.d [25,50,33],.d [3,25,37],.d [5,4,25],.d [7,25,37],.d [20,23,25]],.d [4,31,44,23],.d [12,32,14,24],.d [19,14,24,46],.p 43 [.d [19,23,37],.d [32,3,7],.d [32,23,37],.d [32,1,23],.d [32,44,2]],.p 1 [.d [7,29,32],.d [7,25,17],.d [5,7,24],.d [43,14,24],.d [0,7,25],.d [2,7,24]],.d [9,2,23,18]],.p 22 [.d [31,50,21,33],.p 7 [.d [20,35,18],.d [31,43,3],.d [31,11,23],.d [31,21,23],.d [31,1,17],.d [31,14,13]],.d [11,26,31,23],.p 28 [.d [4,29,38],.d [5,1,31],.d [0,24,29],.d [27,29,31],.d [21,29,31],.d [12,18,19]],.d [6,12,31,13]]],.p 5 [.p 22 [.d [29,33,15,18],.d [7,29,33,15],.d [18,29,33,15],.d [18,33,45,15],.d [29,12,33,15],.d [29,18,33,21]],.p 1 [.p 29 [.d [6,2,14],.p 14 [.d [27,42],.d [37,10],.d [3,18],.d [5,38],.d [7,38],.d [23,41],.d [15,20]],.d [22,28,14],.d [22,23,28],.d [22,20,23]],.d [22,25,37,23],.d [22,25,43,23],.p 0 [.d [22,25,47],.d [22,23,25],.d [22,23,25],.d [15,23,25],.d [15,23,25],.d [9,15,23]],.p 22 [.d [25,45,11],.d [7,18,15],.d [45,25,15],.d [29,11,25],.d [45,6,11],.d [45,11,25]],.d [7,25,8,17]],.p 22 [.d [40,15,23,35],.d [7,18,40,15],.d [40,45,11,23],.d [29,28,40,46],.d [6,12,45,13],.p 31 [.d [7,20,35],.d [18,40,45],.d [46,40,44],.d [46,21,24],.d [32,40,46],.d [40,46,38]]],.p 22 [.d [46,14,35,49],.p 7 [.d [18,20,35],.d [3,43,23],.d [18,47,4],.d [18,4,23],.d [1,18,49],.d [18,49,4]],.d [45,11,14,26],.p 29 [.d [1,28,49],.d [6,14,25],.d [14,25,28],.d [14,25,28],.d [45,14,25]],.d [6,12,45,13],.p 31 [.d [7,20,35],.d [18,46,49],.d [44,49,14],.d [40,45,14],.d [32,41,49],.d [4,25,37]]],.p 6 [.d [22,19,30,34],.d [29,2,42,50],.p 33 [.d [20,22,44],.d [22,10,24],.d [32,22,23],.d [22,23,43],.d [40,22,23]],.d [22,44,17,25],.d [22,41,47,48],.p 12 [.d [40,23,45],.d [25,8,13],.d [25,27,13],.d [47,2,3],.p 5 [],.d [18,19,28]]],.p 12 [.d [40,15,23,45],.d [15,25,23,45],.d [15,25,27,50],.d [3,15,23,25],.d [6,15,23,25],.p 22 [.d [50,15,18],.d [7,15,25],.d [18,15,23],.d [18,29,15],.d [18,28,23]]]],.p 22 [.d [32,13,15,35,46],.d [7,32,45,15,18],.p 32 [.d [4,17,25,28],.d [8,11,13,25],.p 36 [.d [12,40,43],.d [0,25,43],.d [20,23,25],.d [45,23,25],.d [23,25,37],.d [1,23,26]],.d [31,36,11,13],.d [25,33,11,13],.p 25 [.d [1,26,29],.d [12,26,40],.d [36,49,2],.d [36,21,38],.d [36,18,38],.d [36,19,38]]],.p 29 [.d [1,32,49,13],.d [5,18,32,13],.d [6,25,23,28],.d [25,39,13,30],.d [45,23,25,15],.d [20,23,25,15]],.p 6 [.d [12,32,49,15],.d [29,12,32,49],.d [12,32,46,49],.d [12,32,44,49],.d [12,32,49,15],.p 5 [.d [29,33,12],.d [1,12,32],.d [46,12,32],.d [12,32,14],.d [49,11,32]]],.p 13 [.d [26,31,49,23],.d [31,49,17,36],.d [0,28,31,49],.d [3,31,49,23],.p 7 [.d [20,32,35],.d [3,31,43],.d [31,11,49],.d [31,48,14],.d [31,49,1]],.d [29,20,32,49]]],.p 20 [.p 7 [.d [3,22,32,23],.p 22 [.d [31,11,23],.d [7,31,35],.d [31,35,49],.d [11,29,31],.d [6,11,13],.d [11,32,23]],.p 31 [.d [32,45,15],.d [18,32,44],.d [18,30,32],.d [18,45,47],.d [32,18,37],.d [22,32,18]],.p 22 [.d [31,49,23],.d [11,31,23],.d [49,29,31],.d [49,6,12],.d [49,32,35]],.d [22,1,32,23],.p 22 [.d [13,31,14],.d [49,11,13],.d [13,31,35],.d [6,12,31],.d [13,32,35]]],.p 22 [.d [32,35,15,23],.d [7,32,44,15],.d [32,44,49,11],.d [29,32,44,15],.d [6,12,13,32],.p 31 [.d [18,32,44],.p 32 [.d [28,33],.d [4,33],.d [4,8],.d [31,4],.d [4,8],.d [33,4]],.d [44,32,40],.d [44,24,41],.d [32,44,24]]],.p 22 [.d [27,32,35,15],.d [7,27,32,45],.d [27,32,49,15],.d [26,27,29,24],.d [6,12,13,32],.d [31,26,27,36]],.p 22 [.d [32,35,10,15],.d [7,32,45,15],.p 26 [.d [32,49,10],.d [13,15,32],.d [3,15,32],.d [35,15,32],.d [33,15,25],.p 16 []],.d [11,29,32,10],.d [6,11,13,32],.p 31 [.d [11,32,10],.d [44,11,32],.d [4,11,10],.d [4,11,10],.d [32,11,25]]],.p 13 [.d [22,32,37,23],.d [22,32,40,2],.p 0 [.d [36,22,19],.d [27,40,4],.d [11,23,32],.d [15,23,32],.d [9,44,15],.d [1,10,15]],.d [3,4,22,24],.d [6,12,24,32],.d [7,24,29,32]],.p 22 [.d [32,35,14,30],.d [7,32,45,15],.d [11,26,49,23],.p 29 [.d [1,32,15],.d [5,33,18],.d [6,14,25],.d [14,25,39],.d [35,36,45]],.d [13,6,12,32],.p 31 [.d [18,32,46],.d [44,4,8],.d [32,40,14],.d [24,30,47],.d [32,24,30]]]],.p 0 [.p 22 [.d [32,44,15,46],.d [7,32,44,50],.d [32,44,49,11],.d [29,32,44,50],.d [6,12,13,32],.p 31 [.d [7,20,32],.d [18,32,44],.p 32 [.d [28,36],.d [4,47],.d [36,4],.d [31,36],.d [36,47],.d [36,47]],.d [44,24,32],.d [44,36,47],.d [32,44,25]]],.d [22,23,32,40,44],.p 22 [.d [23,32,44,11],.d [7,32,44,50],.d [23,32,44,49],.d [11,23,32,44],.d [6,11,13,32],.d [15,11,23,31]],.p 13 [.d [15,23,32,37],.d [40,15,23,32],.d [3,4,22,23],.d [6,12,24,32],.d [22,24,32,44],.d [20,22,23,32]],.p 15 [.d [22,23,32,44],.d [22,23,32,44],.d [4,22,23,25],.d [5,6,23,32],.d [24,22,32,44],.p 23 [.d [31,50,21],.d [8,19,42],.d [27,12,31],.d [24,50,32],.d [39,29,30],.d [13,50,7]]],.d [1,15,23,32,44]],.p 22 [.d [32,50,2,18,35],.p 7 [.d [20,31,35,2],.d [3,32,15,23],.d [32,45,2,23],.d [32,45,2,23],.d [1,32,15,23],.d [8,13,45,25]],.d [18,32,49,15,23],.p 18 [.d [5,32,2,23],.d [29,31,46,28],.d [29,3,32,15],.d [29,24,32,34],.d [29,11,27,32],.d [29,12,32,15]],.p 6 [.d [12,13,32,15],.d [29,12,32,15],.d [2,18,32,10],.d [44,12,13,32],.d [2,18,32,23],.d [5,50,2,32]],.p 18 [.d [5,29,31,33],.p 32 [.d [28,46,17],.p 36 [.d [12,40],.d [0,25],.d [20,23],.d [29,45],.d [23,25],.d [46,25]],.d [8,21,47],.d [31,21,46],.d [33,8,21],.d [8,21,38]],.p 31 [.d [7,20,32],.d [44,32,14],.d [3,8,40],.p 3 [.d [50,26],.d [7,30],.d [44,45],.d [12,47],.d [13,4],.p 9 []],.d [32,3,25]],.d [31,2,21,23],.d [31,11,27,17],.d [12,31,28,19]]],.p 3 [.p 22 [.d [32,10,15,35],.d [50,7,18,32],.p 50 [.d [32,37,49],.d [10,12,27],.d [10,32,40],.d [8,10,39],.d [5,6,23]],.d [50,26,29,28],.p 50 [.d [6,12,13],.d [6,13,27],.d [12,6,13],.d [12,49,6],.d [5,10,13]],.d [50,26,31,39]],.p 7 [.d [20,22,32,23],.d [22,32,10,30],.d [18,32,45,15],.d [22,32,10,30],.d [22,1,8,17],.d [22,32,10,30]],.p 18 [.d [5,22,32,10],.p 22 [.d [50,31,19],.d [18,7,32],.d [26,31,46],.d [29,31,46],.d [6,12,13],.d [32,46,14]],.d [7,32,45,15],.d [22,24,32,10],.d [22,25,27,17],.p 22 [.d [50,25,46],.d [11,25,23],.d [29,12,32],.d [6,13,25],.d [12,31,28]]],.p 44 [.d [20,22,32,23],.d [8,22,4,25],.d [6,32,45,23],.p 22 [.d [50,32,45],.d [7,18,32],.d [45,26,11],.d [45,32,15],.d [6,45,12],.d [31,45,28]],.d [43,2,22,37]],.p 2 [.d [12,26,30,47],.d [12,15,32,49],.d [6,25,23,42],.d [12,15,32,10],.d [44,43,12,37],.d [1,12,15,32]],.p 13 [.d [22,32,37,23],.d [2,22,32,40],.d [0,22,24,32],.p 12 [.d [40,6,32],.d [6,8,25],.d [50,25,27],.d [5,23,25],.d [18,6,23]],.p 7 [.d [20,22,32],.d [22,47,14],.d [18,45,14],.d [22,14,32],.d [22,1,8]],.d [20,22,23,32]]]],.p 10 [.p 17 [.p 4 [.d [0,27,40,22],.d [31,44,8,26],.p 15 [.d [2,19,22],.d [26,43,38],.d [0,26,34],.d [5,6,26],.d [8,26,28],.d [31,26,28]],.p 39 [.d [11,24,35],.d [15,43,45],.d [3,28,46],.d [23,26,28],.d [32,28,46],.d [40,26,28]],.d [3,13,34,48],.d [5,14,22,34],.d [10,20,11,28]],.p 32 [.d [8,21,26,38],.d [43,19,22,41],.d [5,9,26,34],.p 25 [.d [1,29,31],.d [12,31,36],.d [31,45,2],.d [10,21,38],.d [31,45,26],.d [19,31,45]],.d [41,45,30,33],.p 26 [.d [15,41,45],.d [30,45,13],.d [41,30,45],.p 39 [.d [41,30],.d [15,41],.d [23,41],.d [30,41],.d [30,41]],.d [25,39,41],.d [39,41,20]]],.p 32 [.d [40,2,13,21],.d [40,43,13,38],.d [5,9,45,26],.p 25 [.d [1,29,31],.d [12,31,36],.p 40 [.d [0,4],.d [30,41],.d [31,39],.d [31,49],.d [5,31]],.d [10,40,2],.d [40,2,38],.d [40,2,19]],.p 40 [.d [25,12,36],.d [0,4,27],.d [31,30,13],.d [39,2,13],.d [41,33,2],.d [5,34,2]],.p 26 [.d [15,30,13],.d [41,2,39],.d [2,13,40],.d [39,2,13],.d [25,39,13],.d [39,2,13]]],.p 6 [.d [30,32,44,22],.d [2,29,32,34],.d [10,32,34,22],.p 32 [.d [34,8,22],.d [19,21,41],.d [5,9,34],.d [21,44,47],.d [41,21,33],.d [41,21,39]],.p 5 [.d [29,15,32],.d [41,1,15],.d [9,15,34],.d [32,40,15],.d [32,4,34],.d [32,12,15]],.d [12,13,32,34]],.p 23 [.d [0,32,22,34],.p 32 [.d [21,36,19],.d [8,47,22],.d [5,8,19],.d [8,19,41],.d [8,19,22],.d [8,19,33]],.d [12,27,32,24],.p 29 [.d [1,25,30],.d [5,30,39],.d [6,2,32],.d [28,30,32],.d [22,30,32],.d [13,19,20]],.d [7,13,32,14]],.p 1 [.d [7,25,29,8],.d [7,24,32,37],.d [5,7,28,41],.p 7 [.d [20,31,43],.d [3,30,32],.d [43,11,36],.d [43,45,18],.d [43,22,48],.d [23,43,13]],.d [10,0,7,32],.d [2,7,32,46]],.p 27 [.p 32 [.d [8,21,26],.d [43,11,14],.d [5,9,45],.d [25,31,41],.d [33,11,14],.d [38,26,42]],.d [40,0,4,32],.d [23,12,32,34],.p 20 [.d [7,31,35],.d [44,32,11],.d [9,24,38],.d [4,10,32],.d [11,13,29],.d [11,14,30]],.p 21 [.d [8,26,28],.d [32,28,11],.d [10,32,28],.d [12,32,34],.d [20,32,14],.d [32,11,28]],.d [26,38,43,18]]],.p 6 [.p 23 [.d [0,34,17,19],.d [34,8,22,30],.d [12,27,46,32],.p 19 [.d [34,46,26],.d [15,32,34],.p 25 [.d [1,29],.d [12,32],.d [32,34],.d [10,32],.d [32,46],.d [34,24]],.d [10,3,9],.d [12,26,34],.d [20,29,32]],.d [17,19,33,46],.d [7,19,33,46]],.p 23 [.d [0,29,2,32],.p 19 [.d [29,43,47],.d [15,29,32],.d [25,42,8],.d [10,3,9],.d [12,26,29],.d [20,32,2]],.d [12,27,29,46],.d [29,46,24,26],.p 17 [.d [30,33,4],.p 32 [.d [8,33],.d [19,33],.d [5,9],.d [25,31],.d [39,41],.d [33,26]],.d [30,32,13],.d [6,30,32],.d [30,1,8],.d [27,30,32]],.d [29,7,46,26]],.p 23 [.d [0,21,26,46],.p 19 [.d [43,47,21],.d [15,32,44],.d [25,44,22],.d [10,3,9],.d [12,26,44],.d [29,20,32]],.d [12,27,44,46],.d [17,44,46,21],.d [29,30,39,44],.d [7,33,46,13]],.p 17 [.d [23,4,22,41],.p 23 [.d [0,30,32],.d [19,30,8],.d [12,27,30],.d [17,30,32],.d [29,32,46],.d [30,32,13]],.d [2,23,32,40],.p 32 [.d [21,41,8],.d [19,41,43],.d [5,9,45],.p 25 [.d [29,1],.d [40,12],.d [2,31],.d [10,21],.d [34,31],.d [19,24]],.d [33,41,47],.d [41,38,39]],.d [23,1,32,22],.d [23,32,11,18]],.p 5 [.d [29,15,17,46],.d [1,15,23,41],.d [9,15,17,46],.d [15,17,47,50],.d [15,17,46,49],.d [12,15,17,46]],.p 12 [.p 17 [.d [23,25,40],.d [23,25,40],.d [2,23,32],.d [40,13,25],.d [23,40,1],.d [23,40,25]],.d [17,48,26,46],.p 17 [.d [27,50,13],.d [27,30,32],.d [40,2,32],.d [23,27,32],.d [1,7,8],.d [13,32,50]],.d [23,2,3,32],.d [5,23,21,11],.d [23,18,26,28]]],.p 23 [.d [0,14,17,22,36],.p 46 [.d [31,14,17,19],.p 8 [.d [36,14,17],.d [31,44,4],.d [12,32,14],.d [50,32,35],.d [1,7,32],.d [9,17,35],.d [15,17,35]],.d [22,36,50,14],.p 22 [.d [9,33,4],.d [37,7,18],.d [37,39,45],.d [37,29,50],.d [6,37,12],.d [31,15,45]],.d [5,22,40,47],.d [1,22,50,2]],.p 12 [.p 25 [.d [1,27,29],.d [14,36,40],.d [10,14,36],.d [14,34,36],.d [14,19,36],.d [14,26,31]],.d [8,27,22,48],.d [3,27,47,2],.p 5 [.d [27,29,32],.d [1,27,22],.d [9,27,45],.d [40,46,47],.d [27,32,22],.d [6,50,14]],.d [6,27,13,32],.p 19 [.d [6,22,27],.d [47,22,27],.d [15,27,32],.d [25,22,27],.d [10,3,9],.d [13,20,22]]],.p 33 [.d [5,29,18,26],.p 9 [.d [5,24,26],.d [32,50,13],.d [20,32,50],.d [0,32,44],.d [50,18,32],.d [10,50,19]],.d [20,22,37,32],.p 22 [.d [46,14,35],.d [50,7,18],.d [26,11,14],.d [29,50,37],.d [6,12,37],.d [50,31,14]],.d [27,22,32,34],.d [22,32,37,40]],.p 17 [.p 29 [.d [1,25,39],.d [33,5,18],.d [6,14,39],.d [14,39,37],.d [14,22,28],.d [14,19,22]],.d [29,32,50,37],.d [29,30,32,50],.d [6,32,44,14],.d [1,7,8,39],.d [27,29,30,32]],.p 7 [.d [17,20,31,50],.d [3,17,43,22],.d [17,34,47,22],.p 17 [.d [50,4,18],.d [30,32,50],.d [32,40,2],.d [6,32,44],.d [7,1,8],.d [27,11,13]],.d [17,22,42,48],.p 1 [.d [14,29,25],.p 8 [.d [22,24],.d [31,44],.d [12,24],.d [43,48],.d [48,50],.d [14,48]],.d [5,8,22],.d [43,22,36],.d [10,0,8],.d [46,8,11]]]],.p 23 [.d [0,25,17,22,47],.p 25 [.d [1,14,29,26],.p 12 [.d [36,40,19],.d [23,8,27],.d [3,8,40],.d [5,8,48],.d [6,8,40],.d [8,22,40]],.d [38,46,8,19],.d [34,46,8,26],.p 46 [.d [18,31,42],.d [50,17,48],.d [36,22,17],.d [22,35,4],.d [40,5,22],.d [1,2,22]],.d [19,26,31,17]],.p 12 [.p 27 [.d [14,36,38],.d [0,36,4],.d [40,20,22],.d [36,40,26],.d [36,40,26],.d [36,40,26]],.d [25,8,27,22],.d [25,3,27,47],.d [25,5,27,48],.d [6,25,27,13],.d [25,21,48,50]],.p 25 [.d [1,14,29,26],.d [12,33,36,24],.d [33,38,2,21],.p 33 [.d [29,5,34],.d [9,34,37],.d [18,20,34],.d [18,34,48],.d [27,22,32],.d [34,18,26]],.d [19,24,33,21],.p 24 [.d [26,31,48],.d [1,26,31],.d [9,20,47],.d [0,26,31],.d [40,26,48],.d [14,31,26]]],.p 17 [.p 25 [.d [1,14,39],.d [12,29,39],.d [29,39,21],.d [29,24,34],.d [29,39,21],.d [29,32,31]],.p 25 [.d [1,14,32],.d [12,29,32],.d [29,32,49],.d [29,24,32],.p 29 [.d [33,5],.d [6,2],.d [38,19],.d [36,19],.d [20,22]],.d [29,26,31]],.d [25,30,39,13],.d [6,25,39,44],.d [1,7,8,39],.d [27,25,30,39]],.p 7 [.d [14,17,31,26],.d [3,17,25,43],.d [14,17,34,47],.d [14,17,26,48],.p 14 [.d [29,1,21],.d [25,27,22],.d [3,25,17],.d [25,5,17],.d [25,8,15],.d [20,25,30]],.p 1 [.d [29,8,26],.d [14,25,22],.d [14,25,48],.d [14,25,43],.d [10,0,14],.d [14,25,46]]]],.p 0 [.p 1 [.d [25,14,29,17],.p 37 [.p 9 [.d [5,48],.d [32,45],.d [20,32],.d [0,32],.d [24,32],.d [10,3]],.d [22,48,17],.d [21,26,48],.d [22,48,17],.d [22,36,48],.d [22,36,44]],.d [5,17,22,36],.d [43,17,22,42],.p 36 [.d [21,46,2],.d [25,12,40],.d [9,46,11],.d [20,27,32],.d [29,26,46],.d [37,32,11]],.p 7 [.d [20,31,35],.d [43,3,36],.d [11,34,36],.d [36,47,18],.d [48,22,36],.d [23,14,22]]],.d [23,1,40,4,22],.p 23 [.p 1 [.d [25,14,29],.d [15,37,48],.d [5,38,8],.d [15,36,38],.d [15,38,17],.d [46,7,15]],.d [27,1,12,15],.d [1,15,33,38],.p 1 [.d [25,14,17],.d [29,15,17],.d [29,15,17],.d [29,15,17],.d [29,46,15],.d [29,7,8]],.d [1,15,38,13]],.p 23 [.p 1 [.d [25,14,29],.d [37,48,17],.d [5,24,13],.d [24,28,36],.d [11,28,2],.d [46,7,24]],.d [27,1,12,50],.d [1,33,13,45],.d [1,39,13,30],.p 1 [.d [25,29,7],.d [14,7,37],.d [14,7,26],.d [14,7,28],.d [14,46,7],.d [14,28,26]]],.p 23 [.p 1 [.d [25,14,29],.d [24,37,48],.d [5,28,8],.d [36,41,43],.d [11,41,42],.d [46,7,41]],.d [27,1,12,50],.p 1 [.d [25,14,29],.d [33,35,41],.d [24,5,28],.d [24,33,36],.d [24,46,33],.d [17,24,7]],.d [1,39,22,30],.d [1,13,32,35]],.d [23,1,9,44,26]],.p 3 [.p 9 [.p 23 [.d [0,33,37],.d [33,37,50],.d [12,27,39],.d [50,19,37],.d [33,50,17],.d [33,50,7]],.p 5 [.d [33,22,19],.d [1,22,23],.d [22,23,40],.d [14,22,39],.d [6,15,23],.d [50,21,39]],.p 22 [.d [23,32,35],.d [45,50,7],.d [26,50,39],.d [50,29,32],.d [6,12,32],.d [50,13,21]],.d [20,22,23,32],.d [0,22,32,44],.d [50,32,2,18]],.p 7 [.d [9,23,26,31],.d [9,23,26,34],.d [9,23,26,43],.d [9,23,26,43],.d [1,9,23,26],.d [9,14,17,26]],.p 9 [.p 14 [.d [1,25,23],.d [23,26,38],.d [5,23,26],.p 7 [.d [20,31],.d [26,34],.d [22,33],.d [18,26],.d [1,18]],.d [23,15,37],.d [23,20,21]],.p 5 [.d [33,14,22],.d [1,18,23],.d [14,18,26],.d [18,23,26],.d [6,14,50],.d [14,12,26]],.p 14 [.d [1,25,22],.d [22,23,32],.d [5,22,23],.p 7 [.d [20,22],.d [22,32],.d [45,26],.d [22,18],.d [1,22]],.d [23,13,15],.d [23,13,21]],.p 14 [.d [1,25,20],.d [20,22,23],.d [5,20,22],.d [7,13,32],.d [23,15,20],.d [23,21,26]],.d [0,50,14,26],.d [14,22,32,2]],.p 9 [.d [23,26,38,44],.d [5,22,23,44],.d [45,23,26,38],.d [45,20,23,32],.d [0,45,50,26],.d [44,45,23,26]],.p 9 [.d [12,26,17,47],.d [45,5,23,26],.d [12,26,17,47],.d [12,20,32,2],.d [0,44,50,26],.d [12,26,47,17]],.d [9,23,26,48,4]],.p 20 [.p 7 [.d [3,23,31,43],.d [23,31,34,26],.d [11,23,31,45],.d [11,23,31,48],.d [1,22,23,4],.d [11,14,31,13]],.p 23 [.d [0,33,48,36],.d [19,33,44,46],.d [12,27,44,32],.p 44 [.d [31,8,11],.d [6,17,21],.d [4,34,35],.d [4,37,43],.d [3,38,45],.d [0,9,50]],.p 33 [.d [5,17,39],.d [9,29,17],.d [29,17,39],.d [27,29,32],.d [29,17,26]],.d [7,33,14,44]],.p 9 [.d [33,37,4,11],.p 5 [.d [33,22,4],.d [1,22,23],.d [22,23,40],.d [14,22,47],.d [6,4,23],.d [4,12,21]],.p 22 [.d [23,32,35],.d [7,45,32],.p 23 [.d [0,32],.d [46,19],.d [50,12],.d [33,36],.d [17,24],.d [7,14]],.d [11,23,26],.d [6,11,23],.d [31,11,13]],.d [0,44,22,32],.d [22,23,32,2]],.p 23 [.d [0,47,17,22],.d [19,27,36,22],.p 12 [.d [25,40,11],.d [36,48,50],.d [3,36,47],.d [36,5,17],.d [6,36,11],.d [19,36,11]],.d [27,24,36,22],.d [27,29,39,30],.p 7 [.d [3,27,30],.d [27,47,36],.p 27 [.d [11,36],.d [0,14],.d [14,11],.d [33,14],.d [14,36]],.d [27,48,22],.d [1,27,8]]],.p 19 [.d [6,23,26,34],.d [23,26,43,4],.p 15 [.d [23,32,2],.d [26,43,23],.d [0,26,29],.d [6,26,5],.d [26,14,24],.d [26,31,21]],.p 4 [.d [26,29,46],.d [0,27,32],.d [31,44,26],.d [32,17,29],.d [3,32,46],.d [32,46,13]],.d [23,25,4,35],.d [23,26,4,18]],.p 14 [.d [1,25,29,21],.p 27 [.d [0,21,26],.d [4,12,26],.d [23,4,26],.d [21,23,4],.d [21,23,4]],.d [3,21,23,18],.p 5 [.d [29,33,18],.d [1,21,23],.d [9,21,23],.d [21,23,26],.d [6,15,23],.d [12,26,17]],.d [7,4,21,26],.d [23,4,21,26]]]]]
theorem checkRoot1 : check rows masks syndrome logical 7 4307615744 2048 2251799813685248 tree1 = true := by
  decide +kernel

private theorem columnsFromMasks : ∀ i : Fin 102, syndrome i.val =
    gatherBits (List.range 51) (fun r => (masks r).testBit i.val) := by
  decide +kernel

private theorem masksFromRows : ∀ r : Fin 51, masks r.val =
    gatherBits (rows r.val) (fun _ => true) := by
  decide +kernel

private theorem synBound : ∀ i : Fin 102, baseSyn i.val < 2 ^ 51 := by decide +kernel
private theorem logBound : ∀ i : Fin 102, logical i.val < 2 ^ 22 := by decide +kernel


private theorem fullBound : ∀ i : Fin 102, syndrome i.val < 2 ^ 51 := synBound
private theorem syndromeZero (s : Finset Nat) (_h : ∀ i ∈ s, i < 102) :
    foldBits syndrome s = 0 ↔ foldBits baseSyn s = 0 := Iff.rfl

private theorem maskCorrect (i : Fin 102) (r : Nat) :
    (masks r).testBit i.val = true ↔ i.val ∈ rows r := by
  by_cases hr : r < 51
  · rw [masksFromRows ⟨r, hr⟩, gatherBits_test]
    simp
  · have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 51 ≤ r
      omega)
    have hb : masksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 51 ≤ r
      omega)
    simp [rows, masks, ha, hb]

private theorem rowCorrect (i : Fin 102) (r : Nat) :
    i.val ∈ rows r ↔ (syndrome i.val).testBit r = true := by
  rw [columnsFromMasks i, gatherBits_test, List.mem_range, maskCorrect]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  by_contra! hr
  have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
    change 51 ≤ r
    omega)
  simp [rows, ha] at h

private theorem baseMasks : ∀ r : Fin 51, matXBits r = masks r.val := by decide +kernel

private theorem checkCoefficients : ∀ (r : Fin 51) (i : Fin 102),
    maskRow (checks r) i = bitZ ((baseSyn i.val).testBit r.val) := by
  intro r i
  have he : maskRow (checks r) i = bitZ ((matXBits r).testBit i.val) :=
    (congrFun (congrFun matchChecks r) i).symm
  rw [he, baseMasks r]
  apply congrArg bitZ
  have h : (masks r.val).testBit i.val = (syndrome i.val).testBit r.val :=
    Bool.eq_iff_iff.mpr ((maskCorrect i r.val).trans (rowCorrect i r.val))
  exact h

private def logMask (r : Fin 22) : Nat :=
  matFullBits (finSumFinEquiv (Sum.inr r))

private theorem logColumns : ∀ i : Fin 102, logical i.val =
    gatherBits (List.range 22)
      (fun r => if hr : r < 22 then (logMask ⟨r, hr⟩).testBit i.val else false) := by
  decide +kernel

private theorem logCoefficients : ∀ (r : Fin 22) (i : Fin 102),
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

private theorem checked_lower (v : Fin 102 → ZMod 2) (ha : v 0 ≠ 0 ∨ v 51 ≠ 0)
    (hw : weight v < 9) (hs : ∀ r, maskRow (checks r) ⬝ᵥ v = 0)
    (hl : ∃ r, maskRow (logs r) ⬝ᵥ v ≠ 0)
    (hmin : ∀ w : Fin 102 → ZMod 2, weight w < weight v →
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) →
      ¬ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0)) : False := by
  rcases ha with ha | ha
  · exact reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect syndromeZero checkCoefficients
      logCoefficients synBound logBound 0 7 tree0 checkRoot0 v ha (by omega) hs hl hmin
  · exact reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect syndromeZero checkCoefficients
      logCoefficients synBound logBound 51 7 tree1 checkRoot1 v ha (by omega) hs hl hmin

theorem _root_.solution : HasParameters q102A q102B 102 22 9 := by
  apply distanceCertificate q102A q102B 102 22 9 40 rfl rfl (by decide) (by decide) checks logs
  · rw [matchX]
    exact rank_matX
  · exact matchX.trans matchChecks
  · rw [matchZ]
    exact orthogonal
  · rw [← Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl (Fin 102)), matchFull, rank_matFull]
  · exact checked_lower
  · refine ⟨binaryRow 653787083248185933381668700227, ?_, ⟨0, ?_⟩, ?_⟩ <;> decide +kernel

end BBCode

