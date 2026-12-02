-- Prove2me | solution 1 for AnholcerEtAl2026.many_maximal_drafts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:49:12.094494+00:00
-- url     : https://prove2.me/submissions/6bff1fa2-e99c-4c90-ab77-a96376302fe9

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

namespace AnholcerEtAl2026
open Finset

private theorem paired_lam_le {n : ℕ} (w : List (Fin n)) (i j : Fin n) (p : Fin w.length)
    (heps : ∀ s, eps w 1 i j s ≤ if s = p then 1 else 0) :
    Lam w 1 i j ≤ (p.val : ℤ) := by
  have hlift (t : Fin w.length) : liftGain w 1 i j t ≤ if t < p then 1 else 0 := by
    rw [liftGain, sub_le_iff_le_add]
    apply sup'_le
    intro y hy
    let A := (univ : Finset (Fin w.length)).filter fun s => s.val < t.val + 1
    let B := (univ : Finset (Fin w.length)).filter fun s => s.val < y
    have hAB : A ⊆ B := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.trans_le (mem_Icc.mp hy).1⟩
    change ∑ s ∈ B, eps w 1 i j s ≤ _ + ∑ s ∈ A, eps w 1 i j s
    rw [← sum_sdiff (f := eps w 1 i j) hAB, add_le_add_iff_right]
    calc
      ∑ s ∈ B \ A, eps w 1 i j s ≤ ∑ s ∈ B \ A, (if s = p then (1 : ℤ) else 0) :=
        sum_le_sum fun s _ => heps s
      _ = if p ∈ B \ A then 1 else 0 := by simp
      _ ≤ if t < p then 1 else 0 := by
        by_cases hp : p ∈ B \ A
        · have htp : t < p := by
            by_contra! h
            exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_le h⟩)
          simp [hp, htp]
        · by_cases htp : t < p <;> simp [hp, htp]
  calc
    Lam w 1 i j ≤ ∑ t ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
        (if t < p then (1 : ℤ) else 0) := sum_le_sum fun t _ => hlift t
    _ ≤ ∑ t : Fin w.length, (if t < p then (1 : ℤ) else 0) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro t _ _
        split <;> decide)
    _ = (p.val : ℤ) := by
      rw [← sum_filter]
      have h : (univ.filter fun t : Fin w.length => t < p) = Iio p := by
        ext t
        simp
      rw [h]
      simp [Fin.card_Iio]

private theorem paired_word_universal {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n))
    (criterion : Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    (p q : Fin n → Fin w.length) (horder : ∀ a, p a < q a)
    (hturns : ∀ a, turnsOf w a = {p a, q a}) (hF : ∀ a, w.length ≤ F w a) :
    Universal G w := by
  apply criterion.mpr
  intro i j _ hj
  have hq : q j ∈ turnsOf w j := by simp [hturns]
  have hle (t : Fin w.length) (ht : t ∈ turnsOf w j) : t ≤ q j := by
    rw [hturns, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (horder j).le
    · exact le_rfl
  have hmax : (turnsOf w j).max' hj = q j :=
    le_antisymm (hle _ (max'_mem _ _)) (le_max' _ _ hq)
  have hlast : q j ∈ lastTurns w 1 j := by
    have hempty : ((turnsOf w j).filter fun t => q j < t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (mem_filter.mp ht).2.not_ge (hle t (mem_filter.mp ht).1)
    exact mem_filter.mpr ⟨hq, by rw [hempty, card_empty]; decide⟩
  have heps (t : Fin w.length) : eps w 1 i j t ≤ if t = p j then 1 else 0 := by
    by_cases ht : t = p j
    · simp only [if_pos ht, eps]
      split <;> try decide
      split <;> decide
    · have hnot : ¬ (t ∈ turnsOf w j ∧ t ∉ lastTurns w 1 j) := by
        rintro ⟨hturn, hnotlast⟩
        rw [hturns, mem_insert, mem_singleton] at hturn
        exact hnotlast ((hturn.resolve_left ht).symm ▸ hlast)
      by_cases hi : w.get t = i <;> simp only [eps, hi, hnot, ht, if_false, if_true] <;> decide
  have hLam := paired_lam_le w i j (p j) heps
  have hFj : F w j = cval w (p j) + cval w (q j) := by
    rw [F, hturns, sum_insert, sum_singleton]
    simpa using (horder j).ne
  rw [hmax, hFj]
  have hi := hF i
  have hp := (p j).isLt
  unfold cval
  omega

/-- Every relabelling of an admissible first round followed by the reverse round is universal. -/
theorem many_maximal_drafts_universal_map
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    {n : ℕ} (π f : Equiv.Perm (Fin n)) (hf : ∀ a, (f.symm a : ℕ) ≤ a + 1) :
    Universal ⊤ ((List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π) := by
  let w := (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π
  have hlen : n + n = w.length := by simp [w]
  let left (k : Fin n) : Fin w.length := Fin.cast hlen (Fin.castAdd n k)
  let right (k : Fin n) : Fin w.length := Fin.cast hlen (Fin.natAdd n k)
  have hleft (k : Fin n) : w.get (left k) = π (f k) := by
    simp [w, left, List.get_eq_getElem]
  have hright (k : Fin n) : w.get (right k) = π k.rev := by
    simp [w, right, List.get_eq_getElem]
  let p (a : Fin n) := left (f.symm (π.symm a))
  let q (a : Fin n) := right (π.symm a).rev
  have horder (a : Fin n) : p a < q a := by
    change (f.symm (π.symm a)).val < n + (π.symm a).rev.val
    have := (f.symm (π.symm a)).isLt
    omega
  have hturns (a : Fin n) : turnsOf w a = {p a, q a} := by
    ext t
    simp only [turnsOf, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro ht
      let s := Fin.cast hlen.symm t
      have hs : t = Fin.cast hlen s := by simp [s]
      rw [hs] at ht ⊢
      revert ht
      refine Fin.addCases (fun k => ?_) (fun k => ?_) s
      · change w.get (left k) = a → left k = p a ∨ left k = q a
        rw [hleft]
        intro hk
        left
        congr 1
        exact f.injective (π.injective (by simpa using hk))
      · change w.get (right k) = a → right k = p a ∨ right k = q a
        rw [hright]
        intro hk
        right
        congr 1
        apply Fin.rev_injective
        exact π.injective (by simpa using hk)
    · rintro (rfl | rfl)
      · dsimp only [p]
        rw [hleft, f.apply_symm_apply, π.apply_symm_apply]
      · dsimp only [q]
        rw [hright, Fin.rev_rev, π.apply_symm_apply]
  have hF (a : Fin n) : w.length ≤ F w a := by
    rw [F, hturns, sum_insert (by simpa using (horder a).ne), sum_singleton]
    change w.length ≤ w.length - (f.symm (π.symm a)).val + (w.length - (n + (π.symm a).rev.val))
    rw [← hlen, Fin.val_rev]
    have ha := (π.symm a).isLt
    have hp := hf (π.symm a)
    omega
  exact paired_word_universal ⊤ w (universal_iff_exact ⊤ w) p q horder hturns hF

/-- An admissible first round followed by the reverse round is universal. -/
theorem many_maximal_drafts_universal
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    {n : ℕ} (f : Equiv.Perm (Fin n)) (hf : ∀ a, (f.symm a : ℕ) ≤ a + 1) :
    Universal ⊤ (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)) := by
  simpa using many_maximal_drafts_universal_map universal_iff_exact (Equiv.refl (Fin n)) f hf

end AnholcerEtAl2026

namespace AnholcerEtAl2026

private def DraftPerm (n : ℕ) := {f : Equiv.Perm (Fin n) // ∀ a, (f.symm a : ℕ) ≤ a + 1}
private def ForwardPerm (n : ℕ) := {q : Equiv.Perm (Fin n) // ∀ a, (q a : ℕ) ≤ a + 1}

private def reversePerm (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Equiv.permCongr Fin.revPerm

private theorem reversePerm_apply {n : ℕ} (f : Equiv.Perm (Fin n)) (x : Fin n) :
    reversePerm n f x = (f x.rev).rev := rfl

private theorem reversePerm_prop {n : ℕ} (f : Equiv.Perm (Fin n)) :
    (∀ a, (f.symm a : ℕ) ≤ a + 1) ↔ ∀ x, (reversePerm n f x : ℕ) ≤ x + 1 := by
  constructor
  · intro hf x
    have h := hf (f x.rev)
    rw [Equiv.symm_apply_apply] at h
    simp only [reversePerm_apply, Fin.val_rev] at h ⊢
    have hfx := (f x.rev).isLt
    have hx := x.isLt
    omega
  · intro h a
    have hp := h (f.symm a).rev
    simp only [reversePerm_apply, Fin.rev_rev, Equiv.apply_symm_apply, Fin.val_rev] at hp
    have ha := a.isLt
    have hfa := (f.symm a).isLt
    omega

private def draftToForward (n : ℕ) : DraftPerm n ≃ ForwardPerm n :=
  (reversePerm n).subtypeEquiv (reversePerm_prop ·)

private def firstChoice {n : ℕ} (p : Fin 2) : Fin (n + 2) := ⟨p.val, by omega⟩

private theorem decompose_prop {n : ℕ} (p : Fin (n+2)) (e : Equiv.Perm (Fin (n+1))) :
    (∀ a, ((Equiv.Perm.decomposeFin.symm (p,e)) a : ℕ) ≤ a + 1) ↔
      (p : ℕ) < 2 ∧ ∀ a, (e a : ℕ) ≤ a + 1 := by
  have hsucc (hp : (p : ℕ) < 2) (a : Fin (n+1)) :
      ((Equiv.Perm.decomposeFin.symm (p,e)) a.succ : ℕ) ≤ (a.succ : ℕ) + 1 ↔
        (e a : ℕ) ≤ a + 1 := by
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    by_cases h : (e a).succ = p
    · rw [h, Equiv.swap_apply_right]
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_succ] at hv ⊢
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
      simp only [Fin.val_succ]
      omega
  constructor
  · intro h
    have hz := h 0
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.val_zero, zero_add] at hz
    exact ⟨by omega, fun a => (hsucc (by omega) a).mp (h a.succ)⟩
  · rintro ⟨hp, he⟩ a
    refine Fin.cases ?_ (fun a => (hsucc hp a).mpr (he a)) a
    simp only [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.val_zero, zero_add]
    omega

private noncomputable def forwardStep (n : ℕ) : Fin 2 × ForwardPerm (n+1) ≃ ForwardPerm (n+2) := by
  refine Equiv.ofBijective (fun ⟨p,e⟩ => ⟨Equiv.Perm.decomposeFin.symm (firstChoice p,e.val),
    (decompose_prop _ _).mpr ⟨p.isLt, e.property⟩⟩) ⟨?_,?_⟩
  · rintro ⟨p,e⟩ ⟨q,f⟩ h
    have heq := Equiv.Perm.decomposeFin.symm.injective (congrArg Subtype.val h)
    exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) heq)) (Subtype.ext (congrArg Prod.snd heq))
  · intro q
    let p := Equiv.Perm.decomposeFin q.val
    have h : Equiv.Perm.decomposeFin.symm p = q.val := Equiv.Perm.decomposeFin.symm_apply_apply _
    have hp := (decompose_prop p.1 p.2).mp (h ▸ q.property)
    refine ⟨(⟨p.1.val,hp.1⟩,⟨p.2,hp.2⟩), Subtype.ext ?_⟩
    exact h

private theorem forwardCard (n : ℕ) : Nat.card (ForwardPerm (n+1)) = 2^n := by
  induction n with
  | zero =>
      letI : Subsingleton (ForwardPerm 1) := ⟨fun x y => Subtype.ext (Subsingleton.elim x.val y.val)⟩
      letI : Nonempty (ForwardPerm 1) := ⟨⟨Equiv.refl _, fun _ => Nat.le_succ _⟩⟩
      rw [Nat.card_unique]
      rfl
  | succ n ih =>
      rw [← Nat.card_congr (forwardStep n), Nat.card_prod, Nat.card_fin, ih, pow_succ, Nat.mul_comm]

private theorem draftCard (n : ℕ) (hn : 1 ≤ n) : Nat.card (DraftPerm n) = 2^(n-1) := by
  rw [Nat.card_congr (draftToForward n)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using forwardCard k

private def relabelDraft {n : ℕ} (p : Equiv.Perm (Fin n) × DraftPerm n) : List (Fin n) :=
  (List.ofFn (fun a => p.2.val a) ++ List.ofFn (fun a : Fin n => a.rev)).map p.1

private theorem relabelDraft_injective (n : ℕ) : Function.Injective (@relabelDraft n) := by
  rintro ⟨p,f⟩ ⟨q,g⟩ h
  have hw : List.ofFn (fun a => p (f.val a)) ++ List.ofFn (fun a : Fin n => p a.rev) =
      List.ofFn (fun a => q (g.val a)) ++ List.ofFn (fun a : Fin n => q a.rev) := by
    simp only [relabelDraft, List.map_append, List.map_ofFn] at h
    exact h
  have hpq : p = q := by
    have ht := congrArg (List.drop n) hw
    simp only [List.drop_append_of_le_length, List.length_ofFn, le_refl, List.drop_of_length_le,
      List.nil_append] at ht
    have hf := List.ofFn_inj.mp ht
    apply Equiv.ext
    intro a
    simpa only [Fin.rev_rev] using congrFun hf a.rev
  subst q
  have ht := congrArg (List.take n) hw
  simp only [List.take_append_of_le_length, List.length_ofFn, le_refl, List.take_of_length_le] at ht
  have hf := List.ofFn_inj.mp ht
  exact Prod.ext rfl (Subtype.ext (Equiv.ext fun a => p.injective (congrFun hf a)))

private def RelabelledDrafts (n : ℕ) := {w : List (Fin n) //
  ∃ π : Equiv.Perm (Fin n), ∃ f : DraftPerm n, w = relabelDraft (π,f)}

private theorem wordCard (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {w : List (Fin n) // ∃ π : Equiv.Perm (Fin n), ∃ f : Equiv.Perm (Fin n),
        (∀ a, (f.symm a : ℕ) ≤ a + 1) ∧
        w = (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π} =
      n.factorial * 2 ^ (n - 1) := by
  have hs : {w : List (Fin n) | ∃ π : Equiv.Perm (Fin n), ∃ f : Equiv.Perm (Fin n),
        (∀ a, (f.symm a : ℕ) ≤ a + 1) ∧
        w = (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π} =
      {w | ∃ π : Equiv.Perm (Fin n), ∃ f : DraftPerm n, w = relabelDraft (π,f)} := by
    ext w
    constructor
    · rintro ⟨π,f,hf,hw⟩
      exact ⟨π,⟨f,hf⟩,hw⟩
    · rintro ⟨π,f,hw⟩
      exact ⟨π,f.val,f.property,hw⟩
  change Nat.card ↥{w : List (Fin n) | ∃ π : Equiv.Perm (Fin n), ∃ f : Equiv.Perm (Fin n),
        (∀ a, (f.symm a : ℕ) ≤ a + 1) ∧
        w = (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π} = _
  rw [hs]
  change Nat.card (RelabelledDrafts n) = _
  let e : Equiv.Perm (Fin n) × DraftPerm n ≃ RelabelledDrafts n := Equiv.ofBijective
    (fun p => ⟨relabelDraft p, ⟨p.1,p.2,rfl⟩⟩)
    ⟨fun x y h => relabelDraft_injective n (congrArg Subtype.val h),
      fun ⟨w,π,f,hw⟩ => ⟨(π,f),Subtype.ext hw.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_perm, Nat.card_fin, draftCard n hn]

end AnholcerEtAl2026

open AnholcerEtAl2026

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ f : Equiv.Perm (Fin n), (∀ a, (f.symm a : ℕ) ≤ a + 1) →
      Universal ⊤ (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k))) ∧
    Nat.card {f : Equiv.Perm (Fin n) // ∀ a, (f.symm a : ℕ) ≤ a + 1} = 2 ^ (n - 1) ∧
    Nat.card {w : List (Fin n) // ∃ π : Equiv.Perm (Fin n), ∃ f : Equiv.Perm (Fin n),
        (∀ a, (f.symm a : ℕ) ≤ a + 1) ∧
        w = (List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π} =
      n.factorial * 2 ^ (n - 1) ∧
    ∀ π f : Equiv.Perm (Fin n), (∀ a, (f.symm a : ℕ) ≤ a + 1) →
      Universal ⊤ ((List.ofFn (fun p : Fin n => f p) ++ List.ofFn (fun k : Fin n => Fin.rev k)).map π) :=
  ⟨many_maximal_drafts_universal AnholcerEtAl2026.universal_iff_exact, draftCard n hn, wordCard n hn, many_maximal_drafts_universal_map AnholcerEtAl2026.universal_iff_exact⟩
