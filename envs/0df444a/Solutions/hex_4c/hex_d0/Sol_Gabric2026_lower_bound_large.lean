-- Prove2me | solution 1 for Gabric2026.lower_bound_large
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:37:19.541888+00:00
-- url     : https://prove2.me/submissions/169cf69a-cca4-41ee-83a1-05327f463f67

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

open Gabric2026

section
variable {α : Type*} [DecidableEq α] {u w : List α}

private theorem memPal : u ∈ palFactors w ↔ u <:+: w ∧ u ≠ [] ∧ u.reverse = u := by
  simp only [palFactors, factors, Finset.mem_filter, List.mem_toFinset, List.mem_flatMap,
    List.mem_inits, List.mem_tails, List.infix_iff_prefix_suffix]
  constructor
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩
  · rintro ⟨⟨s, ha, hb⟩, h⟩; exact ⟨⟨s, hb, ha⟩, h⟩

private theorem palMono (h : u <:+: w) : palFactors u ⊆ palFactors w := by
  intro v hv
  obtain ⟨h₁, h₂⟩ := memPal.mp hv
  exact memPal.mpr ⟨h₁.trans h, h₂⟩

private theorem newPrefix {a : α} (h : u ∈ palFactors (a :: w) \ palFactors w) :
    u <+: a :: w ∧ u ≠ [] ∧ u.reverse = u ∧ ¬ u <:+: w := by
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hf, he, hp⟩ := memPal.mp hu
  have hnot : ¬ u <:+: w := fun hw => hn (memPal.mpr ⟨hw, he, hp⟩)
  exact ⟨(List.infix_cons_iff.mp hf).resolve_right hnot, he, hp, hnot⟩

private theorem newBound (a : α) (w : List α) : (palFactors (a :: w) \ palFactors w).card ≤ 1 := by
  have unique : ∀ u ∈ palFactors (a :: w) \ palFactors w,
      ∀ v ∈ palFactors (a :: w) \ palFactors w, u <+: v → u = v := by
    intro u hu v hv huv
    obtain ⟨_, _, hp, hn⟩ := newPrefix hu
    obtain ⟨hv', _, hq, _⟩ := newPrefix hv
    have hs' : u <:+ v := by simpa only [hp, hq] using List.reverse_suffix.mpr huv
    obtain ⟨t, ht⟩ := hv'
    obtain ⟨s, hs⟩ := hs'
    cases s with
    | nil => exact hs
    | cons b s =>
      rw [← hs, List.cons_append, List.cons_append] at ht
      exact (hn ⟨s, t, (List.cons.inj ht).2⟩).elim
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rcases List.prefix_or_prefix_of_prefix (newPrefix hu).1 (newPrefix hv).1 with h | h
  · exact unique u hu v hv h
  · exact (unique v hv u hu h).symm

private theorem palBound (w : List α) : (palFactors w).card ≤ w.length := by
  induction w with
  | nil => simp [palFactors, factors]
  | cons a w ih =>
    have sub := palMono (List.suffix_cons a w).isInfix
    have diff := newBound a w
    rw [List.length_cons, ← Finset.card_sdiff_add_card_eq_card sub]
    omega

end

private theorem richStep {α : Type*} [DecidableEq α] {a : α} {w : List α} (h : IsRich (a :: w)) :
    IsRich w ∧ ∃ p ∈ palFactors (a :: w) \ palFactors w, p.head? = some a := by
  have hb := palBound w
  have hs := palMono (List.suffix_cons a w).isInfix
  have hc := Finset.card_sdiff_add_card_eq_card hs
  unfold IsRich at *
  rw [List.length_cons] at h
  have hu := newBound a w
  refine ⟨by omega, ?_⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (palFactors (a :: w) \ palFactors w).card by omega)
  obtain ⟨pref, hn, _⟩ := newPrefix hp
  obtain ⟨t,rfl,_⟩ := (List.prefix_cons_iff.mp pref).resolve_left hn
  exact ⟨_, hp, rfl⟩

private theorem revRich {α : Type*} [DecidableEq α] {w : List α} (h : IsRich w) : IsRich w.reverse := by
  have incl : palFactors w ⊆ palFactors w.reverse := by
    intro p hp
    obtain ⟨hi, hn, hr⟩ := memPal.mp hp
    exact memPal.mpr ⟨by simpa only [hr] using hi.reverse, hn, hr⟩
  apply le_antisymm (palBound _)
  rw [List.length_reverse, ← show (palFactors w).card = _ from h]
  exact Finset.card_le_card incl

private abbrev Word := List (Fin 2)
private def enc (a : Fin 2) (x : Word) := x.flatMap fun b => if b = a then [a] else [a,b]
private def mark (a : Fin 2) (x : Word) := enc a x ++ [a]

variable (a : Fin 2)

private theorem markCons (b : Fin 2) (x : Word) : mark a (b :: x) =
    if b = a then a :: mark a x else a :: b :: mark a x := by
  by_cases h : b = a <;> simp [mark, enc, h]

private theorem markHead (x : Word) : (mark a x).head? = some a := by
  cases x with
  | nil => rfl
  | cons b x => rw [markCons]; split <;> rfl

private theorem markInj : Function.Injective (mark a) := by
  intro x
  induction x with
  | nil =>
    rintro (_ | ⟨b, y⟩) h
    · rfl
    · rw [markCons] at h
      change [a] = _ at h
      split at h
      · have he := (List.cons.inj h).2
        have := markHead a y
        rw [← he] at this; contradiction
      · simp at h
  | cons b x ih =>
    rintro (_ | ⟨c, y⟩) h
    · rw [markCons] at h
      change _ = [a] at h
      split at h
      · have he := (List.cons.inj h).2
        have := markHead a x
        rw [he] at this; contradiction
      · simp at h
    rw [markCons, markCons] at h
    split at h <;> split at h
    · simp only [List.cons.injEq] at h
      congr 1 <;> first | assumption | exact ih h.2 | solve_by_elim | grind
    · have := congrArg List.head? (List.cons.inj h).2
      rw [markHead, List.head?_cons] at this; grind
    · have := congrArg List.head? (List.cons.inj h).2
      rw [markHead, List.head?_cons] at this; grind
    · simp only [List.cons.injEq] at h
      exact congr (congrArg List.cons h.2.1) (ih h.2.2)

private theorem markRev (x : Word) : (mark a x).reverse = mark a x.reverse := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [markCons, List.reverse_cons]
    split <;> rename_i h <;> simp only [List.reverse_cons, ih] <;>
      simp [mark, enc, h]

private theorem markFactor {p x : Word} (h : p <:+: x) : mark a p <:+: mark a x := by
  obtain ⟨s,t,rfl⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, mark a t = a :: v := by
    cases he : mark a t with
    | nil => have := markHead a t; rw [he] at this; contradiction
    | cons b v =>
      have := markHead a t; rw [he, List.head?_cons] at this
      exact ⟨v, by rw [Option.some.inj this]⟩
  refine ⟨enc a s, v, ?_⟩
  simp only [mark, enc, List.flatMap_append, List.append_assoc] at hv ⊢
  rw [hv]; rfl

private def extras (x : Word) := (palFactors x).filter fun p => p.head? ≠ some a

private theorem numExtras {x : Word} (hx : IsRich x) :
    (mark a x).length ≤ (palFactors x).card + 1 + (extras a x).card := by
  induction x with
  | nil => simp [mark, enc]; omega
  | cons b x ih =>
    obtain ⟨ht, p, hp, he⟩ := richStep hx
    have hs : extras a x ⊆ extras a (b :: x) := Finset.filter_subset_filter _
      (palMono (List.suffix_cons b x).isInfix)
    specialize ih ht
    unfold IsRich at ht hx
    rw [markCons, hx, List.length_cons]
    split
    · rw [List.length_cons]; have := Finset.card_le_card hs; omega
    · rename_i h
      have hs' : insert p (extras a x) ⊆ extras a (b :: x) := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, by simpa only [he, ne_eq,
          Option.some.injEq] using h⟩, hs⟩
      have hnot : p ∉ extras a x := fun hh => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mp hh).1
      have := Finset.card_le_card hs'
      rw [Finset.card_insert_of_notMem hnot] at this
      rw [List.length_cons, List.length_cons]; omega

private theorem encRich {x : Word} (hx : IsRich x) : IsRich (mark a x) ∧
    palFactors (mark a x) = (insert [] (palFactors x)).image (mark a) ∪
      (extras a x).image (fun p => (enc a p).tail) := by
  let big := insert [] (palFactors x)
  let f := fun p : Word => (enc a p).tail
  have he : [] ∉ palFactors x := fun h => (memPal.mp h).2.1 rfl
  have bm : ∀ p ∈ big, mark a p ∈ palFactors (mark a x) := by
    intro p hp
    have h : p <:+: x ∧ p.reverse = p := by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨List.nil_infix, rfl⟩
      · exact ⟨(memPal.mp hp).1, (memPal.mp hp).2.2⟩
    exact memPal.mpr ⟨markFactor a h.1, by simp [mark], by rw [markRev, h.2]⟩
  have strip : ∀ p ∈ extras a x, mark a p = a :: (f p ++ [a]) ∧
      f p ≠ [] ∧ (f p).head? ≠ some a := by
    intro p hp
    obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hp
    cases p with
    | nil => exact ((memPal.mp hm).2.1 rfl).elim
    | cons b p =>
      have hb : b ≠ a := by simpa using hh
      simp [f, mark, enc, hb]
  have small : ∀ p ∈ extras a x, f p ∈ palFactors (mark a x) := by
    intro p hp
    obtain ⟨hf,hn,_⟩ := strip p hp
    obtain ⟨hi,_,hr⟩ := memPal.mp (bm p (Finset.mem_insert_of_mem (Finset.mem_filter.mp hp).1))
    rw [hf] at hi hr
    refine memPal.mpr ⟨(List.infix_cons List.infix_append_left).trans hi, hn, ?_⟩
    simpa using hr
  have dis : Disjoint (big.image (mark a)) ((extras a x).image f) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp hv
    exact (strip q hq).2.2 (by rw [hq', markHead])
  have inj : Set.InjOn f (extras a x) := by
    intro p hp q hq eq
    apply markInj a
    rw [(strip p hp).1, (strip q hq).1, eq]
  have incl : big.image (mark a) ∪ (extras a x).image f ⊆ palFactors (mark a x) := by
    apply Finset.union_subset
    · exact Finset.image_subset_iff.mpr bm
    · exact Finset.image_subset_iff.mpr small
  have large : (mark a x).length ≤ (big.image (mark a) ∪ (extras a x).image f).card := by
    rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ (markInj a),
      Finset.card_image_of_injOn inj, Finset.card_insert_of_notMem he]
    exact numExtras a hx
  exact ⟨le_antisymm (palBound _) (large.trans (Finset.card_le_card incl)),
    (Finset.eq_of_subset_of_card_le incl ((palBound _).trans large)).symm⟩

private theorem rightForm (x : Word) : (mark 1 x.reverse).reverse = 1 :: subH x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons]
    have eq : (enc 1 x.reverse).reverse = subH x := by simpa [mark] using ih
    have app : enc 1 (x.reverse ++ [b]) = enc 1 x.reverse ++ enc 1 [b] := by simp [enc]
    rw [mark, app, List.reverse_append, List.reverse_append, eq]
    fin_cases b <;> simp [enc, subH]


private theorem noPair (b : Fin 2) (h : a ≠ b) (x : Word) : ¬ [b,b] <:+: mark a x := by
  induction x with
  | nil => intro hi; have := hi.length_le; simp [mark, enc] at this
  | cons c x ih =>
    rw [markCons]
    split
    · simp [List.infix_cons_iff, Ne.symm h, ih]
    · intro hi
      rcases List.infix_cons_iff.mp hi with hp | hi
      · exact h (List.cons_prefix_cons.mp hp).1.symm
      rcases List.infix_cons_iff.mp hi with hp | hi
      · obtain ⟨t,ht⟩ := (List.cons_prefix_cons.mp hp).2
        have he := markHead a x
        rw [← ht] at he
        exact h (Option.some.inj he).symm
      exact ih hi

private theorem hasPair {p : Word} (h : a ∈ p) : [a,a] <:+: mark a p := by
  have hsingle : [a] <:+: p := (List.singleton_infix_iff _ _).mpr h
  simpa [mark, enc] using markFactor a hsingle

private theorem stripPair {p : Word} (hp : a ∈ p) (he : p.head? ≠ some a) (hr : p.reverse = p) :
    [a,a] <:+: (enc a p).tail := by
  have hi := hasPair a hp
  have hv := (markRev a p).trans (congrArg (mark a) hr)
  cases p with
  | nil => contradiction
  | cons b p =>
    have hb : b ≠ a := by simpa using he
    let q := b :: enc a p
    have eq : mark a (b :: p) = a :: (q ++ [a]) := by simp [mark, enc, hb, q]
    have hq : q.reverse = q := by rw [eq] at hv; simpa using hv
    have np : ¬ [a,a] <+: a :: (q ++ [a]) := by simp [q, Ne.symm hb]
    rw [eq] at hi
    have hi' := (List.infix_cons_iff.mp hi).resolve_left np
    have rev := hi'.reverse
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, hq, List.nil_append,
      List.singleton_append] at rev
    have inside := (List.infix_cons_iff.mp rev).resolve_left
      (show ¬ [a,a] <+: a :: q by simp [q, Ne.symm hb])
    simpa [q, enc, hb] using inside

private def forced (x : Word) := (palFactors (mark a x)).filter fun p => [a,a] <:+: p

private theorem countForced {x : Word} (hx : IsRich x) (b : Fin 2) (h : a ≠ b) (s : ℕ)
    (hs : ¬ List.replicate (s+1) b <:+: x) : (enc a x).length ≤ (forced a x).card + 2*s := by
  obtain ⟨hr,hdecomp⟩ := encRich a hx
  let plain := fun n => List.replicate n b
  let left := (Finset.range (s+1)).image (fun n => mark a (plain n))
  let right := (Finset.Icc 1 s).image (fun n => (enc a (plain n)).tail)
  have same (p : Word) (hi : p <:+: x) (ha : a ∉ p) : p = plain p.length ∧ p.length ≤ s := by
    have eq : p = plain p.length := by
      apply List.eq_replicate_length.mpr
      intro c hc
      have : c ≠ a := by rintro rfl; contradiction
      omega
    refine ⟨eq, ?_⟩
    by_contra! hlt
    apply hs
    apply List.IsInfix.trans _ hi
    exact (show List.replicate (s+1) b <:+: plain p.length from
      List.infix_replicate_iff.mpr (by simp; omega)) |>.trans
        (show plain p.length <:+: p by rw [← eq])
  have incl : palFactors (mark a x) ⊆ forced a x ∪ left ∪ right := by
    intro u hu
    by_cases hh : [a,a] <:+: u
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hh⟩))
    rw [hdecomp] at hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      have hi : p <:+: x := by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact List.nil_infix
        · exact (memPal.mp hp).1
      obtain ⟨eq,hl⟩ := same p hi (fun ha => hh (hasPair a ha))
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p.length, Finset.mem_range.mpr (by omega), congrArg (mark a) eq.symm⟩))
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hm, hh'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi,hn,hpal⟩ := memPal.mp hm
      obtain ⟨eq,hl⟩ := same p hi (fun ha => hh (stripPair a ha hh' hpal))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.length,
        Finset.mem_Icc.mpr ⟨List.length_pos_iff.mpr hn, hl⟩, congrArg (fun t => (enc a t).tail) eq.symm⟩)
  have hleft : left.card ≤ s + 1 := Finset.card_image_le.trans (by simp)
  have hright : right.card ≤ s := Finset.card_image_le.trans (by simp)
  have c := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have c' := Finset.card_union_le (forced a x) left
  unfold IsRich at hr
  rw [hr, mark, List.length_append, List.length_singleton] at c
  omega

private theorem richRun (n : ℕ) : IsRich (List.replicate n a) := by
  let f := fun i : ℕ => List.replicate (i+1) a
  have hinj : Function.Injective f := by
    intro i j h
    simpa [f] using congrArg List.length h
  apply le_antisymm (palBound _)
  rw [List.length_replicate, ← Finset.card_range n]
  apply Finset.card_le_card_of_injOn f _ hinj.injOn
  intro i hi
  have hl := Finset.mem_range.mp hi
  exact memPal.mpr ⟨List.infix_replicate_iff.mpr (by simp [f]; omega), by simp [f],
    List.reverse_replicate⟩

private theorem richAlternating (n : ℕ) : IsRich (enc 0 (List.replicate n 1)) := by
  have hr := (encRich 0 (richRun 1 n)).1
  have h := revRich hr
  rw [mark, List.reverse_append, List.reverse_singleton, List.singleton_append] at h
  simpa using revRich (richStep h).1

private theorem reverseAlternating (n : ℕ) :
    (enc 1 (List.replicate n 0)).reverse = enc 0 (List.replicate n 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n + 1) (0 : Fin 2) = List.replicate n 0 ++ [0] by
      exact (List.replicate_append_replicate (m := 1)).symm, List.replicate_succ]
    unfold enc at *
    rw [List.flatMap_append, List.reverse_append, ih]
    rfl

private theorem lengthAlternating (n : ℕ) : (enc 0 (List.replicate n 1)).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (0 :: 1 :: enc 0 (List.replicate n 1)).length = _
    simp [ih]; omega

private theorem prefixRun (n : ℕ) (x : Word) (hp : List.replicate (n+1) a <+: mark a x) :
    List.replicate n a <+: x := by
  induction n generalizing x with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases x with
    | nil => have := hp.length_le; simp [mark, enc] at this
    | cons b x =>
      rw [markCons, List.replicate_succ] at hp
      split at hp
      · rename_i h
        rw [List.replicate_succ]
        exact List.cons_prefix_cons.mpr ⟨h.symm, ih x (List.cons_prefix_cons.mp hp).2⟩
      · rename_i h
        have hp' := (List.cons_prefix_cons.mp hp).2
        rw [List.replicate_succ] at hp'
        exact (h (List.cons_prefix_cons.mp hp').1.symm).elim

private theorem reflectRun (n : ℕ) (x : Word) (hi : List.replicate (n+1) a <:+: mark a x) :
    List.replicate n a <:+: x := by
  induction x with
  | nil =>
    have := hi.length_le
    simp [mark, enc] at this
    simp [this]
  | cons b x ih =>
    rcases List.infix_cons_iff (a := a) (l₂ := (mark a (b :: x)).tail) (l₁ := List.replicate (n+1) a) with ⟨h,_⟩
    have eq : a :: (mark a (b :: x)).tail = mark a (b :: x) := by
      rw [markCons]; split <;> rfl
    rcases h (by rw [eq]; exact hi) with hp | hi'
    · rw [eq] at hp
      exact (prefixRun a _ _ hp).isInfix
    · apply List.infix_cons
      apply ih
      rw [markCons] at hi'
      split at hi'
      · exact hi'
      · rename_i h
        rcases List.infix_cons_iff.mp hi' with hp | hf
        · rw [List.replicate_succ] at hp
          exact (h (List.cons_prefix_cons.mp hp).1.symm).elim
        · exact hf

private theorem encEnd {b : Fin 2} (h : a ≠ b) (x : Word) (he : ∃ t, x = t ++ [b]) :
    ∃ u, enc a x = u ++ [b] := by
  obtain ⟨t,rfl⟩ := he
  exact ⟨enc a t ++ [a], by simp [enc, Ne.symm h]⟩

private theorem starts {b : Fin 2} (h : a ≠ b) (x z : Word) (he : ∃ t, x = t ++ [b])
    (hs : ∃ r t, 1 ≤ r ∧ x = List.replicate r a ++ (b :: t) ∧ ¬ List.replicate (r+1) a <:+: x) :
    ∃ r t, 1 ≤ r ∧ enc a x ++ (enc b z).reverse = List.replicate r a ++ (b :: t) ∧
        ¬ List.replicate (r+1) a <:+: (enc a x ++ (enc b z).reverse) := by
  obtain ⟨r,t,hr,ht,hn⟩ := hs
  refine ⟨r+1, enc a t ++ (enc b z).reverse, by omega, ?_, ?_⟩
  · have eq : enc a (List.replicate r a) = List.replicate r a := by
      clear ht hn hr
      induction r with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ]; unfold enc at *; simp [ih]
    have step : enc a x = enc a (List.replicate r a) ++ a :: b :: enc a t := by
      rw [ht]; simp [enc, Ne.symm h]
    rw [step, eq, show List.replicate (r+1) a = List.replicate r a ++ [a] from
      (List.replicate_append_replicate (m := 1)).symm]
    simp
  · intro hi
    rcases List.infix_append_iff_ne_nil.mp hi with hx | hz | ⟨u,v,hu,_,eq,hp,_⟩
    · exact hn (reflectRun a _ _ (List.infix_append_of_infix_left hx))
    · have pair : [a,a] <:+: List.replicate (r + 1 + 1) a :=
        List.infix_replicate_iff.mpr (by simp)
      have hf : [a,a] <:+: enc b z := by simpa using (pair.trans hz).reverse
      exact noPair b a h.symm z (List.infix_append_of_infix_left hf)
    · obtain ⟨w, hw⟩ := encEnd a h x he
      have pref := List.reverse_prefix.mpr hp
      rw [hw, List.reverse_append, List.reverse_singleton, List.singleton_append] at pref
      obtain ⟨l, hl,_⟩ := (List.prefix_cons_iff.mp pref).resolve_left (by simpa using hu)
      have : b ∈ u := List.mem_reverse.mp (by rw [hl]; simp)
      exact h (List.eq_of_mem_replicate (a := a) (n := r + 1 + 1)
        (by rw [eq]; exact List.mem_append_left _ this)).symm

private theorem endRun {b : Fin 2} {x : Word} {s : ℕ} {t : Word} (hs : 1 ≤ s)
    (h : x = t ++ a :: List.replicate s b) : ∃ w, x = w ++ [b] := by
  cases s with
  | zero => omega
  | succ n =>
    rw [h, show List.replicate (n+1) b = List.replicate n b ++ [b] from
      (List.replicate_append_replicate (m := 1)).symm]
    exact ⟨t ++ a :: List.replicate n b, by simp⟩

private theorem joinRich (x z : Word) (hx : IsRich x) (hz : IsRich z)
    (s t : ℕ) (hxs : List.replicate s 1 <:+ x) (hzt : List.replicate t 0 <:+ z)
    (ns : ¬ List.replicate (s+1) 1 <:+: x) (nt : ¬ List.replicate (t+1) 0 <:+: z)
    (ex : ∃ w, x = w ++ [1]) (ez : ∃ w, z = w ++ [0]) :
    IsRich (enc 0 x ++ (enc 1 z).reverse) := by
  let w := enc 0 x ++ (enc 1 z).reverse
  let seam := enc 0 (List.replicate (s+t) 1)
  have hl : mark 0 x <:+: w := by
    obtain ⟨v,hv⟩ := encEnd 1 (by decide : (1 : Fin 2) ≠ 0) z ez
    unfold w mark
    rw [hv, List.reverse_append, List.reverse_singleton, ← List.append_assoc]
    exact List.infix_append_left
  have hr : (mark 1 z).reverse <:+: w := by
    obtain ⟨v,hv⟩ := encEnd 0 (by decide : (0 : Fin 2) ≠ 1) x ex
    unfold w mark
    rw [hv, List.reverse_append, List.reverse_singleton, List.append_assoc]
    exact List.infix_append_right
  have hs : seam <:+: w := by
    obtain ⟨u,hu⟩ := hxs
    obtain ⟨v,hv⟩ := hzt
    refine ⟨enc 0 u, (enc 1 v).reverse, ?_⟩
    unfold w seam
    rw [← hu, ← hv, ← List.replicate_append_replicate]
    have rev := reverseAlternating t
    unfold enc at *
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.reverse_append, rev]
    simp only [List.append_assoc]
  have l0 : forced 0 x ⊆ palFactors w := fun _ hp => palMono hl (Finset.mem_filter.mp hp).1
  have l1 : forced 1 z ⊆ palFactors w := by
    intro p hp
    obtain ⟨hi,hn,hp⟩ := memPal.mp (Finset.mem_filter.mp hp).1
    exact memPal.mpr ⟨(show p <:+: (mark 1 z).reverse by simpa only [hp] using hi.reverse).trans hr,hn,hp⟩
  have ds : Disjoint (forced 0 x) (forced 1 z) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact noPair 1 0 (by decide) z ((Finset.mem_filter.mp hp).2.trans
      (memPal.mp (Finset.mem_filter.mp hq).1).1)
  have alt : ∀ a : Fin 2, ¬ [a,a] <:+: seam := by
    intro b hb
    fin_cases b
    · have rev : [0,0] <:+: enc 1 (List.replicate (s+t) 0) := by
        rw [← List.reverse_infix, reverseAlternating]
        exact hb
      exact noPair 1 0 (by decide) _ (List.infix_append_of_infix_left rev)
    · exact noPair 0 1 (by decide) _ (List.infix_append_of_infix_left hb)
  have ds' : Disjoint (forced 0 x ∪ forced 1 z) (palFactors seam) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_union.mp hp with h | h
    · exact alt 0 ((Finset.mem_filter.mp h).2.trans (memPal.mp hq).1)
    · exact alt 1 ((Finset.mem_filter.mp h).2.trans (memPal.mp hq).1)
  have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset l0 l1) (palMono hs))
  have hseam : (palFactors seam).card = 2*(s+t) :=
    (show (palFactors seam).card = seam.length from richAlternating _).trans (lengthAlternating _)
  rw [Finset.card_union_of_disjoint ds', Finset.card_union_of_disjoint ds, hseam] at hc
  have c0 := countForced 0 hx 1 (by decide) _ ns
  have c1 := countForced 1 hz 0 (by decide) _ nt
  apply le_antisymm (palBound _)
  rw [List.length_append, List.length_reverse]
  unfold w at hc
  omega

private theorem admissibleJoin (x y : List (Fin 2)) (hx : Admissible x) (hy : Admissible y) :
    Admissible (join x y) := by
  have left : subL x = enc 0 x := by
    unfold subL enc
    congr 1
    funext b
    fin_cases b <;> rfl
  have right : subH y = (enc 1 y.reverse).reverse := by
    have eq := rightForm y
    rw [mark, List.reverse_append, List.reverse_singleton, List.singleton_append] at eq
    exact (List.cons.inj eq).2.symm
  rw [join, left, right]
  obtain ⟨hx,hpre,s,u,hs,hu,ns⟩ := hx
  obtain ⟨hy,⟨t,v,ht,hv,nt⟩,r,l,hr,hl,nr⟩ := hy
  have ex := endRun 0 hs hu
  have hrz : y.reverse = v.reverse ++ 1 :: List.replicate t 0 := by rw [hv]; simp
  have ez := endRun 1 ht hrz
  have hpost : ∃ n t, 1 ≤ n ∧ y.reverse = List.replicate n 1 ++ (0 :: t) ∧
      ¬ List.replicate (n+1) 1 <:+: y.reverse := by
    refine ⟨r, l.reverse, hr, by rw [hl]; simp, ?_⟩
    intro h
    exact nr (by simpa using h.reverse)
  refine ⟨joinRich x y.reverse hx (revRich hy) s t ?_ ?_ ns ?_ ex ez,
    starts 0 (by decide : (0 : Fin 2) ≠ 1) x y.reverse ex hpre, ?_⟩
  · rw [hu]; exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
  · rw [hrz]; exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
  · intro h; exact nt (by simpa using h.reverse)
  · obtain ⟨m,t',hm,eq,hn⟩ := starts 1 (by decide : (1 : Fin 2) ≠ 0) y.reverse x ez hpost
    refine ⟨m,t'.reverse,hm,?_,?_⟩
    · simpa using congrArg List.reverse eq
    · intro h; exact hn (by simpa using h.reverse)

private theorem tree_estimate (m f a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ham : a ≤ m) (hbm : b ≤ m) (hf : m < a + b + f) :
    a * b * leavesAux f m (a, b) ≤ m ^ 2 ∧
    m ^ 2 + 3 * a * b ≤ 5 * a * b * leavesAux f m (a, b) + a ^ 2 + b ^ 2 := by
  induction f generalizing a b with
  | zero =>
    rw [leavesAux, mul_one, mul_one]
    constructor
    · simpa [sq] using Nat.mul_le_mul ham hbm
    · nlinarith [Nat.pow_le_pow_left (show m ≤ a + b by omega) 2]
  | succ f ih =>
    rw [leavesAux]
    by_cases hs : m < a + b
    · rw [if_pos hs, mul_one, mul_one]
      constructor
      · simpa [sq] using Nat.mul_le_mul ham hbm
      · nlinarith [Nat.pow_le_pow_left hs.le 2]
    rw [if_neg hs, child, child]
    obtain ⟨lu, ll⟩ := ih a (a + b) ha (by omega) ham (by omega) (by omega)
    obtain ⟨ru, rl⟩ := ih (a + b) b (by omega) hb (by omega) hbm (by omega)
    constructor <;> apply Nat.le_of_mul_le_mul_left _ (show 0 < a + b by omega)
    · linarith only [Nat.mul_le_mul_left b lu, Nat.mul_le_mul_left a ru]
    · linarith only [Nat.mul_le_mul_left b ll, Nat.mul_le_mul_left a rl]


private theorem zeroStep {w : Word} (h : Admissible w) : Admissible (0 :: w) := by
  obtain ⟨hr,⟨r,t,hr',ht,hn⟩,⟨s,u,hs,hu,hm⟩⟩ := h
  have fresh : List.replicate (r+1) 0 ∈ palFactors (0 :: w) \ palFactors w := by
    refine Finset.mem_sdiff.mpr ⟨memPal.mpr ⟨?_, by simp, List.reverse_replicate⟩,
      fun hp => hn (memPal.mp hp).1⟩
    rw [ht, List.replicate_succ]
    exact (List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append _ _⟩).isInfix
  refine ⟨?_,⟨r+1,t,by omega,by rw [ht, List.replicate_succ, List.cons_append],?_⟩,
    ⟨s,0::u,hs,by rw [hu]; rfl,?_⟩⟩
  · apply le_antisymm (palBound _)
    have hpos := Finset.card_pos.mpr ⟨_, fresh⟩
    rw [List.length_cons, ← Finset.card_sdiff_add_card_eq_card (palMono (List.suffix_cons 0 w).isInfix)]
    unfold IsRich at hr
    omega
  · intro hi
    rw [List.replicate_succ] at hi
    rcases List.infix_cons_iff.mp hi with p | p
    · exact hn (List.cons_prefix_cons.mp p).2.isInfix
    · exact hn ((List.suffix_cons _ _).isInfix.trans p)
  · intro hi
    rcases List.infix_cons_iff.mp hi with p | p
    · rw [List.replicate_succ] at p
      exact (by decide : (1 : Fin 2) ≠ 0) (List.cons_prefix_cons.mp p).1
    · exact hm p

private theorem pad {w : Word} (h : Admissible w) (n : ℕ) : Admissible (List.replicate n 0 ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [List.replicate_succ, List.cons_append]; exact zeroStep ih

private def weight (a b : ℕ) : Word → ℕ
  | [] => 0
  | i :: t => (if i = 0 then a else b) + weight a b t

private theorem wAppend (a b : ℕ) (u v : Word) : weight a b (u ++ v) = weight a b u + weight a b v := by
  induction u with
  | nil => simp [weight]
  | cons c t ih => simp [weight, ih, add_assoc]

private theorem wLength (u : Word) : weight 1 1 u = u.length := by
  induction u with
  | nil => rfl
  | cons c t ih => simp [weight, ih, add_comm]

private theorem wLeft (a b : ℕ) (u : Word) : weight a b (subL u) = weight a (a+b) u := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    unfold subL at *
    fin_cases c <;> simp [weight, ih, add_assoc]

private theorem wRight (a b : ℕ) (u : Word) : weight a b (subH u) = weight (a+b) b u := by
  induction u with
  | nil => rfl
  | cons c t ih =>
    unfold subH at *
    fin_cases c <;> simp [weight, ih, add_assoc]

private theorem leftInj : Function.Injective subL := by
  intro x y h
  have eq (t : Word) : subL t = enc 0 t := by
    unfold subL enc
    congr 1
    funext b
    fin_cases b <;> rfl
  apply markInj 0
  rw [mark, mark, ← eq, ← eq, h]

private theorem rightInj : Function.Injective subH := by
  intro x y h
  have e := (rightForm x).trans ((congrArg (List.cons 1) h).trans (rightForm y).symm)
  exact List.reverse_injective (markInj 1 (List.reverse_injective e))

private def family (a b m l : ℕ) : Prop :=
  ∃ f : Fin (2^l) → Word, Function.Injective f ∧ (∀ i, Admissible (f i)) ∧
    (∀ i j u v, weight u v (f i) = weight u v (f j)) ∧ (∀ i, weight a b (f i) ≤ 4*m*l)

private theorem baseFamily {a b m : ℕ} (ha : a ≤ m) (hb : b ≤ m) : family a b m 1 := by
  let f : Fin (2^1) → Word := fun i => if i = 0 then [0,0,1,1] else [0,1,0,1]
  refine ⟨f,?_,?_,?_,?_⟩
  · unfold Function.Injective
    dsimp [f]
    decide
  · intro i
    fin_cases i
    · exact ⟨by decide, ⟨2,[1],by decide,rfl,by decide⟩,⟨2,[0],by decide,rfl,by decide⟩⟩
    · exact ⟨by decide, ⟨1,[0,1],by decide,rfl,by decide⟩,⟨1,[0,1],by decide,rfl,by decide⟩⟩
  · intro i j u v
    simp only [f]; split <;> split <;> simp [weight] <;> omega
  · intro i
    simp only [f]; split <;> simp [weight] <;> omega

private theorem mergeFamily {a b m l r : ℕ} (hx : family a (a+b) m l) (hy : family (a+b) b m r) :
    family a b m (l+r) := by
  obtain ⟨x,xi,xa,xw,xb⟩ := hx
  obtain ⟨y,yi,ya,yw,yb⟩ := hy
  let e : Fin (2^(l+r)) ≃ Fin (2^l) × Fin (2^r) :=
    (finCongr (pow_add 2 l r)).trans finProdFinEquiv.symm
  refine ⟨fun i => join (x (e i).1) (y (e i).2), ?_,fun i => admissibleJoin _ _ (xa _) (ya _),?_,?_⟩
  · intro i j h
    have len : (subL (x (e i).1)).length = (subL (x (e j).1)).length := by
      rw [← wLength, ← wLength, wLeft, wLeft, xw (e i).1 (e j).1]
    obtain ⟨left,right⟩ := List.append_inj h len
    exact e.injective (Prod.ext (xi (leftInj left)) (yi (rightInj right)))
  · intro i j u v
    simp only [join, wAppend, wLeft, wRight]
    rw [xw (e i).1 (e j).1, yw (e i).2 (e j).2]
  · intro i
    simp only [join, wAppend, wLeft, wRight, Nat.mul_add]
    exact Nat.add_le_add (xb _) (yb _)

private theorem buildFamily (m f a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    family a b m (leavesAux f m (a,b)) := by
  induction f generalizing a b with
  | zero => exact baseFamily ha hb
  | succ f ih =>
    rw [leavesAux]
    by_cases h : m < a + b
    · rw [if_pos h]; exact baseFamily ha hb
    · rw [if_neg h, child, child]
      exact mergeFamily (ih _ _ ha (by omega)) (ih _ _ (by omega) hb)

private theorem familyCount (q m : ℕ) (hq : 1 ≤ q) (hm : 4*q^3 ≤ m) :
    2 ^ leafCount q ≤ A m := by
  classical
  have tree := tree_estimate q q 1 1 (by decide) (by decide) hq hq (by omega)
  have le : leafCount q ≤ q ^ 2 := by simpa [leafCount] using tree.1
  obtain ⟨f,fi,fa,fw,fb⟩ := buildFamily q q 1 1 hq hq
  let k : Fin (2 ^ leafCount q) := ⟨0, by positivity⟩
  have len (i : Fin (2 ^ leafCount q)) : (f i).length = (f k).length := by
    rw [← wLength, ← wLength, fw i k]
  have hl : (f k).length ≤ m := by
    rw [← wLength]
    exact (fb k).trans ((Nat.mul_le_mul_left (4*q) le).trans (by nlinarith))
  let p := List.replicate (m - (f k).length) (0 : Fin 2)
  have existsF (i : Fin (2 ^ leafCount q)) : ∃ w : Fin m → Fin 2, List.ofFn w = p ++ f i := by
    have eq : (p ++ f i).length = m := by rw [List.length_append, len i]; simp [p, hl]
    exact ⟨_,(List.ofFn_congr eq (p ++ f i).get).symm.trans (List.ofFn_get _)⟩
  choose F hF using existsF
  have inj : Function.Injective F := by
    intro i j he
    exact fi (List.append_cancel_left ((hF i).symm.trans ((congrArg List.ofFn he).trans (hF j))))
  unfold A
  have incl : Finset.univ.image F ⊆ Finset.univ.filter (fun w : Fin m → Fin 2 => Admissible (List.ofFn w)) := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hF]; exact pad (fa _) _⟩
  simpa only [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card incl

private theorem binaryLower : ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ m : ℕ, 4 ≤ m →
    γ₂ * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ Real.log (A m : ℝ) := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 80, by positivity, ?_⟩
  intro m hm
  let P := fun q : ℕ => 4*q^3 ≤ m
  let q := Nat.findGreatest P m
  have hq : 1 ≤ q := Nat.le_findGreatest (by omega) (show P 1 by simpa [P])
  have hsmall : 4*q^3 ≤ m := Nat.findGreatest_spec (by omega : 1 ≤ m) (show P 1 by simpa [P])
  have hbig : m < 4*(q+1)^3 := by
    by_contra! h
    have le : q+1 ≤ m := by nlinarith [Nat.pow_le_pow_right (show 0 < q+1 by omega) (by decide : 1 ≤ 3)]
    have : q+1 ≤ q := Nat.le_findGreatest le (show P (q+1) from h)
    omega
  have hm' : m ≤ (4*q)^3 := by
    have := Nat.pow_le_pow_left (show q+1 ≤ 2*q by omega) 3
    nlinarith
  have len : (m : ℝ)^((2 : ℝ)/3) ≤ (4*(q : ℝ))^2 := by
    have hcast : (m : ℝ) ≤ (4*(q : ℝ))^3 := by exact_mod_cast hm'
    refine (Real.rpow_le_rpow (by positivity) hcast (by norm_num : (0:ℝ) ≤ 2/3)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hl : q^2 ≤ 5 * leafCount q := by
    have h := (tree_estimate q q 1 1 (by decide) (by decide) hq hq (by omega)).2
    unfold leafCount; omega
  have hp : (2:ℝ)^leafCount q ≤ A m := by exact_mod_cast familyCount q m hq hsmall
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have hcast : (q:ℝ)^2 ≤ 5 * (leafCount q : ℝ) := by exact_mod_cast hl
  apply le_trans _ hlog
  nlinarith [mul_le_mul_of_nonneg_right hcast logpos.le, mul_le_mul_of_nonneg_right len logpos.le]

private def boundedRun (w : List ℕ) (a r : ℕ) : Prop :=
  ∀ n, List.replicate n a <:+: w → n ≤ r

private theorem combine {x y : List ℕ} {a s t : ℕ} (hx : IsRich x) (hy : IsRich y)
    (xl : ∀ b ∈ x, b ≤ a) (yr : ∀ b ∈ y, a ≤ b)
    (xs : List.replicate s a <:+ x) (yt : List.replicate t a <+: y)
    (xb : boundedRun x a s) (yb : boundedRun y a t) : IsRich (x ++ y) := by
  let shift (p : List ℕ) := List.replicate (max s t + p.length) a
  have common (p : List ℕ) (h : p ∈ palFactors x ∩ palFactors y) :
      p = List.replicate p.length a := by
    obtain ⟨hx',hy'⟩ := Finset.mem_inter.mp h
    apply List.eq_replicate_length.mpr
    intro b hb
    exact le_antisymm (xl b ((memPal.mp hx').1.subset hb)) (yr b ((memPal.mp hy').1.subset hb))
  have extend (p : List ℕ) (hp : p ∈ palFactors x ∩ palFactors y) :
      shift p ∈ palFactors (x ++ y) \ (palFactors x ∪ palFactors y) := by
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_inter.mp hp
    obtain ⟨hi,hn,_⟩ := memPal.mp hp₁
    have hpos := List.length_pos_iff.mpr hn
    have hs := xb p.length (by rw [← common p hp]; exact hi)
    have ht := yb p.length (by rw [← common p hp]; exact (memPal.mp hp₂).1)
    have seam : List.replicate (s + t) a <:+: x ++ y := by
      rw [← List.replicate_append_replicate]
      exact List.infix_append_iff.mpr (.inr (.inr ⟨_, _, rfl, xs, yt⟩))
    have inside : shift p <:+: List.replicate (s + t) a := by
      rw [List.infix_replicate_iff]
      simp only [shift, List.length_replicate, and_true]; omega
    apply Finset.mem_sdiff.mpr
    refine ⟨memPal.mpr ⟨inside.trans seam, by simp [shift]; omega, List.reverse_replicate⟩, ?_⟩
    intro he
    rcases Finset.mem_union.mp he with ha | ha
    · have := xb _ (memPal.mp ha).1; omega
    · have := yb _ (memPal.mp ha).1; omega
  have inj : Set.InjOn shift ↑(palFactors x ∩ palFactors y) := by
    intro p hp q hq he
    have hl := congrArg List.length he
    simp only [shift, List.length_replicate, Nat.add_left_cancel_iff] at hl
    exact (common p hp).trans (by rw [hl]; exact (common q hq).symm)
  have sub : palFactors x ∪ palFactors y ⊆ palFactors (x ++ y) :=
    Finset.union_subset (palMono List.infix_append_left) (palMono List.infix_append_right)
  have hcard := Finset.card_le_card_of_injOn shift extend inj
  apply le_antisymm (palBound _)
  rw [List.length_append, ← show (palFactors x).card = _ from hx, ← show (palFactors y).card = _ from hy,
    ← Finset.card_union_add_card_inter, ← Finset.card_sdiff_add_card_eq_card sub]
  omega

private def renameBit (a : ℕ) (b : Fin 2) := a + b.val

private theorem mapRich (a : ℕ) {w : List (Fin 2)} (hw : IsRich w) :
    IsRich (w.map (renameBit a)) := by
  have hinj : Function.Injective (renameBit a) := fun b c h => Fin.ext (Nat.add_left_cancel h)
  apply le_antisymm (palBound _)
  rw [List.length_map, ← show (palFactors w).card = _ from hw]
  apply Finset.card_le_card_of_injOn (List.map (renameBit a))
  · intro p hp
    obtain ⟨hi,hn,hr⟩ := memPal.mp hp
    exact memPal.mpr ⟨hi.map _, by simpa using hn, by rw [← List.map_reverse, hr]⟩
  · exact (List.map_injective_iff.mpr hinj).injOn

private theorem mapRun (a : ℕ) {b : Fin 2} {w : List (Fin 2)} {r : ℕ}
    (h : ¬ List.replicate (r + 1) b <:+: w) : boundedRun (w.map (renameBit a)) (renameBit a b) r := by
  intro n hn
  rw [← List.map_replicate, List.infix_map_iff] at hn
  obtain ⟨l, hl, he⟩ := hn
  have hinj : Function.Injective (renameBit a) := fun u v h => Fin.ext (Nat.add_left_cancel h)
  have eq := (List.map_injective_iff.mpr hinj) he
  subst l
  by_contra! hlt
  exact h ((List.infix_replicate_iff.mpr (by simp; omega)).trans hl)

private theorem keepRun {x y : List ℕ} {a r : ℕ} (hx : boundedRun x a r) (hy : a ∉ y) :
    boundedRun (x ++ y) a r := by
  intro n hn
  rcases List.infix_append_iff_ne_nil.mp hn with h | h | ⟨s,t,_,ht,he,_,hp⟩
  · exact hx _ h
  · by_contra! hlt
    exact hy (h.subset (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil t ht
    have heq : b = a := List.eq_of_mem_replicate (by rw [he]; exact List.mem_append_right _ hb)
    exact (hy (heq ▸ hp.subset hb)).elim

private def blocks {n : ℕ} (a : ℕ) (x : Fin n → List (Fin 2)) :=
  (List.finRange n).flatMap (fun i => (x i).map (renameBit (a + i.val)))

private theorem blocksRich {n : ℕ} (a : ℕ) (x : Fin n → List (Fin 2)) (hx : ∀ i, Admissible (x i)) :
    IsRich (blocks a x) ∧ (∀ b ∈ blocks a x, a ≤ b) ∧
    ∃ r, List.replicate r a <+: blocks a x ∧ boundedRun (blocks a x) a r := by
  induction n generalizing a with
  | zero =>
    refine ⟨by simp [blocks, IsRich, palFactors, factors], by simp [blocks], 0, List.nil_prefix, ?_⟩
    intro m hm
    simpa [blocks] using hm.length_le
  | succ n ih =>
    let u := (x 0).map (renameBit a)
    let y := fun i : Fin n => x i.succ
    let v := blocks (a + 1) y
    have split : blocks a x = u ++ v := by
      simp only [blocks, List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_zero,
        Nat.add_zero, u, v, y, Fin.val_succ]
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [split]
    obtain ⟨hy, lo, t, ht, bt⟩ := ih (a + 1) y (fun i => hx i.succ)
    obtain ⟨hr, ⟨r,z,_,hz,bz⟩, ⟨s,w,_,hw,bw⟩⟩ := hx 0
    have bounds : ∀ b ∈ u, a ≤ b ∧ b ≤ a + 1 := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      unfold renameBit; omega
    have ps : List.replicate s (a + 1) <:+ u := by
      unfold u
      rw [hw, List.map_append, List.map_cons, List.map_replicate]
      exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
    have pr : List.replicate r a <+: u := by
      unfold u
      rw [hz, List.map_append, List.map_replicate]
      exact List.prefix_append _ _
    refine ⟨combine (mapRich a hr) hy (fun b hb => (bounds b hb).2) lo ps ht (mapRun a bw) bt, ?_,
      r, pr.trans (List.prefix_append _ _), keepRun (mapRun a bz) ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact (bounds b h).1
      · exact Nat.le_trans (Nat.le_succ a) (lo b h)
    · exact fun h => Nat.not_succ_le_self a (lo a h)


private theorem recoverRich {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (w : List α) (hw : IsRich (w.map f)) : IsRich w := by
  have incl : palFactors (w.map f) ⊆ (palFactors w).image (List.map f) := by
    intro p hp
    obtain ⟨hi,hn,hr⟩ := memPal.mp hp
    obtain ⟨q,hq,rfl⟩ := List.infix_map_iff.mp hi
    rw [← List.map_reverse] at hr
    exact Finset.mem_image.mpr ⟨q,memPal.mpr ⟨hq, by simpa using hn,
      List.map_injective_iff.mpr hf hr⟩, rfl⟩
  unfold IsRich at hw
  rw [List.length_map] at hw
  exact le_antisymm (palBound _) (hw ▸ (Finset.card_le_card incl).trans Finset.card_image_le)

private theorem cut {α β : Type} (f g : α → List β) (hl : ∀ i, (f i).length = (g i).length)
    (l : List α) (he : l.flatMap f = l.flatMap g) (i : α) (hi : i ∈ l) : f i = g i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [List.flatMap_cons] at he
    obtain ⟨ha,ht⟩ := List.append_inj he (hl a)
    rcases List.mem_cons.mp hi with rfl | h
    · exact ha
    · exact ih ht h

private theorem ends {w : List (Fin 2)} (hw : Admissible w) :
    (∃ t, w = 0 :: t) ∧ (∃ t, w = t ++ [1]) := by
  obtain ⟨_,⟨r,u,hr,hu,_⟩,⟨s,v,hs,hv,_⟩⟩ := hw
  constructor
  · cases r with
    | zero => omega
    | succ n => rw [hu, List.replicate_succ, List.cons_append]; exact ⟨_, rfl⟩
  · cases s with
    | zero => omega
    | succ n =>
      rw [hv, show List.replicate (n + 1) (1 : Fin 2) = List.replicate n 1 ++ [1] by
        exact (List.replicate_append_replicate (m := 1)).symm]
      exact ⟨v ++ 0 :: List.replicate n 1, by simp⟩

section
variable {d : ℕ}

private def color (σ : Equiv.Perm (Fin (d + 1))) (i : Fin d) (b : Fin 2) :=
  σ ⟨i.val + b.val, by omega⟩

private def paint (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → List (Fin 2)) :=
  (List.finRange d).flatMap fun i => (x i).map (color σ i)

private theorem cover (hd : 0 < d) (j : Fin (d + 1)) :
    (∃ i : Fin d, j = i.castSucc) ∨ (∃ i : Fin d, j = i.succ) := by
  by_cases h : j.val < d
  · exact .inl ⟨⟨j.val,h⟩, rfl⟩
  · exact .inr ⟨⟨j.val-1, by omega⟩, Fin.ext (by simp; omega)⟩

private theorem painted (hd : 0 < d) (σ : Equiv.Perm (Fin (d + 1))) (x : Fin d → List (Fin 2))
    (hx : ∀ i, Admissible (x i)) : IsRich (paint σ x) ∧ ∀ j, j ∈ paint σ x := by
  constructor
  · let f := fun j => (σ.symm j).val
    apply recoverRich f (Fin.val_injective.comp σ.symm.injective)
    have h : (paint σ x).map f = blocks 0 x := by
      simp only [paint, List.map_flatMap, List.map_map, blocks, Nat.zero_add]
      congr 1
      funext i
      apply congrArg (fun g => (x i).map g)
      funext b
      simp [f, color, renameBit]
    rw [h]
    exact (blocksRich 0 x hx).1
  · intro j
    obtain ⟨c,rfl⟩ := σ.surjective j
    rcases cover hd c with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨t, ht⟩ := (ends (hx i)).1
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨0, by rw [ht]; simp, rfl⟩⟩
    · obtain ⟨t, ht⟩ := (ends (hx i)).2
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨1, by rw [ht]; simp, rfl⟩⟩

private theorem paintInj (hd : 0 < d) (σ τ : Equiv.Perm (Fin (d + 1)))
    (x y : Fin d → List (Fin 2)) (hx : ∀ i, Admissible (x i)) (hy : ∀ i, Admissible (y i))
    (len : ∀ i, (x i).length = (y i).length) (he : paint σ x = paint τ y) : σ = τ ∧ x = y := by
  have eq (i : Fin d) : (x i).map (color σ i) = (y i).map (color τ i) :=
    cut (fun i => (x i).map (color σ i)) (fun i => (y i).map (color τ i))
      (by intro j; simp [len]) (List.finRange d) he i (List.mem_finRange i)
  have same : σ = τ := by
    ext j : 1
    rcases cover hd j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨s,hs⟩ := (ends (hx i)).1
      obtain ⟨t,ht⟩ := (ends (hy i)).1
      have h := eq i
      rw [hs, ht, List.map_cons, List.map_cons] at h
      exact (List.cons.inj h).1
    · obtain ⟨s,hs⟩ := (ends (hx i)).2
      obtain ⟨t,ht⟩ := (ends (hy i)).2
      have h := congrArg List.reverse (eq i)
      simp only [hs, ht, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h
      exact (List.cons.inj h).1
  subst τ
  refine ⟨rfl, ?_⟩
  funext i
  apply List.map_injective_iff.mpr _ (eq i)
  intro b c h
  have := congrArg Fin.val (σ.injective h)
  exact Fin.ext (Nat.add_left_cancel this)

private theorem package {n : ℕ} (w : List (Fin (d+1))) (h : w.length = n) (hr : IsRich w)
    (hc : ∀ j, j ∈ w) :
    ∃ f : {f : Fin n → Fin (d+1) // IsRich (List.ofFn f) ∧ Function.Surjective f}, List.ofFn f.val = w := by
  subst n
  refine ⟨⟨w.get, by rw [List.ofFn_get]; exact hr, ?_⟩, List.ofFn_get w⟩
  intro j
  exact List.mem_ofFn.mp (by rw [List.ofFn_get]; exact hc j)

private theorem boundAux (hd : 0 < d) (n : ℕ) (m : Fin d → ℕ) (hsum : ∑ i, m i = n) :
    (d + 1).factorial * ∏ i, A (m i) ≤ Rall (d + 1) n := by
  classical
  let X := Equiv.Perm (Fin (d + 1)) × ((i : Fin d) → {f : Fin (m i) → Fin 2 // Admissible (List.ofFn f)})
  let Y := {f : Fin n → Fin (d + 1) // IsRich (List.ofFn f) ∧ Function.Surjective f}
  let words (v : X) (i : Fin d) := List.ofFn (v.2 i).val
  have adm (v : X) (i : Fin d) : Admissible (words v i) := (v.2 i).property
  have existsF (v : X) : ∃ f : Y, List.ofFn f.val = paint v.1 (words v) := by
    obtain ⟨hr,hc⟩ := painted hd v.1 _ (adm v)
    refine package _ ?_ hr hc
    simp only [paint, words, List.length_flatMap, List.length_map, List.length_ofFn]
    rw [← List.ofFn_eq_map, List.sum_ofFn, hsum]
  choose F hF using existsF
  have inj : Function.Injective F := by
    intro v u h
    have he := (hF v).symm.trans ((congrArg (fun f : Y => List.ofFn f.val) h).trans (hF u))
    obtain ⟨hσ,hx⟩ := paintInj hd _ _ _ _ (adm v) (adm u) (by intro i; simp [words]) he
    refine Prod.ext hσ ?_
    funext i
    exact Subtype.ext (List.ofFn_injective (congrFun hx i))
  have h := Fintype.card_le_of_injective F inj
  simpa only [X, Y, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_subtype, A, Rall] using h

end

private theorem balanced {d n : ℕ} (hd : 0 < d) (hn : 4*d ≤ n) :
    ∃ m : Fin d → ℕ, (∑ i, m i) = n ∧ ∀ i, 4 ≤ m i ∧ n ≤ 8*d*m i := by
  let j : Fin d := ⟨0,hd⟩
  let m (i : Fin d) := n / d + if i = j then n % d else 0
  refine ⟨m, ?_, ?_⟩
  · simp [m, Finset.sum_add_distrib, Nat.div_add_mod]
  · intro i
    have hq : 4 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
    have hm : n / d ≤ m i := Nat.le_add_right _ _
    have hm' := Nat.mul_le_mul_left d hm
    have hd' := Nat.mul_le_mul_left d hq
    have hmod := Nat.mod_lt n hd
    have hdiv := Nat.div_add_mod n d
    refine ⟨hq.trans hm, ?_⟩
    rw [Nat.mul_assoc]
    omega

private theorem scale {d n u : ℕ} (h : n ≤ 8*d*u) :
    B (d+1) n ≤ 4 * d * (u : ℝ)^((2 : ℝ)/3) := by
  unfold B
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hn : (n : ℝ) ≤ (2 : ℝ)^3 * d * u := by norm_num; exact_mod_cast h
  calc
    _ ≤ (d : ℝ)^((1 : ℝ)/3) * ((2 : ℝ)^3 * d * u)^((2 : ℝ)/3) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by positivity)]
      have hpow : (d : ℝ)^((1 : ℝ)/3) * (d : ℝ)^((2 : ℝ)/3) = d := by
        by_cases hd : d = 0
        · subst d; norm_num
        rw [← Real.rpow_add (by positivity)]
        norm_num
      norm_num
      linear_combination 4 * (u : ℝ)^((2 : ℝ)/3) * hpow

theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 2 ≤ k → 4 * (k - 1) ≤ n →
    Real.log (k.factorial : ℝ) + c * B k n ≤ Real.log (Rall k n : ℝ) := by
  obtain ⟨c,hc,hA⟩ := binaryLower
  refine ⟨c/4, by positivity, ?_⟩
  rintro (_ | d) n hk hn
  · omega
  have hd : 0 < d := by omega
  obtain ⟨m,hs,hm⟩ := balanced hd (n := n) hn
  have pos (i : Fin d) : 0 < (A (m i) : ℝ) := by
    have h := familyCount 1 (m i) le_rfl (by simpa using (hm i).1)
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2 ^ leafCount 1) h
  have bound : ((d+1).factorial : ℝ) * (∏ i, (A (m i) : ℝ)) ≤ Rall (d+1) n := by
    exact_mod_cast boundAux hd n m hs
  have prodpos : 0 < ∏ i, (A (m i) : ℝ) := Finset.prod_pos (fun i _ => pos i)
  have logs := Real.log_le_log (by positivity) bound
  rw [Real.log_mul (by positivity) prodpos.ne', Real.log_prod (fun i _ => (pos i).ne')] at logs
  refine le_trans (add_le_add_right ?_ _) logs
  have each (i : Fin d) : c / 4 * B (d+1) n ≤ (d : ℝ) * Real.log (A (m i) : ℝ) := by
    have h := scale (hm i).2
    have h' := hA (m i) (hm i).1
    nlinarith [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) d)]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at total
  exact le_of_mul_le_mul_left total (by positivity)
