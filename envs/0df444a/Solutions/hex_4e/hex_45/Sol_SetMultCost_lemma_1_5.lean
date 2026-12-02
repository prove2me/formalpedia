-- Prove2me | solution 1 for SetMultCost.lemma_1_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:36:55.204718+00:00
-- url     : https://prove2.me/submissions/554f412a-3900-4aa4-bb64-1526558ee1c9

import Mathlib
import Definitions.hex_68.hex_29.Def_SetMultCost_RPerm

section
/-! DONE: compiles, no sorry. Route: recursion on Finpartition (insert a s); Mobius identity
`sum_{P const-on f} cc P = [InjOn f]`; RPerm as injective-function sum; assembly. -/

namespace SetMultCost.Dev.BM

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- extend a partition of `s \ T` by the block `insert a T`. -/
def ext (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    Finpartition (insert a s) :=
  Q.extend (b := insert a T) (by rw [Finset.bot_eq_empty]; exact Finset.ne_empty_of_mem (mem_insert_self a T))
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_sdiff] at hx
      rcases mem_insert.1 hx' with rfl | h
      · exact ha hx.1
      · exact hx.2 h)
    (by
      ext x
      simp only [sup_eq_union, mem_union, mem_sdiff, mem_insert]
      constructor
      · rintro (⟨h, _⟩ | rfl | h)
        · exact Or.inr h
        · exact Or.inl rfl
        · exact Or.inr (hT h)
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · by_cases hx : x ∈ T
          · exact Or.inr (Or.inr hx)
          · exact Or.inl ⟨h, hx⟩)

lemma ext_parts (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    (ext a s T ha hT Q).parts = insert (insert a T) Q.parts := rfl

lemma insert_notMem_parts (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s)
    (Q : Finpartition (s \ T)) : insert a T ∉ Q.parts := by
  intro h
  have := Q.le h (mem_insert_self a T)
  rw [mem_sdiff] at this
  exact ha this.1

lemma part_ext (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    (ext a s T ha hT Q).part a = insert a T := by
  rw [Finpartition.part_eq_of_mem]
  · rw [ext_parts]; exact mem_insert_self _ _
  · exact mem_insert_self _ _

theorem sum_insert {M : Type*} [AddCommMonoid M] (a : ι) (s : Finset ι) (ha : a ∉ s)
    (g : Finpartition (insert a s) → M) :
    ∑ P : Finpartition (insert a s), g P =
      ∑ T ∈ s.powerset.attach, ∑ Q : Finpartition (s \ T.1),
        g (ext a s T.1 ha (mem_powerset.1 T.2) Q) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finpartition (insert a s))))
    (t := s.powerset) (g := fun P => (P.part a).erase a)]
  swap
  · intro P _
    rw [mem_powerset]
    intro x hx
    have h1 := P.part_subset a (mem_erase.1 hx).2
    have := mem_insert.1 h1
    rcases this with rfl | h
    · exact absurd rfl (mem_erase.1 hx).1
    · exact h
  rw [← Finset.sum_attach s.powerset]
  refine Finset.sum_congr rfl fun T _ => ?_
  symm
  refine Finset.sum_bij (fun Q _ => ext a s T.1 ha (mem_powerset.1 T.2) Q) ?_ ?_ ?_ ?_
  · intro Q _
    have haT : a ∉ T.1 := fun h => ha (mem_powerset.1 T.2 h)
    simp [part_ext, haT]
  · intro Q _ Q' _ h
    have h2 := congrArg Finpartition.parts h
    rw [ext_parts, ext_parts] at h2
    have h3 := congrArg (fun p => p.erase (insert a T.1)) h2
    simp only [Finset.erase_insert (insert_notMem_parts a s T.1 ha (mem_powerset.1 T.2) _)] at h3
    exact Finpartition.ext h3
  · intro P hP
    have haT : a ∉ T.1 := fun h => ha (mem_powerset.1 T.2 h)
    have hk : (P.part a).erase a = T.1 := (mem_filter.1 hP).2
    have haB : a ∈ P.part a := (Finpartition.mem_part_self P).2 (mem_insert_self a s)
    have hB : P.part a = insert a T.1 := by rw [← hk, Finset.insert_erase haB]
    have hBm : P.part a ∈ P.parts := (Finpartition.part_mem P).2 (mem_insert_self a s)
    have hsup : (P.parts.erase (P.part a)).sup id = s \ T.1 := by
      rw [Finset.sup_eq_biUnion]
      ext x
      simp only [mem_biUnion, mem_erase, id, mem_sdiff]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, hxv⟩
        have hx : x ∈ insert a s := P.le hv2 hxv
        have hxa : x ≠ a := by
          rintro rfl
          exact hv1 (P.eq_of_mem_parts hv2 hBm hxv haB)
        refine ⟨(mem_insert.1 hx).resolve_left hxa, fun hxT => hv1 ?_⟩
        exact P.eq_of_mem_parts hv2 hBm hxv (by rw [hB]; exact mem_insert_of_mem hxT)
      · rintro ⟨hxs, hxT⟩
        have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_insert_of_mem hxs
        rw [Finset.sup_eq_biUnion, mem_biUnion] at hx
        obtain ⟨v, hv, hxv⟩ := hx
        refine ⟨v, ⟨?_, hv⟩, hxv⟩
        rintro rfl
        rw [hB] at hxv
        rcases mem_insert.1 hxv with rfl | h
        · exact ha hxs
        · exact hxT h
    have hsub : P.parts.erase (P.part a) ⊆ P.parts := erase_subset _ _
    refine ⟨P.ofSubset hsub hsup, mem_univ _, ?_⟩
    apply Finpartition.ext
    show (ext a s T.1 ha (mem_powerset.1 T.2) (P.ofSubset hsub hsup)).parts = P.parts
    rw [ext_parts]
    show insert (insert a T.1) (P.parts.erase (P.part a)) = P.parts
    rw [← hB]
    exact Finset.insert_erase hBm
  · intro Q _; rfl


section Comb

open Classical

variable {κ : Type*}

theorem comb_sum (a : ι) (s : Finset ι) (ha : a ∉ s) (f : ι → κ) :
    ∑ T ∈ s.powerset,
      (if ∀ i ∈ T, f i = f a then ((-1 : ℤ) ^ T.card * (T.card.factorial : ℤ)) *
        (if Set.InjOn f ↑(s \ T) then 1 else 0) else 0) =
    if Set.InjOn f ↑(insert a s) then 1 else 0 := by
  obtain ⟨A, hmem⟩ : ∃ A : Finset ι, ∀ x, x ∈ A ↔ x ∈ s ∧ f x = f a :=
    ⟨s.filter (fun x => f x = f a), fun x => mem_filter⟩
  have hAs : A ⊆ s := fun x hx => ((hmem x).1 hx).1
  have hrw : ∑ T ∈ s.powerset,
      (if ∀ i ∈ T, f i = f a then ((-1 : ℤ) ^ T.card * (T.card.factorial : ℤ)) *
        (if Set.InjOn f ↑(s \ T) then 1 else 0) else 0) =
      ∑ T ∈ A.powerset, ((-1 : ℤ) ^ T.card * (T.card.factorial : ℤ)) *
        (if Set.InjOn f ↑(s \ T) then 1 else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext T
      simp only [mem_filter, mem_powerset, subset_iff]
      constructor
      · rintro ⟨h1, h2⟩ x hx
        exact (hmem x).2 ⟨h1 hx, h2 x hx⟩
      · intro h
        exact ⟨fun x hx => ((hmem x).1 (h hx)).1, fun x hx => ((hmem x).1 (h hx)).2⟩
    · intros; rfl
  rw [hrw]
  by_cases hI : Set.InjOn f ↑(s \ A)
  · -- key characterisation
    have key : ∀ T ∈ A.powerset, Set.InjOn f ↑(s \ T) ↔ (A \ T).card ≤ 1 := by
      intro T hT
      rw [mem_powerset] at hT
      constructor
      · intro h
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [mem_sdiff] at hx hy
        have hxf := ((hmem x).1 hx.1)
        have hyf := ((hmem y).1 hy.1)
        exact h (by simp [hxf.1, hx.2]) (by simp [hyf.1, hy.2]) (hxf.2.trans hyf.2.symm)
      · intro h x hx y hy hxy
        simp only [coe_sdiff, Set.mem_diff, mem_coe] at hx hy
        by_cases hxA : x ∈ A
        · have hyA : y ∈ A := (hmem y).2 ⟨hy.1, hxy.symm.trans ((hmem x).1 hxA).2⟩
          exact Finset.card_le_one.1 h x (mem_sdiff.2 ⟨hxA, hx.2⟩) y (mem_sdiff.2 ⟨hyA, hy.2⟩)
        · have hyA : y ∉ A := by
            intro hyA
            exact hxA ((hmem x).2 ⟨hx.1, hxy.trans ((hmem y).1 hyA).2⟩)
          exact hI (by simp [hx.1, hxA]) (by simp [hy.1, hyA]) hxy
    rw [Finset.sum_congr rfl (fun T hT => by rw [if_congr (key T hT) rfl rfl])]
    by_cases hA0 : A = ∅
    · subst hA0
      have hinj : Set.InjOn f ↑(insert a s) := by
        rw [coe_insert, Set.injOn_insert (by simpa using ha)]
        refine ⟨by simpa using hI, ?_⟩
        rintro ⟨x, hx, hxa⟩
        have := (hmem x).2 ⟨hx, hxa⟩
        simp at this
      rw [if_pos hinj]
      simp
    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hA0
      have hninj : ¬ Set.InjOn f ↑(insert a s) := by
        intro h
        have hbs := ((hmem b).1 hb)
        have := h (by simp [hbs.1]) (by simp) hbs.2
        exact ha (this ▸ hbs.1)
      rw [if_neg hninj]
      rw [Finset.sum_congr rfl (fun T hT => by
        rw [Finset.card_sdiff_of_subset (mem_powerset.1 hT)])]
      rw [Finset.sum_powerset_apply_card
        (fun k => ((-1 : ℤ) ^ k * (k.factorial : ℤ)) * (if A.card - k ≤ 1 then 1 else 0))]
      obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by have := Finset.card_pos.2 ⟨b, hb⟩; omega⟩
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ]
      have h0 : ∑ k ∈ range m, (m + 1).choose k • (((-1 : ℤ) ^ k * (k.factorial : ℤ)) *
          (if m + 1 - k ≤ 1 then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have := mem_range.1 hk
        have : ¬ (m + 1 - k ≤ 1) := by omega
        simp [this]
      rw [h0]
      simp [Nat.choose_succ_self_right, Nat.factorial_succ, pow_succ]
      ring
  · have hz : ∀ T ∈ A.powerset, (if Set.InjOn f ↑(s \ T) then (1 : ℤ) else 0) = 0 := by
      intro T hT
      rw [if_neg]
      intro h
      apply hI
      refine h.mono ?_
      have := mem_powerset.1 hT
      intro x hx
      simp only [coe_sdiff, Set.mem_diff, mem_coe] at hx ⊢
      exact ⟨hx.1, fun h => hx.2 (this h)⟩
    rw [Finset.sum_eq_zero (fun T hT => by rw [hz T hT, mul_zero])]
    rw [if_neg]
    intro h
    apply hI
    refine h.mono ?_
    intro x hx
    simp only [coe_sdiff, Set.mem_diff, mem_coe] at hx
    simp [hx.1]

end Comb


section Mobius

open Classical

variable {κ : Type*}

/-- coefficient of a partition -/
noncomputable def cc (s : Finset ι) (P : Finpartition s) : ℤ :=
  (-1) ^ (s.card - P.parts.card) * ∏ S ∈ P.parts, (((S.card - 1).factorial : ℕ) : ℤ)

def ConstOn (f : ι → κ) {s : Finset ι} (P : Finpartition s) : Prop :=
  ∀ S ∈ P.parts, ∀ i ∈ S, ∀ j ∈ S, f i = f j

lemma constOn_ext (f : ι → κ) (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s)
    (Q : Finpartition (s \ T)) :
    ConstOn f (ext a s T ha hT Q) ↔ (∀ i ∈ T, f i = f a) ∧ ConstOn f Q := by
  unfold ConstOn
  rw [ext_parts]
  constructor
  · intro h
    exact ⟨fun i hi => h _ (mem_insert_self _ _) i (mem_insert_of_mem hi) a (mem_insert_self _ _),
      fun S hS => h S (mem_insert_of_mem hS)⟩
  · rintro ⟨h1, h2⟩ S hS
    rcases mem_insert.1 hS with rfl | hS
    · have : ∀ i, i ∈ insert a T → f i = f a := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · rfl
        · exact h1 i hi
      intro i hi j hj
      rw [this i hi, this j hj]
    · exact h2 S hS

lemma cc_ext (a : ι) (s T : Finset ι) (ha : a ∉ s) (hT : T ⊆ s) (Q : Finpartition (s \ T)) :
    cc (insert a s) (ext a s T ha hT Q) =
      ((-1) ^ T.card * (T.card.factorial : ℤ)) * cc (s \ T) Q := by
  unfold cc
  rw [ext_parts, Finset.prod_insert (insert_notMem_parts a s T ha hT Q),
    Finset.card_insert_of_notMem (insert_notMem_parts a s T ha hT Q),
    Finset.card_insert_of_notMem ha]
  have haT : a ∉ T := fun h => ha (hT h)
  rw [Finset.card_insert_of_notMem haT]
  have h1 : Q.parts.card ≤ (s \ T).card := Finpartition.card_parts_le_card Q
  have h2 : (s \ T).card = s.card - T.card := Finset.card_sdiff_of_subset hT
  have h3 : T.card ≤ s.card := Finset.card_le_card hT
  have : s.card + 1 - (Q.parts.card + 1) = T.card + ((s \ T).card - Q.parts.card) := by omega
  rw [this, pow_add]
  simp only [Nat.add_sub_cancel]
  ring

theorem mobius (n : ℕ) : ∀ (s : Finset ι), s.card = n → ∀ f : ι → κ,
    ∑ P : Finpartition s, (if ConstOn f P then cc s P else 0) =
      if Set.InjOn f ↑s then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs f
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have hP : ∀ P : Finpartition (∅ : Finset ι), P.parts = ∅ := by
      intro P
      have := Finpartition.card_parts_le_card P
      simpa using this
    haveI : Unique (Finpartition (∅ : Finset ι)) :=
      ⟨⟨⊥⟩, fun P => Finpartition.ext ((hP P).trans (hP _).symm)⟩
    rw [Fintype.sum_unique]
    have h := hP default
    have hc : ConstOn f (default : Finpartition (∅ : Finset ι)) := by
      intro S hS; rw [h] at hS; simp at hS
    rw [if_pos hc]
    simp [cc, h]
  · obtain ⟨s', ha', rfl⟩ : ∃ s', a ∉ s' ∧ s = insert a s' :=
      ⟨s.erase a, notMem_erase _ _, (insert_erase ha).symm⟩
    rw [sum_insert a s' ha']
    have hcard : (insert a s').card = s'.card + 1 := Finset.card_insert_of_notMem ha'
    have inner : ∀ T : {x // x ∈ s'.powerset},
        ∑ Q : Finpartition (s' \ T.1),
          (if ConstOn f (ext a s' T.1 ha' (mem_powerset.1 T.2) Q) then
            cc (insert a s') (ext a s' T.1 ha' (mem_powerset.1 T.2) Q) else 0) =
        if ∀ i ∈ T.1, f i = f a then ((-1 : ℤ) ^ T.1.card * (T.1.card.factorial : ℤ)) *
          (if Set.InjOn f ↑(s' \ T.1) then 1 else 0) else 0 := by
      intro T
      have hT := mem_powerset.1 T.2
      have hlt : (s' \ T.1).card < n := by
        have := Finset.card_le_card (sdiff_subset (s := s') (t := T.1))
        omega
      have ih' := ih _ hlt (s' \ T.1) rfl f
      simp only [constOn_ext, cc_ext]
      by_cases hc : ∀ i ∈ T.1, f i = f a
      · simp only [eq_true hc, true_and, if_true]
        rw [← ih', Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        split_ifs <;> simp
      · simp [hc]
    rw [Finset.sum_congr rfl (fun T _ => inner T)]
    rw [Finset.sum_attach s'.powerset (fun T =>
      if ∀ i ∈ T, f i = f a then ((-1 : ℤ) ^ T.card * (T.card.factorial : ℤ)) *
          (if Set.InjOn f ↑(s' \ T) then 1 else 0) else 0)]
    exact comb_sum a s' ha' f

end Mobius


section Assembly

open Classical

variable [Fintype ι] {κ : Type*} [Fintype κ] {R : Type*} [CommRing R]

lemma prod_parts (P : Finpartition (Finset.univ : Finset ι)) (g : ι → R) :
    ∏ i, g i = ∏ S : P.parts, ∏ i ∈ S.1, g i := by
  rw [Finset.prod_coe_sort P.parts (fun S => ∏ i ∈ S, g i)]
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ι)) (t := P.parts)
    (g := fun i => P.part i) (fun i _ => (Finpartition.part_mem P).2 (mem_univ i))]
  refine Finset.prod_congr rfl fun S hS => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact Finpartition.part_eq_iff_mem P hS

theorem prod_sum_parts (P : Finpartition (Finset.univ : Finset ι)) (X : ι → κ → R) :
    ∏ S ∈ P.parts, ∑ j, ∏ i ∈ S, X i j =
      ∑ f : ι → κ, if ConstOn f P then ∏ i, X i (f i) else 0 := by
  rw [← Finset.prod_coe_sort P.parts (fun S => ∑ j, ∏ i ∈ S, X i j)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun h i => h ⟨P.part i, (Finpartition.part_mem P).2 (mem_univ i)⟩)
    (fun f S => f (P.nonempty_of_mem_parts S.2).choose) ?_ ?_ ?_ ?_ ?_
  · intro h _
    simp only [mem_filter, mem_univ, true_and]
    intro S hS i hi j hj
    have h1 := Finpartition.part_eq_of_mem P hS hi
    have h2 := Finpartition.part_eq_of_mem P hS hj
    simp only [h1, h2]
  · intros; exact mem_univ _
  · intro h _
    funext S
    have hc := (P.nonempty_of_mem_parts S.2).choose_spec
    have := Finpartition.part_eq_of_mem P S.2 hc
    simp only [this]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    funext i
    have hc := (P.nonempty_of_mem_parts ((Finpartition.part_mem P).2 (mem_univ i))).choose_spec
    exact hf _ ((Finpartition.part_mem P).2 (mem_univ i)) _ hc i
      ((Finpartition.mem_part_self P).2 (mem_univ i))
  · intro h _
    rw [prod_parts P]
    refine Finset.prod_congr rfl fun S _ => ?_
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finpartition.part_eq_of_mem P S.2 hi
    simp only [this]

end Assembly


section RPermInj

open Classical

variable {R : Type*} [CommRing R] {d n : ℕ}

theorem rperm_eq (X : Matrix (Fin d) (Fin n) R) :
    RPerm X = ∑ f : Fin d → Fin n, if Function.Injective f then ∏ i, X i (f i) else 0 := by
  unfold RPerm
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin d → Fin n)).filter (fun f => Function.Injective f))
    (t := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = d))
    (g := fun f => Finset.univ.image f)]
  swap
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [Finset.card_image_of_injective _ hf]; simp
  let W : Finset (Fin n) → R := fun S =>
    if h : S.card = d then Matrix.permanent (X.submatrix id (S.orderEmbOfFin h)) else 0
  have hW : ∑ S : {S : Finset (Fin n) // S.card = d},
      Matrix.permanent (X.submatrix id (S.1.orderEmbOfFin S.2)) =
      ∑ S : {S : Finset (Fin n) // S.card = d}, W S.1 :=
    Finset.sum_congr rfl fun S _ => by simp only [W, dif_pos S.2]
  rw [hW, ← Finset.sum_subtype ((Finset.univ : Finset (Finset (Fin n))).filter
    (fun S => S.card = d)) (fun S => by simp)]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S.card = d := by simpa using hS
  simp only [W, dif_pos hS']
  unfold Matrix.permanent
  set e := S.orderEmbOfFin hS' with he
  have hrange : ∀ x, x ∈ S ↔ ∃ m, e m = x := by
    intro x
    have := Finset.range_orderEmbOfFin S hS'
    rw [← Finset.mem_coe, ← this]
    exact Iff.rfl
  -- reindex
  have h1 : ∀ σ : Equiv.Perm (Fin d),
      ∏ i, (X.submatrix id e) (σ i) i = ∏ k, X k (e (σ⁻¹ k)) := by
    intro σ
    rw [← Equiv.prod_comp σ (fun k => X k (e (σ⁻¹ k)))]
    simp [Matrix.submatrix]
  simp only [h1]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))
    (fun σ => ∏ k, X k (e (σ⁻¹ k)))]
  simp only [Equiv.inv_apply, inv_inv]
  refine Finset.sum_bij (fun σ _ => (e : Fin d → Fin n) ∘ σ) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨e.injective.comp σ.injective, ?_⟩
    ext x
    rw [hrange x]
    simp only [mem_image, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨σ m, hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨σ.symm m, by simpa using hm⟩
  · intro σ _ σ' _ h
    exact Equiv.ext fun k => e.injective (congrFun h k)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    obtain ⟨hinj, himg⟩ := hf
    have hex : ∀ k, ∃ m, e m = f k := by
      intro k
      rw [← hrange, ← himg]
      simp
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro a b hab
      apply hinj
      rw [← hg a, ← hg b, hab]
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), mem_univ _, ?_⟩
    funext k
    simp [hg]
  · intro σ _
    rfl

end RPermInj


section Final

open Classical

variable {R : Type*} [CommRing R] {d n : ℕ}

theorem term_eq (X : Matrix (Fin d) (Fin n) R) (lam : Finpartition (Finset.univ : Finset (Fin d))) :
    binetMincTerm X lam = ((cc Finset.univ lam : ℤ) : R) *
      ∑ f : Fin d → Fin n, (if ConstOn f lam then ∏ i, X i (f i) else 0) := by
  rw [← prod_sum_parts lam X]
  unfold binetMincTerm cc
  rw [Finset.prod_mul_distrib]
  simp only [Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

end Final

end SetMultCost.Dev.BM

namespace SetMultCost

theorem chk_lemma_1_5 {R : Type*} [CommRing R] {d n : ℕ} (hdn : d ≤ n)
    (X : Matrix (Fin d) (Fin n) R) :
    RPerm X = ∑ lam : Finpartition (Finset.univ : Finset (Fin d)), binetMincTerm X lam := by
  classical
  rw [Dev.BM.rperm_eq]
  simp only [Dev.BM.term_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hm := Dev.BM.mobius (κ := Fin n) _ (Finset.univ : Finset (Fin d)) rfl f
  have hm' := congrArg (fun z : ℤ => (z : R)) hm
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one] at hm'
  have : (if Function.Injective f then (∏ i, X i (f i)) else 0) =
      (if Set.InjOn f ↑(Finset.univ : Finset (Fin d)) then (1 : R) else 0) * ∏ i, X i (f i) := by
    by_cases h : Function.Injective f
    · simp [h, Set.injOn_univ.2 h]
    · have : ¬ Set.InjOn f ↑(Finset.univ : Finset (Fin d)) := by
        simpa using h
      simp [h, this]
  rw [this, ← hm', Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  split_ifs <;> simp

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_1_5 := @SetMultCost.chk_lemma_1_5
