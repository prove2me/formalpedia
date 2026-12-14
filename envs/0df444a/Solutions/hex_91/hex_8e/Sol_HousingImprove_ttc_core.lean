-- Prove2me | solution 1 for HousingImprove.ttc_core
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T17:32:06.263378+00:00
-- url     : https://prove2.me/submissions/9a5a2657-0651-4f97-93ce-60392a159d8d

import Mathlib
import Definitions.hex_4d.hex_f2.Def_HousingImprove_ttcProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec

open HousingImprove

namespace TTCProof

/-! ### Part 1: Abstract existence of a core allocation on any finite type -/

section AbstractCore

universe u

private lemma exists_maximal_acceptable {N : Type u} [Fintype N] (H : Market N) (a : N) :
    ∃ b : N, H.Acceptable a b ∧ ∀ c : N, ¬ H.lt a b c := by
  classical
  have : Nonempty {b : N // H.Acceptable a b} := ⟨⟨a, (H.isStrictOrder a).irrefl a⟩⟩
  have hwf : WellFounded (fun x y : {b : N // H.Acceptable a b} => H.lt a y.1 x.1) := by
    have : IsStrictOrder {b : N // H.Acceptable a b} (fun x y => H.lt a y.1 x.1) :=
      { irrefl := fun x => (H.isStrictOrder a).irrefl x.1
        trans := fun x y z h1 h2 => (H.isStrictOrder a).trans z.1 y.1 x.1 h2 h1 }
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨⟨b, hb⟩, hmin⟩ := hwf.has_min Set.univ Set.univ_nonempty
  refine ⟨b, hb, fun c hc => ?_⟩
  have hcacc : H.Acceptable a c := fun hca => hb ((H.isStrictOrder a).trans b c a hc hca)
  exact hmin.2 ⟨c, hcacc⟩ (Set.mem_univ _) hc

private lemma exists_cycle_of_fn {N : Type u} [Fintype N] [Nonempty N] (f : N → N) :
    ∃ S : Finset N, S.Nonempty ∧ Set.BijOn f (S : Set N) (S : Set N) := by
  classical
  let a0 : N := Classical.arbitrary N
  have hnotinj : ¬ Function.Injective (fun k : ℕ => f^[k] a0) := fun hinj => by
    haveI : Infinite N := Infinite.of_injective _ hinj
    exact not_finite N
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ x : N, f^[d] x = x := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, by omega, f^[i] a0, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← hij]
    · refine ⟨i - j, by omega, f^[j] a0, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hij]
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨x, hx⟩ := hd_spec.2
  let S : Finset N := (Finset.range d).image (fun t => f^[t] x)
  have hSne : S.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd_pos, rfl⟩⟩
  have hmaps : Set.MapsTo f (S : Set N) (S : Set N) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    by_cases htd : t + 1 < d
    · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr htd, Function.iterate_succ_apply' f t x⟩
    · have hteq : t + 1 = d := by omega
      have hfx : f (f^[t] x) = x := by
        calc f (f^[t] x) = f^[t + 1] x := (Function.iterate_succ_apply' f t x).symm
          _ = f^[d] x := by rw [hteq]
          _ = x := hx
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hd_pos, hfx.symm⟩
  have hinj : Set.InjOn f (S : Set N) := by
    intro y1 hy1 y2 hy2 hfeq
    rcases Finset.mem_image.mp hy1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨t2, ht2, rfl⟩
    have hstep : ∀ t, f^[d - 1] (f (f^[t] x)) = f^[t] x := fun t => by
      have hadd : (d - 1) + (t + 1) = t + d := by omega
      calc f^[d - 1] (f (f^[t] x)) = f^[d - 1] (f^[t + 1] x) := by rw [← Function.iterate_succ_apply' f t x]
        _ = f^[(d - 1) + (t + 1)] x := (Function.iterate_add_apply f (d - 1) (t + 1) x).symm
        _ = f^[t + d] x := by rw [hadd]
        _ = f^[t] (f^[d] x) := Function.iterate_add_apply f t d x
        _ = f^[t] x := by rw [hx]
    rw [← hstep t1, ← hstep t2, hfeq]
  have hsurj : Set.SurjOn f (S : Set N) (S : Set N) := by
    have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
    have hsub : S.image f ⊆ S := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hmaps hy
    have heq : S.image f = S := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro z hz
    rw [← heq] at hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  exact ⟨S, hSne, hmaps, hinj, hsurj⟩

theorem abstract_ttc_core {N : Type u} [Fintype N] (H : Market N) :
    ∃ X : Equiv.Perm N, H.IsCore X := by
  classical
  suffices h : ∀ (k : ℕ) {M : Type u} [Fintype M], Fintype.card M = k →
      ∀ (HM : Market M), ∃ X : Equiv.Perm M, HM.IsCore X from
    h (Fintype.card N) rfl H
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M _ hcard HM
    by_cases hM : IsEmpty M
    · refine ⟨Equiv.refl M, fun a => hM.elim a, fun a => hM.elim a⟩
    · rw [not_isEmpty_iff] at hM
      have hmax : ∀ a : M, ∃ b : M, HM.Acceptable a b ∧ ∀ c, ¬ HM.lt a b c :=
        fun a => exists_maximal_acceptable HM a
      choose f hf_acc hf_max using hmax
      obtain ⟨S, hSne, hbij⟩ := exists_cycle_of_fn f
      let W : Set M := {a | a ∉ S}
      have hcardW : Fintype.card W < k := by
        rw [← hcard, Fintype.card_subtype]
        obtain ⟨s0, hs0⟩ := hSne
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : s0 ∈ Finset.univ.filter (fun a : M => a ∈ W) := heq.symm ▸ Finset.mem_univ s0
        exact (Finset.mem_filter.mp hmem).2 hs0
      obtain ⟨XW, hXW_acc, hXW_acyc⟩ := ih (Fintype.card W) hcardW rfl (HM.restrict W)
      let g : M → M := fun a => if h : a ∈ S then f a else (XW ⟨a, h⟩).1
      have hginj : Function.Injective g := by
        intro a b hab
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp only [g, dif_pos ha, dif_pos hb] at hab; exact hbij.injOn ha hb hab
        · simp only [g, dif_pos ha, dif_neg hb] at hab
          exact absurd (hab ▸ hbij.mapsTo ha) (XW ⟨b, hb⟩).2
        · simp only [g, dif_neg ha, dif_pos hb] at hab
          exact absurd (hab.symm ▸ hbij.mapsTo hb) (XW ⟨a, ha⟩).2
        · simp only [g, dif_neg ha, dif_neg hb] at hab
          exact congrArg Subtype.val (XW.injective (Subtype.ext hab))
      let X : Equiv.Perm M := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨X, fun a => ?_, fun a hcyc => ?_⟩
      · change HM.Acceptable a (g a)
        by_cases ha : a ∈ S
        · simp only [g, dif_pos ha]; exact hf_acc a
        · simp only [g, dif_neg ha]; exact hXW_acc ⟨a, ha⟩
      · have hnotS : ∀ x y, Relation.TransGen (fun u v => HM.lt u (X u) v) x y → x ∉ S := by
          intro x y hxy hxS
          obtain ⟨z, hz, _⟩ := Relation.TransGen.head'_iff.mp hxy
          have hXx : X x = f x := by change g x = f x; simp [g, hxS]
          rw [hXx] at hz; exact hf_max x z hz
        have hlift : ∀ x y, Relation.TransGen (fun u v => HM.lt u (X u) v) x y →
            ∀ (hx : x ∉ S) (hy : y ∉ S),
            Relation.TransGen (fun u v : W => (HM.restrict W).lt u (XW u) v) ⟨x, hx⟩ ⟨y, hy⟩ := by
          intro x y hxy
          induction hxy with
          | single h =>
            intro hx hy
            have hXx : X x = (XW ⟨x, hx⟩).1 := by change g x = _; simp [g, hx]
            rw [hXx] at h; exact Relation.TransGen.single h
          | @tail b c _ h2 ih1 =>
            intro hx hc
            have hb : b ∉ S := hnotS b c (Relation.TransGen.single h2)
            have hXb : X b = (XW ⟨b, hb⟩).1 := by change g b = _; simp [g, hb]
            rw [hXb] at h2; exact Relation.TransGen.tail (ih1 hx hb) h2
        have ha : a ∉ S := hnotS a a hcyc
        exact hXW_acyc ⟨a, ha⟩ (hlift a a hcyc ha ha)

end AbstractCore

/-! ### Part 2: General `Prog` and `Array` helpers -/

section ProgHelpers

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_alloc {α : Type} (k : ℕ) (v : α) (c : ℕ) :
    (alloc k v).run c = (Array.replicate k v, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) (c : ℕ) :
    (pushAt A i v).run c = (A.modify i (·.push v), c + 1) := rfl
lemma run_push {α : Type} (S : Array α) (v : α) (c : ℕ) :
    (push S v).run c = (S.push v, c + 1) := rfl
lemma run_pop {α : Type} (S : Array α) (c : ℕ) :
    (pop S).run c = ((S.back?, S.pop), c + 1) := rfl

lemma forL_ind_aux {α β : Type} (l : List α) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    ∀ suf pre b c, pre ++ suf = l → P pre suf b c →
      P l [] ((forL suf b f).run c).1 ((forL suf b f).run c).2
  | [], pre, b, c, hpre, hP => by simp only [List.append_nil] at hpre; subst hpre; exact hP
  | a :: suf, pre, b, c, hpre, hP => by
    have h1 := hstep pre a suf b c hpre hP
    have hpre' : (pre ++ [a]) ++ suf = l := by simp [List.append_assoc, hpre]
    have hrun : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    rw [hrun]
    exact forL_ind_aux l f P hstep suf (pre ++ [a]) _ _ hpre' h1

lemma forL_ind {α β : Type} (l : List α) (b : β) (c : ℕ) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (h0 : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl h0

lemma whileF_ind {σ : Type} (P : ℕ → σ → ℕ → Prop) (Q : σ → ℕ → Prop)
    (body : σ → Prog (Option σ))
    (hstep : ∀ m s c, P m s c →
      match (body s).run (c + 1) with
      | (none, c') => Q s c'
      | (some s', c') => ∃ m', m' < m ∧ P m' s' c') :
    ∀ k m s c, m < k → P m s c →
      Q ((whileF k s body).run c).1 ((whileF k s body).run c).2
  | 0, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, s, c, hm, hP => by
    have h := hstep m s c hP
    have hrun : (whileF (k + 1) s body).run c =
        match (body s).run (c + 1) with
        | (none, c') => (s, c')
        | (some s', c') => (whileF k s' body).run c' := by
      rw [whileF, run_bind, run_tick, run_bind]
      cases (body s).run (c + 1) with | mk res c' => cases res <;> rfl
    rw [hrun]
    cases hbody : (body s).run (c + 1) with
    | mk res c' =>
      rw [hbody] at h
      cases res with
      | none => exact h
      | some s' =>
        obtain ⟨m', hm', hP'⟩ := h
        exact whileF_ind P Q body hstep k m' s' c' (by omega) hP'

lemma getD_replicate {α : Type} (k : ℕ) (v d : α) (i : ℕ) :
    (Array.replicate k v).getD i d = if i < k then v else d := by simp [Array.getD]

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]

lemma getD_modify {α : Type} (A : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (A.modify i f).getD j d = if j = i ∧ i < A.size then f (A.getD i d) else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi, Array.getElem_modify_self]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hj : j < A.size
    · have hne : i ≠ j := by omega
      simp [Array.getD, hi, hj, Array.getElem_modify_of_ne hne]
    · simp [Array.getD, hi, hj]

lemma back?_none_iff {α : Type} (A : Array α) : A.back? = none ↔ A.toList = [] := by
  cases A with | mk l => simp [Array.back?]

lemma back?_some_toList {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.toList = A.pop.toList ++ [x] := by
  have hpos : 0 < A.size := by
    by_contra h0
    have hs : A.size = 0 := by omega
    have hnone : A.back? = none := by simp [Array.back?, hs]
    rw [hnone] at h; cases h
  have hx : A[A.size - 1] = x := by simp [Array.back?, hpos] at h; exact h
  have hpop : A.pop.toList = A.toList.dropLast := by simp [Array.toList_pop]
  rw [hpop, ← hx]
  have hne : A.toList ≠ [] := fun heq => hpos.ne' (by simpa using congrArg List.length heq)
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  congr 1; simp [List.getLast_eq_getElem]

lemma lengthP_val {α : Type} (l : List α) (c : ℕ) :
    ((lengthP l).run c).1 = l.length := by
  exact forL_ind l 0 c (fun k _ => opn 1 (k + 1)) (fun pre _ k _ => k = pre.length) rfl
    (fun pre _ _ k c1 _ hk => by simp only [run_opn, List.length_append, List.length_singleton, hk])

end ProgHelpers

/-! ### Part 3: Flat Hasse representation via `preprocess_spec` -/

section FlatRep

structure ValidFlat {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (F : Flat) : Prop where
  off_size : F.off.size = n + 1
  gid_size : F.gid.size = F.M
  own_size : F.own.size = F.M
  upF_size : F.upF.size = F.M
  dnF_size : F.dnF.size = F.M
  off_zero : F.off.getD 0 0 = 0
  off_end : F.off.getD n 0 = F.M
  off_step : ∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length
  node_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
    let v := F.off.getD a.val 0 + i
    v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val
  upF_nodup : ∀ v < F.M, (F.upF.getD v #[]).toList.Nodup
  dnF_nodup : ∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup
  upF_mem : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
    w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
      ∃ (j : ℕ) (hj : j < (I.verts a).length),
        w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]
  dnF_mem : ∀ v < F.M, ∀ w,
    v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList
  dnF_lt : ∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M
  size_eq : F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size

lemma ValidFlat.off_mono {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) : ∀ i j, i ≤ j → j ≤ n → F.off.getD i 0 ≤ F.off.getD j 0 := by
  intro i j hij hjn
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ j ih =>
    by_cases h : i ≤ j
    · have h1 := ih h (by omega)
      have h2 := hF.off_step ⟨j, by omega⟩
      dsimp only at h2; omega
    · have hij' : i = j + 1 := by omega
      rw [hij']

lemma ValidFlat.node_decompose {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (v : ℕ) (hv : v < F.M) :
    ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length), v = F.off.getD a.val 0 + i := by
  have hex : ∃ k ≤ n, v < F.off.getD k 0 := ⟨n, le_rfl, hF.off_end.symm ▸ hv⟩
  set k := Nat.find hex
  have hk_spec : k ≤ n ∧ v < F.off.getD k 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have h2 := hk_spec.2; rw [hk0, hF.off_zero] at h2; omega
  have hk_prev : F.off.getD (k - 1) 0 ≤ v := by
    by_contra hlt
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega⟩
  let a : Fin n := ⟨k - 1, by omega⟩
  have hstep := hF.off_step a
  have hav : a.val = k - 1 := rfl
  have hk_eq : a.val + 1 = k := by omega
  rw [hk_eq] at hstep
  have hk_prev' : F.off.getD a.val 0 ≤ v := by rw [hav]; exact hk_prev
  exact ⟨a, v - F.off.getD a.val 0, by omega, by omega⟩

lemma ValidFlat.own_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.own.getD v 0 < n := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  rw [(hF.node_spec a i hi).2.1]; exact a.isLt

lemma ValidFlat.gid_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.gid.getD v 0 < n := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  rw [(hF.node_spec a i hi).2.2]; exact ((I.verts a)[i]).isLt

lemma ValidFlat.exists_node {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F)
    (a b : Fin n) (hacc : H.Acceptable a b) :
    ∃ v < F.M, F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = b.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (((hI a).2.1 b).mpr hacc)
  have ⟨hlt, ho, hg⟩ := hF.node_spec a i hi
  exact ⟨F.off.getD a.val 0 + i, hlt, ho, hg⟩

lemma ValidFlat.acceptable_of_node {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) :
    H.Acceptable ⟨F.own.getD v 0, hF.own_lt hv⟩ ⟨F.gid.getD v 0, hF.gid_lt hv⟩ := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  have ⟨_, ho, hg⟩ := hF.node_spec a i hi
  have ha : (⟨F.own.getD (F.off.getD a.val 0 + i) 0, hF.own_lt hv⟩ : Fin n) = a := Fin.ext ho
  have hb : (⟨F.gid.getD (F.off.getD a.val 0 + i) 0, hF.gid_lt hv⟩ : Fin n) = (I.verts a)[i] := Fin.ext hg
  rw [ha, hb]; exact ((hI a).2.1 _).mp (List.getElem_mem hi)

lemma ValidFlat.upF_lt_and_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v w : ℕ} (hv : v < F.M) (hw : w ∈ (F.upF.getD v #[]).toList) :
    w < F.M ∧ F.own.getD w 0 = F.own.getD v 0 := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  obtain ⟨j, hj, rfl, _⟩ := (hF.upF_mem a i hi w).mp hw
  have ⟨hlt, how, _⟩ := hF.node_spec a j hj
  have ⟨_, hov, _⟩ := hF.node_spec a i hi
  exact ⟨hlt, by rw [how, hov]⟩

lemma ValidFlat.upF_iff_cover {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {v w : ℕ} (hv : v < F.M) :
    w ∈ (F.upF.getD v #[]).toList ↔
      ∃ (hw : w < F.M), F.own.getD w 0 = F.own.getD v 0 ∧
        ⟨F.gid.getD w 0, hF.gid_lt hw⟩ ∈
          I.up ⟨F.own.getD v 0, hF.own_lt hv⟩ ⟨F.gid.getD v 0, hF.gid_lt hv⟩ := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  have ⟨_, hov, hgv⟩ := hF.node_spec a i hi
  have ha_eq : (⟨F.own.getD (F.off.getD a.val 0 + i) 0, hF.own_lt hv⟩ : Fin n) = a := Fin.ext hov
  have hb_eq : (⟨F.gid.getD (F.off.getD a.val 0 + i) 0, hF.gid_lt hv⟩ : Fin n) = (I.verts a)[i] := Fin.ext hgv
  constructor
  · intro hw
    obtain ⟨j, hj, rfl, hup⟩ := (hF.upF_mem a i hi w).mp hw
    have ⟨hlt, how, hgw⟩ := hF.node_spec a j hj
    refine ⟨hlt, by rw [how, hov], ?_⟩
    have hc_eq : (⟨F.gid.getD (F.off.getD a.val 0 + j) 0, hF.gid_lt hlt⟩ : Fin n) = (I.verts a)[j] := Fin.ext hgw
    rw [ha_eq, hb_eq, hc_eq]; exact hup
  · rintro ⟨hw, hown, hup⟩
    obtain ⟨a2, j, hj, rfl⟩ := hF.node_decompose w hw
    have ⟨_, how, hgw⟩ := hF.node_spec a2 j hj
    have ha2 : a2 = a := Fin.ext (by rw [← how, hown, hov])
    subst ha2
    have hc_eq : (⟨F.gid.getD (F.off.getD a2.val 0 + j) 0, hF.gid_lt hw⟩ : Fin n) = (I.verts a2)[j] := Fin.ext hgw
    rw [ha_eq, hb_eq, hc_eq] at hup
    exact (hF.upF_mem a2 i hi _).mpr ⟨j, hj, rfl, hup⟩

lemma ValidFlat.M_le_size {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) : F.M ≤ I.size := by have := hF.size_eq; omega

end FlatRep

/-! ### Part 4: TTC invariants, `ttcSettle`, `ttcRemove`, and `ttcCore` -/

section TTCCoreProof

lemma exists_cover_le {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H)
    (a b c : Fin n) (hacc : H.Acceptable a b) (hbc : H.lt a b c) :
    ∃ d : Fin n, d ∈ I.up a b ∧ (d = c ∨ H.lt a d c) := by
  classical
  let S : Set (Fin n) := {d | H.lt a b d ∧ (d = c ∨ H.lt a d c)}
  have hSne : S.Nonempty := ⟨c, hbc, Or.inl rfl⟩
  have hwf : WellFounded (fun x y : Fin n => H.lt a x y) := by
    have := H.isStrictOrder a
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨d, ⟨hbd, hdc⟩, hmin⟩ := hwf.has_min S hSne
  refine ⟨d, ((hI a).2.2.1 b d).mpr ⟨hacc, hbd, ?_⟩, hdc⟩
  rintro ⟨c', hbc', hc'd⟩
  have hc'S : c' ∈ S := ⟨hbc', Or.inr (match hdc with
    | Or.inl rfl => hc'd
    | Or.inr h => (H.isStrictOrder a).trans c' d c hc'd h)⟩
  exact hmin c' hc'S hc'd

structure TTCInv {n : ℕ} (F : Flat) (W init : Finset (Fin n))
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) : Prop where
  present_sz : st.present.size = n
  cnt_sz : st.cnt.size = F.M
  Ust_sz : st.Ust.size = n
  occ_sz : st.occ.size = n
  alive_sub_W : ∀ a : Fin n, st.present.getD a.val false = true → a ∈ W
  work_lt : ∀ v ∈ st.work.toList, v < F.M
  work_nodup : st.work.toList.Nodup
  work_disj : ∀ v (hv : v < F.M), v ∈ st.work.toList →
    ⟨v, hv⟩ ∉ Pushed ∧ ⟨v, hv⟩ ∉ Retired ∧
    (∃ ha : F.own.getD v 0 < n, ⟨F.own.getD v 0, ha⟩ ∈ init ∧
      st.present.getD (F.own.getD v 0) false = true)
  Ust_nodup : ∀ a < n, (st.Ust.getD a #[]).toList.Nodup
  Ust_spec : ∀ a < n, ∀ v ∈ (st.Ust.getD a #[]).toList,
    ∃ hv : v < F.M, F.own.getD v 0 = a ∧ ⟨v, hv⟩ ∈ Pushed
  occ_nodup : ∀ b < n, (st.occ.getD b #[]).toList.Nodup
  occ_spec : ∀ b < n, ∀ v,
    v ∈ (st.occ.getD b #[]).toList ↔
      ∃ hv : v < F.M, F.gid.getD v 0 = b ∧ ⟨v, hv⟩ ∈ Pushed
  pushed_in_Ust : ∀ v : Fin F.M, v ∈ Pushed →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.present.getD (F.gid.getD v.val 0) false = true →
    v.val ∈ (st.Ust.getD (F.own.getD v.val 0) #[]).toList
  retired_not_present : ∀ v : Fin F.M, v ∈ Retired →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.present.getD (F.gid.getD v.val 0) false = false
  cnt_spec : ∀ v : Fin F.M, ∀ (ha : F.own.getD v.val 0 < n),
    ⟨F.own.getD v.val 0, ha⟩ ∈ init →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.cnt.getD v.val 0 =
      ((F.upF.getD v.val #[]).toList.filter (fun w => ¬ ∃ hw : w < F.M, ⟨w, hw⟩ ∈ Retired)).length
  cnt_zero_iff : ∀ v : Fin F.M, ∀ (ha : F.own.getD v.val 0 < n),
    ⟨F.own.getD v.val 0, ha⟩ ∈ init →
    st.present.getD (F.own.getD v.val 0) false = true →
    (st.cnt.getD v.val 0 = 0 ↔ v.val ∈ st.work.toList ∨ v ∈ Pushed ∨ v ∈ Retired)
  stage_init : ∀ v : Fin F.M, (v ∈ Pushed ∨ v ∈ Retired) →
    ∃ ha : F.own.getD v.val 0 < n, ⟨F.own.getD v.val 0, ha⟩ ∈ init

def TTCQuiescent (F : Flat) (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) : Prop :=
  st.work.toList = [] ∧
  ∀ v : Fin F.M, v ∈ Pushed →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.present.getD (F.gid.getD v.val 0) false = false →
    v ∈ Retired

lemma filter_length_insert {M : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (R : Finset (Fin M)) (v : Fin M) (hvR : v ∉ R) :
    (l.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ insert v R)).length =
    (l.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ R)).length -
      if v.val ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have ih' := ih hxs_nd
    by_cases hxv : x = v.val
    · subst hxv
      have h1 : ¬ ∃ hw : v.val < M, ⟨v.val, hw⟩ ∈ R := by rintro ⟨_, hm⟩; exact hvR hm
      have h2 : ∃ hw : v.val < M, ⟨v.val, hw⟩ ∈ insert v R := ⟨v.isLt, Finset.mem_insert_self ..⟩
      simp only [List.filter_cons, h1, h2, decide_true, decide_false, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, List.length_cons, List.mem_cons, true_or, ↓reduceIte]
      simp only [hx_not, ↓reduceIte, Nat.sub_zero] at ih'; omega
    · have hiff : (∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R) ↔ (∃ hw : x < M, ⟨x, hw⟩ ∈ R) := by
        constructor
        · rintro ⟨hw, hm⟩
          rcases Finset.mem_insert.mp hm with heq | hm
          · exact absurd (congrArg Fin.val heq) hxv
          · exact ⟨hw, hm⟩
        · rintro ⟨hw, hm⟩; exact ⟨hw, Finset.mem_insert_of_mem hm⟩
      have hne : (v.val ∈ x :: xs) ↔ (v.val ∈ xs) := by simp [Ne.symm hxv]
      by_cases hR : ∃ hw : x < M, ⟨x, hw⟩ ∈ R
      · have hR' : ∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R := hiff.mpr hR
        simp only [List.filter_cons, hR, hR', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hne]; exact ih'
      · have hR' : ¬ ∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R := fun h => hR (hiff.mp h)
        simp only [List.filter_cons, hR, hR', not_false_eq_true, decide_true, ↓reduceIte, List.length_cons, hne]
        by_cases hvm : v.val ∈ xs
        · simp only [hvm, ↓reduceIte] at ih' ⊢
          have hpos : 0 < (xs.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ R)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hvm, by simp [hvR]⟩)
          omega
        · simp only [hvm, ↓reduceIte, Nat.sub_zero] at ih' ⊢; omega

lemma retire_dnF_loop {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {W init : Finset (Fin n)}
    (st : TTCSt) (work0 : Array ℕ) (Pushed Retired : Finset (Fin F.M)) (v : Fin F.M) (c : ℕ)
    (hpresent_sz : st.present.size = n) (hcnt_sz : st.cnt.size = F.M)
    (hUst_sz : st.Ust.size = n) (hocc_sz : st.occ.size = n)
    (halive_sub : ∀ a : Fin n, st.present.getD a.val false = true → a ∈ W)
    (hwork0_lt : ∀ w ∈ work0.toList, w < F.M)
    (hwork0_nd : work0.toList.Nodup)
    (hwork0_disj : ∀ w (hw : w < F.M), w ∈ work0.toList →
      ⟨w, hw⟩ ∉ Pushed ∧ ⟨w, hw⟩ ∉ insert v Retired ∧
      (∃ ha : F.own.getD w 0 < n, ⟨F.own.getD w 0, ha⟩ ∈ init ∧
        st.present.getD (F.own.getD w 0) false = true))
    (hUst_nd : ∀ a < n, (st.Ust.getD a #[]).toList.Nodup)
    (hUst_sp : ∀ a < n, ∀ x ∈ (st.Ust.getD a #[]).toList,
      ∃ hx : x < F.M, F.own.getD x 0 = a ∧ ⟨x, hx⟩ ∈ Pushed)
    (hocc_nd : ∀ b < n, (st.occ.getD b #[]).toList.Nodup)
    (hocc_sp : ∀ b < n, ∀ x,
      x ∈ (st.occ.getD b #[]).toList ↔
        ∃ hx : x < F.M, F.gid.getD x 0 = b ∧ ⟨x, hx⟩ ∈ Pushed)
    (hpushed_Ust : ∀ x : Fin F.M, x ∈ Pushed →
      st.present.getD (F.own.getD x.val 0) false = true →
      st.present.getD (F.gid.getD x.val 0) false = true →
      x.val ∈ (st.Ust.getD (F.own.getD x.val 0) #[]).toList)
    (hret_np : ∀ x : Fin F.M, x ∈ Retired →
      st.present.getD (F.own.getD x.val 0) false = true →
      st.present.getD (F.gid.getD x.val 0) false = false)
    (hcnt_sp : ∀ x : Fin F.M, ∀ (ha : F.own.getD x.val 0 < n),
      ⟨F.own.getD x.val 0, ha⟩ ∈ init →
      st.present.getD (F.own.getD x.val 0) false = true →
      st.cnt.getD x.val 0 =
        ((F.upF.getD x.val #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length)
    (hcnt_z : ∀ x : Fin F.M, ∀ (ha : F.own.getD x.val 0 < n),
      ⟨F.own.getD x.val 0, ha⟩ ∈ init →
      st.present.getD (F.own.getD x.val 0) false = true →
      (st.cnt.getD x.val 0 = 0 ↔ x.val ∈ work0.toList ∨ x ∈ Pushed ∨ x ∈ insert v Retired))
    (hstage_init : ∀ x : Fin F.M, (x ∈ Pushed ∨ x ∈ Retired) →
      ∃ ha : F.own.getD x.val 0 < n, ⟨F.own.getD x.val 0, ha⟩ ∈ init)
    (hv_not_R : v ∉ Retired)
    (hv_own_init : ∃ ha : F.own.getD v.val 0 < n, ⟨F.own.getD v.val 0, ha⟩ ∈ init)
    (hv_own_pr : st.present.getD (F.own.getD v.val 0) false = true)
    (hv_gid_pr : st.present.getD (F.gid.getD v.val 0) false = false) :
    let res := (forL (F.dnF.getD v.val #[]).toList (st.cnt, work0) fun (cnt, work) w => do
      let c0 ← rd cnt w 0
      let cnt ← wr cnt w (c0 - 1)
      if c0 - 1 = 0 then
        let work ← push work w
        pure (cnt, work)
      else opn 1 (cnt, work)).run c
    TTCInv F W init { st with cnt := res.1.1, work := res.1.2 } Pushed (insert v Retired) := by
  let ins := (F.dnF.getD v.val #[]).toList
  have hins_nd : ins.Nodup := hF.dnF_nodup v.val v.isLt
  let fbody : Array ℕ × Array ℕ → ℕ → Prog (Array ℕ × Array ℕ) := fun (cnt, work) w => do
    let c0 ← rd cnt w 0
    let cnt ← wr cnt w (c0 - 1)
    if c0 - 1 = 0 then
      let work ← push work w
      pure (cnt, work)
    else opn 1 (cnt, work)
  have hstep := forL_ind ins (st.cnt, work0) c fbody
    (fun pre _ cw _ =>
      cw.1.size = F.M ∧
      (∀ w ∈ cw.2.toList, w < F.M) ∧
      cw.2.toList.Nodup ∧
      (∀ w (hw : w < F.M), w ∈ cw.2.toList →
        ⟨w, hw⟩ ∉ Pushed ∧ ⟨w, hw⟩ ∉ insert v Retired ∧
        (∃ ha : F.own.getD w 0 < n, ⟨F.own.getD w 0, ha⟩ ∈ init ∧
          st.present.getD (F.own.getD w 0) false = true)) ∧
      (∀ w : Fin F.M, ∀ (ha : F.own.getD w.val 0 < n),
        ⟨F.own.getD w.val 0, ha⟩ ∈ init →
        st.present.getD (F.own.getD w.val 0) false = true →
        cw.1.getD w.val 0 =
          ((F.upF.getD w.val #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length -
            (if w.val ∈ pre then 1 else 0)) ∧
      (∀ w : Fin F.M, ∀ (ha : F.own.getD w.val 0 < n),
        ⟨F.own.getD w.val 0, ha⟩ ∈ init →
        st.present.getD (F.own.getD w.val 0) false = true →
        (cw.1.getD w.val 0 = 0 ↔ w.val ∈ cw.2.toList ∨ w ∈ Pushed ∨ w ∈ insert v Retired)))
    (⟨hcnt_sz, hwork0_lt, hwork0_nd, hwork0_disj,
      fun w ha hwi hwp => by simp [hcnt_sp w ha hwi hwp], hcnt_z⟩)
    (fun pre w suf cw c1 hpre ⟨hcsz, hwlt, hwnd, hwdisj, hcspec, hczero⟩ => by
      have hw_in_dnF : w ∈ ins := by rw [← hpre]; simp
      have hw_lt : w < F.M := hF.dnF_lt v.val v.isLt w hw_in_dnF
      have hv_in_upF : v.val ∈ (F.upF.getD w #[]).toList := ((hF.dnF_mem w hw_lt v.val).mp hw_in_dnF).2
      have hw_own : F.own.getD w 0 = F.own.getD v.val 0 := (hF.upF_lt_and_own hw_lt hv_in_upF).2.symm
      obtain ⟨ha_v, hinit_v⟩ := hv_own_init
      have ha_w : F.own.getD w 0 < n := hw_own ▸ ha_v
      have hinit_w : ⟨F.own.getD w 0, ha_w⟩ ∈ init := by convert hinit_v using 1; exact Fin.ext hw_own
      have hpr_w : st.present.getD (F.own.getD w 0) false = true := hw_own ▸ hv_own_pr
      have hw_not_pre : w ∉ pre := by
        have hnd := hins_nd; rw [← hpre] at hnd
        intro hwp; exact (List.nodup_append.mp hnd).2.2 w hwp w (List.mem_cons_self ..) rfl
      have hcw_eq : cw.1.getD w 0 =
          ((F.upF.getD w #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length := by
        have := hcspec ⟨w, hw_lt⟩ ha_w hinit_w hpr_w
        simp only [hw_not_pre, ↓reduceIte, Nat.sub_zero] at this; exact this
      have hcw_pos : 0 < cw.1.getD w 0 := by
        rw [hcw_eq]; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hv_in_upF, by simp [hv_not_R]⟩)
      have hw_not_stage : w ∉ cw.2.toList ∧ ⟨w, hw_lt⟩ ∉ Pushed ∧ ⟨w, hw_lt⟩ ∉ insert v Retired := by
        have hnz : cw.1.getD w 0 ≠ 0 := by omega
        have := (hczero ⟨w, hw_lt⟩ ha_w hinit_w hpr_w).not.mp hnz
        push Not at this; exact this
      set c0 := cw.1.getD w 0
      have hrun_step : ((fbody cw w).run (c1 + 1)).1 =
          (cw.1.setIfInBounds w (c0 - 1), if c0 - 1 = 0 then cw.2.push w else cw.2) := by
        by_cases h0 : c0 - 1 = 0 <;>
          simp only [fbody, run_bind, run_rd, run_wr, run_push, run_opn, run_pure, h0, ↓reduceIte, c0]
      rw [hrun_step]
      refine ⟨by simp [hcsz], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hwlt x hx
          · exact hw_lt
        · simp only [h0, ↓reduceIte] at hx; exact hwlt x hx
      · by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.nodup_append]
          exact ⟨hwnd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hw_not_stage.1 hx⟩
        · simp only [h0, ↓reduceIte]; exact hwnd
      · intro x hx hmem
        by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · exact hwdisj x hx hmem
          · exact ⟨hw_not_stage.2.1, hw_not_stage.2.2, ⟨ha_w, hinit_w, hpr_w⟩⟩
        · simp only [h0, ↓reduceIte] at hmem; exact hwdisj x hx hmem
      · intro x ha_x hinit_x hpr_x
        rw [getD_setIfInBounds]
        by_cases hxw : x.val = w
        · have hx_eq : x = ⟨w, hw_lt⟩ := Fin.ext hxw
          subst hx_eq
          simp only [true_and, hcsz, hw_lt, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
          rw [hcw_eq]
        · simp only [hxw, false_and, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
          exact hcspec x ha_x hinit_x hpr_x
      · intro x ha_x hinit_x hpr_x
        rw [getD_setIfInBounds]
        by_cases hxw : x.val = w
        · have hx_eq : x = ⟨w, hw_lt⟩ := Fin.ext hxw
          subst hx_eq
          simp only [true_and, hcsz, hw_lt, ↓reduceIte]
          by_cases h0 : c0 - 1 = 0
          · simp [h0, Array.toList_push]
          · simp [h0, hw_not_stage.1, hw_not_stage.2.1, hw_not_stage.2.2]
        · simp only [hxw, false_and, ↓reduceIte]
          rw [hczero x ha_x hinit_x hpr_x]
          by_cases h0 : c0 - 1 = 0
          · simp [h0, Array.toList_push, hxw]
          · simp [h0])
  obtain ⟨hcsz, hwlt, hwnd, hwdisj, hcspec, hczero⟩ := hstep
  exact
    { present_sz := hpresent_sz, cnt_sz := hcsz, Ust_sz := hUst_sz, occ_sz := hocc_sz,
      alive_sub_W := halive_sub, work_lt := hwlt, work_nodup := hwnd, work_disj := hwdisj,
      Ust_nodup := hUst_nd, Ust_spec := hUst_sp, occ_nodup := hocc_nd, occ_spec := hocc_sp,
      pushed_in_Ust := hpushed_Ust,
      retired_not_present := fun w hw hpr => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv_gid_pr
        · exact hret_np w hw hpr
      cnt_spec := fun w ha hinit hpr => by
        rw [hcspec w ha hinit hpr, filter_length_insert _ (hF.upF_nodup w.val w.isLt) Retired v hv_not_R]
        have hiff : w.val ∈ ins ↔ v.val ∈ (F.upF.getD w.val #[]).toList := by
          simpa [ins] using (hF.dnF_mem w.val w.isLt v.val).trans (and_iff_right v.isLt)
        simp [hiff]
      cnt_zero_iff := hczero
      stage_init := fun w hw => by
        rcases hw with hw | hw
        · exact hstage_init w (Or.inl hw)
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hv_own_init
          · exact hstage_init w (Or.inr hw) }

lemma ttcSettle_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {W init : Finset (Fin n)}
    (fuel : ℕ) (hfuel : F.M < fuel)
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) (c : ℕ)
    (hinv : TTCInv F W init st Pushed Retired)
    (hquiesc_pushed : ∀ v : Fin F.M, v ∈ Pushed →
      st.present.getD (F.own.getD v.val 0) false = true →
      st.present.getD (F.gid.getD v.val 0) false = false →
      v ∈ Retired) :
    let res := (ttcSettle F fuel st).run c
    res.1.present = st.present ∧
    ∃ Pushed' Retired', Pushed ⊆ Pushed' ∧ Retired ⊆ Retired' ∧
      TTCInv F W init res.1 Pushed' Retired' ∧
      TTCQuiescent F res.1 Pushed' Retired' := by
  let body : TTCSt → Prog (Option TTCSt) := fun s => do
    let (top, work) ← pop s.work
    match top with
    | none => pure none
    | some v => do
      let h ← rd F.gid v 0
      let pr ← rd s.present h false
      if pr then
        let a ← rd F.own v 0
        let Ust ← pushAt s.Ust a v
        let occ ← pushAt s.occ h v
        pure (some { s with work := work, Ust := Ust, occ := occ })
      else
        let ins ← rd F.dnF v #[]
        let (cnt, work) ← forL ins.toList (s.cnt, work) fun (cnt, work) w => do
          let c ← rd cnt w 0
          let cnt ← wr cnt w (c - 1)
          if c - 1 = 0 then
            let work ← push work w
            pure (cnt, work)
          else opn 1 (cnt, work)
        pure (some { s with cnt := cnt, work := work })
  let P_loop : ℕ → TTCSt → ℕ → Prop := fun m s _ =>
    s.present = st.present ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F W init s P' R' ∧
      (∀ v : Fin F.M, v ∈ P' →
        s.present.getD (F.own.getD v.val 0) false = true →
        s.present.getD (F.gid.getD v.val 0) false = false →
        v ∈ R') ∧
      m = F.M - (P' ∪ R').card
  let Q_loop : TTCSt → ℕ → Prop := fun s _ =>
    s.present = st.present ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F W init s P' R' ∧ TTCQuiescent F s P' R'
  exact whileF_ind P_loop Q_loop body
    (fun m s c1 ⟨hpr_eq, P', R', hPP', hRR', hinv', hqp', hm⟩ => by
      cases htop : s.work.back? with
      | none =>
        have hempty : s.work.toList = [] := (back?_none_iff s.work).mp htop
        have hstep : (body s).run (c1 + 1) = (none, c1 + 2) := by
          simp only [body, run_bind, run_pop, htop, run_pure]
        rw [hstep]
        exact ⟨hpr_eq, P', R', hPP', hRR', hinv', hempty, hqp'⟩
      | some v =>
        have hlist := back?_some_toList s.work v htop
        have hv_mem : v ∈ s.work.toList := by rw [hlist]; simp
        have hv_lt : v < F.M := hinv'.work_lt v hv_mem
        have hv_not_pop : v ∉ s.work.pop.toList := by
          have hnd := hinv'.work_nodup; rw [hlist, List.nodup_append] at hnd
          intro h; exact hnd.2.2 v h v (List.mem_cons_self ..) rfl
        have hpop_nd : s.work.pop.toList.Nodup := by
          have hnd := hinv'.work_nodup; rw [hlist, List.nodup_append] at hnd; exact hnd.1
        have hpop_sub : ∀ x ∈ s.work.pop.toList, x ∈ s.work.toList := fun x hx => by
          rw [hlist]; exact List.mem_append_left _ hx
        let vf : Fin F.M := ⟨v, hv_lt⟩
        obtain ⟨hv_not_P, hv_not_R, ha_v, hinit_v, hown_pr⟩ := hinv'.work_disj v hv_lt hv_mem
        have hcard_lt : (P' ∪ R').card < F.M := by
          have h1 : (P' ∪ R') ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ vf) with h | h
            · exact hv_not_P h
            · exact hv_not_R h
          simpa using Finset.card_lt_card h1
        have hgid_lt : F.gid.getD v 0 < n := hF.gid_lt hv_lt
        by_cases hpr : s.present.getD (F.gid.getD v 0) false = true
        · have hstep : (body s).run (c1 + 1) =
              (some { s with work := s.work.pop,
                             Ust := s.Ust.modify (F.own.getD v 0) (·.push v),
                             occ := s.occ.modify (F.gid.getD v 0) (·.push v) }, c1 + 7) := by
            simp only [body, run_bind, run_pop, htop, run_rd, hpr, ↓reduceIte, run_pushAt, run_pure]
          rw [hstep]
          have hcard_inc : (insert vf P' ∪ R').card = (P' ∪ R').card + 1 := by
            rw [Finset.insert_union, Finset.card_insert_of_notMem]; simp [vf, hv_not_P, hv_not_R]
          refine ⟨F.M - (insert vf P' ∪ R').card, by omega, hpr_eq,
            insert vf P', R', hPP'.trans (Finset.subset_insert _ _), hRR', ?_, ?_, rfl⟩
          · exact
              { present_sz := hinv'.present_sz, cnt_sz := hinv'.cnt_sz,
                Ust_sz := by simp [hinv'.Ust_sz], occ_sz := by simp [hinv'.occ_sz],
                alive_sub_W := hinv'.alive_sub_W,
                work_lt := fun x hx => hinv'.work_lt x (hpop_sub x hx), work_nodup := hpop_nd,
                work_disj := fun x hx hmem => by
                  obtain ⟨h1, h2, h3⟩ := hinv'.work_disj x hx (hpop_sub x hmem)
                  refine ⟨fun hm => ?_, h2, h3⟩
                  rcases Finset.mem_insert.mp hm with heq | hm
                  · rw [show x = v from congrArg Fin.val heq] at hmem; exact hv_not_pop hmem
                  · exact h1 hm
                Ust_nodup := fun a ha => by
                  rw [getD_modify]
                  by_cases heq : a = F.own.getD v 0
                  · subst heq
                    simp only [true_and, hinv'.Ust_sz, ha_v, ↓reduceIte, Array.toList_push, List.nodup_append]
                    refine ⟨hinv'.Ust_nodup _ ha_v, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
                    simp at hy; rw [hy] at hxy; rw [hxy] at hx
                    exact hv_not_P (hinv'.Ust_spec _ ha_v v hx).2.2
                  · simp only [heq, false_and, ↓reduceIte]; exact hinv'.Ust_nodup a ha
                Ust_spec := fun a ha x hx => by
                  rw [getD_modify] at hx
                  by_cases heq : a = F.own.getD v 0
                  · subst heq
                    simp only [true_and, hinv'.Ust_sz, ha_v, ↓reduceIte, Array.toList_push,
                      List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · obtain ⟨hxlt, ho, hPm⟩ := hinv'.Ust_spec _ ha_v x hx
                      exact ⟨hxlt, ho, Finset.mem_insert_of_mem hPm⟩
                    · exact ⟨hv_lt, rfl, Finset.mem_insert_self ..⟩
                  · simp only [heq, false_and, ↓reduceIte] at hx
                    obtain ⟨hxlt, ho, hPm⟩ := hinv'.Ust_spec a ha x hx
                    exact ⟨hxlt, ho, Finset.mem_insert_of_mem hPm⟩
                occ_nodup := fun b hb => by
                  rw [getD_modify]
                  by_cases heq : b = F.gid.getD v 0
                  · subst heq
                    simp only [true_and, hinv'.occ_sz, hgid_lt, ↓reduceIte, Array.toList_push, List.nodup_append]
                    refine ⟨hinv'.occ_nodup _ hgid_lt, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
                    simp at hy; rw [hy] at hxy; rw [hxy] at hx
                    exact hv_not_P ((hinv'.occ_spec _ hgid_lt v).mp hx).2.2
                  · simp only [heq, false_and, ↓reduceIte]; exact hinv'.occ_nodup b hb
                occ_spec := fun b hb x => by
                  rw [getD_modify]
                  by_cases heq : b = F.gid.getD v 0
                  · subst heq
                    simp only [true_and, hinv'.occ_sz, hgid_lt, ↓reduceIte, Array.toList_push,
                      List.mem_append, List.mem_singleton, hinv'.occ_spec _ hgid_lt]
                    constructor
                    · rintro (⟨hxlt, hg, hPm⟩ | rfl)
                      · exact ⟨hxlt, hg, Finset.mem_insert_of_mem hPm⟩
                      · exact ⟨hv_lt, rfl, Finset.mem_insert_self ..⟩
                    · rintro ⟨hxlt, hg, hPm⟩
                      rcases Finset.mem_insert.mp hPm with hxv | hPm
                      · exact Or.inr (congrArg Fin.val hxv)
                      · exact Or.inl ⟨hxlt, hg, hPm⟩
                  · simp only [heq, false_and, ↓reduceIte, hinv'.occ_spec b hb]
                    constructor
                    · rintro ⟨hxlt, hg, hPm⟩; exact ⟨hxlt, hg, Finset.mem_insert_of_mem hPm⟩
                    · rintro ⟨hxlt, hg, hPm⟩
                      rcases Finset.mem_insert.mp hPm with hxv | hPm
                      · rw [show x = v from congrArg Fin.val hxv] at hg; exact absurd hg.symm heq
                      · exact ⟨hxlt, hg, hPm⟩
                pushed_in_Ust := fun x hx hpx hgx => by
                  rw [getD_modify]
                  rcases Finset.mem_insert.mp hx with rfl | hx
                  · simp only [vf, hinv'.Ust_sz, ha_v, and_self, ↓reduceIte, Array.toList_push,
                      List.mem_append, List.mem_singleton, or_true]
                  · by_cases heq : F.own.getD x.val 0 = F.own.getD v 0
                    · simp only [heq, hinv'.Ust_sz, ha_v, and_self, ↓reduceIte, Array.toList_push,
                        List.mem_append, List.mem_singleton]
                      exact Or.inl (by rw [← heq]; exact hinv'.pushed_in_Ust x hx hpx hgx)
                    · simp only [heq, false_and, ↓reduceIte]; exact hinv'.pushed_in_Ust x hx hpx hgx
                retired_not_present := hinv'.retired_not_present
                cnt_spec := hinv'.cnt_spec
                cnt_zero_iff := fun x hax hix hpx => by
                  rw [hinv'.cnt_zero_iff x hax hix hpx, hlist]
                  simp only [List.mem_append, List.mem_singleton, Finset.mem_insert]
                  constructor
                  · rintro ((h | h) | h | h)
                    · exact Or.inl h
                    · exact Or.inr (Or.inl (Or.inl (Fin.ext h)))
                    · exact Or.inr (Or.inl (Or.inr h))
                    · exact Or.inr (Or.inr h)
                  · rintro (h | (rfl | h) | h)
                    · exact Or.inl (Or.inl h)
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr h)
                stage_init := fun x hx => by
                  rcases hx with hx | hx
                  · rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact ⟨ha_v, hinit_v⟩
                    · exact hinv'.stage_init x (Or.inl hx)
                  · exact hinv'.stage_init x (Or.inr hx) }
          · intro x hx hpx hgx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · rw [hpr] at hgx; cases hgx
            · exact hqp' x hx hpx hgx
        · have hpr_f : s.present.getD (F.gid.getD v 0) false = false := Bool.eq_false_iff.mpr hpr
          let loop := forL (F.dnF.getD v #[]).toList (s.cnt, s.work.pop) fun (cnt, work) w => do
            let c0 ← rd cnt w 0
            let cnt ← wr cnt w (c0 - 1)
            if c0 - 1 = 0 then
              let work ← push work w
              pure (cnt, work)
            else opn 1 (cnt, work)
          have hstep : (body s).run (c1 + 1) =
              (some { s with cnt := (loop.run (c1 + 5)).1.1, work := (loop.run (c1 + 5)).1.2 },
                (loop.run (c1 + 5)).2) := by
            simp only [body, run_bind, run_pop, htop, run_rd, hpr_f, Bool.false_eq_true,
              ↓reduceIte, run_pure, loop]
          rw [hstep]
          have hinv_new := retire_dnF_loop hF s s.work.pop P' R' vf (c1 + 5)
            hinv'.present_sz hinv'.cnt_sz hinv'.Ust_sz hinv'.occ_sz hinv'.alive_sub_W
            (fun x hx => hinv'.work_lt x (hpop_sub x hx)) hpop_nd
            (fun x hx hmem => by
              obtain ⟨h1, h2, h3⟩ := hinv'.work_disj x hx (hpop_sub x hmem)
              refine ⟨h1, fun hm => ?_, h3⟩
              rcases Finset.mem_insert.mp hm with heq | hm
              · rw [show x = v from congrArg Fin.val heq] at hmem; exact hv_not_pop hmem
              · exact h2 hm)
            hinv'.Ust_nodup hinv'.Ust_spec hinv'.occ_nodup hinv'.occ_spec
            hinv'.pushed_in_Ust hinv'.retired_not_present hinv'.cnt_spec
            (fun x hax hix hpx => by
              rw [hinv'.cnt_zero_iff x hax hix hpx, hlist]
              simp only [List.mem_append, List.mem_singleton, Finset.mem_insert]
              constructor
              · rintro ((h | h) | h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
              · rintro (h | h | (rfl | h))
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr (Or.inr h))
            hinv'.stage_init hv_not_R ⟨ha_v, hinit_v⟩ hown_pr hpr_f
          have hcard_inc : (P' ∪ insert vf R').card = (P' ∪ R').card + 1 := by
            rw [Finset.union_insert, Finset.card_insert_of_notMem]; simp [vf, hv_not_P, hv_not_R]
          refine ⟨F.M - (P' ∪ insert vf R').card, by omega, hpr_eq,
            P', insert vf R', hPP', hRR'.trans (Finset.subset_insert _ _), hinv_new,
            fun x hx hpx hgx => Finset.mem_insert_of_mem (hqp' x hx hpx hgx), rfl⟩)
    fuel (F.M - (Pushed ∪ Retired).card) st c (by omega)
    ⟨rfl, Pushed, Retired, Finset.Subset.refl _, Finset.Subset.refl _, hinv, hquiesc_pushed, rfl⟩

lemma ttcRemove_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {W init : Finset (Fin n)}
    (fuel : ℕ) (hfuel : F.M < fuel)
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) (b : Fin n) (c : ℕ)
    (hinv : TTCInv F W init st Pushed Retired)
    (hquiesc : TTCQuiescent F st Pushed Retired)
    (hb_pr : st.present.getD b.val false = true) :
    let res := (ttcRemove F fuel st b.val).run c
    res.1.present = st.present.setIfInBounds b.val false ∧
    ∃ Pushed' Retired', Pushed ⊆ Pushed' ∧ Retired ⊆ Retired' ∧
      TTCInv F W init res.1 Pushed' Retired' ∧
      TTCQuiescent F res.1 Pushed' Retired' := by
  let present1 := st.present.setIfInBounds b.val false
  have hpr1_sz : present1.size = n := by simp [present1, hinv.present_sz]
  have hpr1_get : ∀ x : ℕ, present1.getD x false = if x = b.val then false else st.present.getD x false := by
    intro x; simp only [present1, getD_setIfInBounds, hinv.present_sz, b.isLt, and_true]
  have hpr1_sub : ∀ x : ℕ, present1.getD x false = true → st.present.getD x false = true := by
    intro x hx; rw [hpr1_get] at hx
    by_cases h : x = b.val
    · rw [if_pos h] at hx; exact absurd hx Bool.false_ne_true
    · rw [if_neg h] at hx; exact hx
  let os := (st.occ.getD b.val #[]).toList
  have hos_nd : os.Nodup := hinv.occ_nodup b.val b.isLt
  let st1 : TTCSt := { st with present := present1 }
  have hinv1 : TTCInv F W init st1 Pushed Retired :=
    { present_sz := hpr1_sz, cnt_sz := hinv.cnt_sz, Ust_sz := hinv.Ust_sz, occ_sz := hinv.occ_sz,
      alive_sub_W := fun a ha => hinv.alive_sub_W a (hpr1_sub a.val ha),
      work_lt := hinv.work_lt, work_nodup := hinv.work_nodup,
      work_disj := fun v hv hm => by rw [hquiesc.1] at hm; cases hm
      Ust_nodup := hinv.Ust_nodup, Ust_spec := hinv.Ust_spec,
      occ_nodup := hinv.occ_nodup, occ_spec := hinv.occ_spec,
      pushed_in_Ust := fun v hv hpo hpg => hinv.pushed_in_Ust v hv (hpr1_sub _ hpo) (hpr1_sub _ hpg),
      retired_not_present := fun v hv hpo => by
        have h0 := hinv.retired_not_present v hv (hpr1_sub _ hpo)
        rw [hpr1_get]; split_ifs
        · rfl
        · exact h0
      cnt_spec := fun v ha hi hpo => hinv.cnt_spec v ha hi (hpr1_sub _ hpo)
      cnt_zero_iff := fun v ha hi hpo => hinv.cnt_zero_iff v ha hi (hpr1_sub _ hpo)
      stage_init := hinv.stage_init }
  let body := fun (cw : Array ℕ × Array ℕ) (v : ℕ) => do
    let a ← rd F.own v 0
    let pa ← rd present1 a false
    if pa then
      let ins ← rd F.dnF v #[]
      forL ins.toList cw fun (cnt, work) w => do
        let c0 ← rd cnt w 0
        let cnt ← wr cnt w (c0 - 1)
        if c0 - 1 = 0 then
          let work ← push work w
          pure (cnt, work)
        else opn 1 (cnt, work)
    else opn 1 cw
  have hloop := forL_ind os (st.cnt, st.work) (c + 2) body
    (fun pre _ cw _ =>
      ∃ R', Retired ⊆ R' ∧
        TTCInv F W init { st1 with cnt := cw.1, work := cw.2 } Pushed R' ∧
        (∀ x : Fin F.M, x ∈ Pushed → present1.getD (F.own.getD x.val 0) false = true →
          (x.val ∈ pre ∨ st.present.getD (F.gid.getD x.val 0) false = false) → x ∈ R') ∧
        (∀ x : Fin F.M, x ∈ Pushed → present1.getD (F.own.getD x.val 0) false = true →
          F.gid.getD x.val 0 = b.val → x.val ∉ pre → x ∉ R'))
    (⟨Retired, Finset.Subset.refl _, hinv1,
      (fun x hx hpo hdisj => by
        rcases hdisj with hm | hfg
        · cases hm
        · exact hquiesc.2 x hx (hpr1_sub _ hpo) hfg),
      fun x _ hpo hgb _ hxR => by
        have hnp := hinv.retired_not_present x hxR (hpr1_sub _ hpo)
        rw [hgb, hb_pr] at hnp; cases hnp⟩)
    (fun pre v suf cw c1 hpre ⟨R', hRR', hinv', hdone, hnotyet⟩ => by
      have hv_os : v ∈ os := by rw [← hpre]; simp
      obtain ⟨hv_lt, hv_gid, hv_P⟩ := (hinv.occ_spec b.val b.isLt v).mp hv_os
      let vf : Fin F.M := ⟨v, hv_lt⟩
      have hv_not_pre : v ∉ pre := by
        have hnd := hos_nd; rw [← hpre] at hnd
        intro hvp; exact (List.nodup_append.mp hnd).2.2 v hvp v (List.mem_cons_self ..) rfl
      by_cases hpa : present1.getD (F.own.getD v 0) false = true
      · have hv_not_R : vf ∉ R' := hnotyet vf hv_P hpa hv_gid hv_not_pre
        have hv_init := hinv'.stage_init vf (Or.inl hv_P)
        have hv_gid_pr : present1.getD (F.gid.getD v 0) false = false := by rw [hv_gid, hpr1_get]; simp
        have hstep : ((body cw v).run (c1 + 1)).1 =
            ((forL (F.dnF.getD v #[]).toList cw fun (cnt, work) w => do
              let c0 ← rd cnt w 0
              let cnt ← wr cnt w (c0 - 1)
              if c0 - 1 = 0 then
                let work ← push work w
                pure (cnt, work)
              else opn 1 (cnt, work)).run (c1 + 4)).1 := by
          simp only [body, run_bind, run_rd, hpa, ↓reduceIte]
        rw [hstep]
        have hinv_new := retire_dnF_loop hF { st1 with cnt := cw.1, work := cw.2 } cw.2
          Pushed R' vf (c1 + 4)
          hinv'.present_sz hinv'.cnt_sz hinv'.Ust_sz hinv'.occ_sz hinv'.alive_sub_W
          hinv'.work_lt hinv'.work_nodup
          (fun w hw hm => by
            obtain ⟨h1, h2, h3⟩ := hinv'.work_disj w hw hm
            refine ⟨h1, fun hmR => ?_, h3⟩
            rcases Finset.mem_insert.mp hmR with heq | hmR
            · exact h1 (heq ▸ hv_P)
            · exact h2 hmR)
          hinv'.Ust_nodup hinv'.Ust_spec hinv'.occ_nodup hinv'.occ_spec
          hinv'.pushed_in_Ust hinv'.retired_not_present hinv'.cnt_spec
          (fun x hax hix hpx => by
            rw [hinv'.cnt_zero_iff x hax hix hpx]
            constructor
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem h))
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · rcases Finset.mem_insert.mp h with rfl | h
                · exact Or.inr (Or.inl hv_P)
                · exact Or.inr (Or.inr h))
          hinv'.stage_init hv_not_R hv_init hpa hv_gid_pr
        refine ⟨insert vf R', hRR'.trans (Finset.subset_insert _ _), hinv_new, ?_, ?_⟩
        · intro x hx hpo hdisj
          rcases hdisj with hm | hfg
          · rw [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | heq
            · exact Finset.mem_insert_of_mem (hdone x hx hpo (Or.inl hm))
            · have : x = vf := Fin.ext heq; subst this; exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (hdone x hx hpo (Or.inr hfg))
        · intro x hx hpo hgx hnot hm
          rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hnot (by simp [vf])
          · exact hnotyet x hx hpo hgx (fun h => hnot (List.mem_append_left _ h)) hm
      · have hpa_f : present1.getD (F.own.getD v 0) false = false := Bool.eq_false_iff.mpr hpa
        have hstep : ((body cw v).run (c1 + 1)).1 = cw := by
          simp only [body, run_bind, run_rd, hpa_f, Bool.false_eq_true, ↓reduceIte, run_opn]
        rw [hstep]
        refine ⟨R', hRR', hinv', ?_, fun x hx hpo hgx hnot =>
          hnotyet x hx hpo hgx (fun h => hnot (List.mem_append_left _ h))⟩
        intro x hx hpo hdisj
        rcases hdisj with hm | hfg
        · rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | heq
          · exact hdone x hx hpo (Or.inl hm)
          · rw [heq, hpa_f] at hpo; cases hpo
        · exact hdone x hx hpo (Or.inr hfg))
  obtain ⟨R1, hRR1, hinv_after, hdone_all, _⟩ := hloop
  have hqp1 : ∀ x : Fin F.M, x ∈ Pushed →
      present1.getD (F.own.getD x.val 0) false = true →
      present1.getD (F.gid.getD x.val 0) false = false → x ∈ R1 := by
    intro x hx hpo hpg
    rw [hpr1_get] at hpg
    by_cases hgb : F.gid.getD x.val 0 = b.val
    · exact hdone_all x hx hpo (Or.inl ((hinv.occ_spec b.val b.isLt x.val).mpr ⟨x.isLt, hgb, hx⟩))
    · simp only [hgb, ↓reduceIte] at hpg; exact hdone_all x hx hpo (Or.inr hpg)
  set cw_fin := (forL os (st.cnt, st.work) body).run (c + 2)
  have hrun_rem : (ttcRemove F fuel st b.val).run c =
      (ttcSettle F fuel { st1 with cnt := cw_fin.1.1, work := cw_fin.1.2 }).run cw_fin.2 := by
    simp only [ttcRemove, run_bind, run_wr, run_rd]; rfl
  rw [hrun_rem]
  have ⟨hpr_eq, P2, R2, hPP2, hR1R2, hinv2, hq2⟩ :=
    ttcSettle_spec hF fuel hfuel { st1 with cnt := cw_fin.1.1, work := cw_fin.1.2 } Pushed R1 cw_fin.2 hinv_after hqp1
  exact ⟨hpr_eq, P2, R2, hPP2, hRR1.trans hR1R2, hinv2, hq2⟩

lemma quiescent_retired_iff {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {W init : Finset (Fin n)}
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M))
    (hinv : TTCInv F W init st Pushed Retired) (hq : TTCQuiescent F st Pushed Retired) :
    ∀ (v : Fin F.M) (ha : F.own.getD v.val 0 < n),
      ⟨F.own.getD v.val 0, ha⟩ ∈ init →
      st.present.getD (F.own.getD v.val 0) false = true →
      (v ∈ Retired ↔
        st.present.getD (F.gid.getD v.val 0) false = false ∧
        ∀ u : Fin n, H.lt ⟨F.own.getD v.val 0, ha⟩ ⟨F.gid.getD v.val 0, hF.gid_lt v.isLt⟩ u →
          st.present.getD u.val false = false) := by
  intro v ha hinit hown_pr
  let a : Fin n := ⟨F.own.getD v.val 0, ha⟩
  have hwf : WellFounded (fun x y : Fin n => H.lt a y x) := by
    have : IsStrictOrder (Fin n) (fun x y => H.lt a y x) :=
      { irrefl := fun x => (H.isStrictOrder a).irrefl x
        trans := fun x y z h1 h2 => (H.isStrictOrder a).trans z y x h2 h1 }
    exact Finite.wellFounded_of_trans_of_irrefl _
  suffices h : ∀ (b : Fin n) (v : Fin F.M),
      F.own.getD v.val 0 = a.val → F.gid.getD v.val 0 = b.val →
      (v ∈ Retired ↔
        st.present.getD b.val false = false ∧
        ∀ u : Fin n, H.lt a b u → st.present.getD u.val false = false) from
    h ⟨F.gid.getD v.val 0, hF.gid_lt v.isLt⟩ v rfl rfl
  intro b
  induction b using hwf.induction with
  | h b ih =>
    intro v hown_v hgid_v
    have ha_v : F.own.getD v.val 0 < n := hown_v ▸ a.isLt
    have hinit_v : ⟨F.own.getD v.val 0, ha_v⟩ ∈ init := by convert hinit using 1; exact Fin.ext hown_v
    have hpr_v : st.present.getD (F.own.getD v.val 0) false = true := hown_v ▸ hown_pr
    have hacc_b : H.Acceptable a b := by
      have h0 := hF.acceptable_of_node hI v.isLt
      have h1 : (⟨F.own.getD v.val 0, hF.own_lt v.isLt⟩ : Fin n) = a := Fin.ext hown_v
      have h2 : (⟨F.gid.getD v.val 0, hF.gid_lt v.isLt⟩ : Fin n) = b := Fin.ext hgid_v
      rw [← h1, ← h2]; exact h0
    constructor
    · intro hvR
      refine ⟨by rw [← hgid_v]; exact hinv.retired_not_present v hvR hpr_v, fun u hbu => ?_⟩
      obtain ⟨d, hd_up, hdu⟩ := exists_cover_le hI a b u hacc_b hbu
      have hd_acc : H.Acceptable a d := by
        have ⟨_, hbd, _⟩ := ((hI a).2.2.1 b d).mp hd_up
        exact fun hda => hacc_b ((H.isStrictOrder a).trans b d a hbd hda)
      obtain ⟨w, hw_lt, hw_own, hw_gid⟩ := hF.exists_node hI a d hd_acc
      have hw_upF : w ∈ (F.upF.getD v.val #[]).toList := by
        rw [hF.upF_iff_cover hI v.isLt]
        refine ⟨hw_lt, by rw [hw_own, hown_v], ?_⟩
        have h1 : (⟨F.own.getD v.val 0, hF.own_lt v.isLt⟩ : Fin n) = a := Fin.ext hown_v
        have h2 : (⟨F.gid.getD v.val 0, hF.gid_lt v.isLt⟩ : Fin n) = b := Fin.ext hgid_v
        have h3 : (⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ : Fin n) = d := Fin.ext hw_gid
        rw [h1, h2, h3]; exact hd_up
      have hcnt0 : st.cnt.getD v.val 0 = 0 := (hinv.cnt_zero_iff v ha_v hinit_v hpr_v).mpr (Or.inr (Or.inr hvR))
      rw [hinv.cnt_spec v ha_v hinit_v hpr_v, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcnt0
      have hwR : ⟨w, hw_lt⟩ ∈ Retired := by
        have := hcnt0 w hw_upF; simp only [decide_eq_true_eq, not_not] at this; exact this.2
      have hbd : H.lt a b d := (((hI a).2.2.1 b d).mp hd_up).2.1
      have ⟨hd_f, hd_above⟩ := (ih d hbd ⟨w, hw_lt⟩ hw_own hw_gid).mp hwR
      rcases hdu with rfl | hdu
      · exact hd_f
      · exact hd_above u hdu
    · rintro ⟨hb_f, habove⟩
      have hcnt0 : st.cnt.getD v.val 0 = 0 := by
        rw [hinv.cnt_spec v ha_v hinit_v hpr_v, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro w hw_upF; simp only [decide_eq_true_eq, not_not]
        obtain ⟨hw_lt, hw_own, hw_up⟩ := (hF.upF_iff_cover hI v.isLt).mp hw_upF
        let d : Fin n := ⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩
        have h1 : (⟨F.own.getD v.val 0, hF.own_lt v.isLt⟩ : Fin n) = a := Fin.ext hown_v
        have h2 : (⟨F.gid.getD v.val 0, hF.gid_lt v.isLt⟩ : Fin n) = b := Fin.ext hgid_v
        rw [h1, h2] at hw_up
        have hbd : H.lt a b d := (((hI a).2.2.1 b d).mp hw_up).2.1
        refine ⟨hw_lt, (ih d hbd ⟨w, hw_lt⟩ (hw_own.trans hown_v) rfl).mpr ⟨habove d hbd, ?_⟩⟩
        intro u hdu; exact habove u ((H.isStrictOrder a).trans b d u hbd hdu)
      rcases (hinv.cnt_zero_iff v ha_v hinit_v hpr_v).mp hcnt0 with hwork | hP | hR
      · rw [hq.1] at hwork; cases hwork
      · exact hq.2 v hP hpr_v (by rw [hgid_v]; exact hb_f)
      · exact hR

lemma quiescent_Ust_maximal {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) {W init : Finset (Fin n)}
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M))
    (hinv : TTCInv F W init st Pushed Retired) (hq : TTCQuiescent F st Pushed Retired)
    (a : Fin n) (ha_init : a ∈ init) (ha_pr : st.present.getD a.val false = true) :
    (∀ v ∈ (st.Ust.getD a.val #[]).toList,
      st.present.getD (F.gid.getD v 0) false = true →
      ∃ hv : v < F.M,
        let b : Fin n := ⟨F.gid.getD v 0, hF.gid_lt hv⟩
        H.Acceptable a b ∧ ∀ u : Fin n, st.present.getD u.val false = true → ¬ H.lt a b u) ∧
    (∃ v ∈ (st.Ust.getD a.val #[]).toList, st.present.getD (F.gid.getD v 0) false = true) := by
  constructor
  · intro v hv hgb_pr
    obtain ⟨hv_lt, hv_own, hv_P⟩ := hinv.Ust_spec a.val a.isLt v hv
    let b : Fin n := ⟨F.gid.getD v 0, hF.gid_lt hv_lt⟩
    have hacc : H.Acceptable a b := by
      have h0 := hF.acceptable_of_node hI hv_lt
      have h1 : (⟨F.own.getD v 0, hF.own_lt hv_lt⟩ : Fin n) = a := Fin.ext hv_own
      rw [← h1]; exact h0
    refine ⟨hv_lt, hacc, fun u hu_pr hbu => ?_⟩
    obtain ⟨d, hd_up, hdu⟩ := exists_cover_le hI a b u hacc hbu
    have hd_acc : H.Acceptable a d := by
      have ⟨_, hbd, _⟩ := ((hI a).2.2.1 b d).mp hd_up
      exact fun hda => hacc ((H.isStrictOrder a).trans b d a hbd hda)
    obtain ⟨w, hw_lt, hw_own, hw_gid⟩ := hF.exists_node hI a d hd_acc
    have hw_upF : w ∈ (F.upF.getD v #[]).toList := by
      rw [hF.upF_iff_cover hI hv_lt]
      refine ⟨hw_lt, by rw [hw_own, hv_own], ?_⟩
      have h1 : (⟨F.own.getD v 0, hF.own_lt hv_lt⟩ : Fin n) = a := Fin.ext hv_own
      have h3 : (⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ : Fin n) = d := Fin.ext hw_gid
      rw [h1, h3]; exact hd_up
    have ha_v : F.own.getD v 0 < n := hv_own ▸ a.isLt
    have hinit_v : ⟨F.own.getD v 0, ha_v⟩ ∈ init := by convert ha_init using 1; exact Fin.ext hv_own
    have hpr_v : st.present.getD (F.own.getD v 0) false = true := hv_own ▸ ha_pr
    have hcnt0 : st.cnt.getD v 0 = 0 := (hinv.cnt_zero_iff ⟨v, hv_lt⟩ ha_v hinit_v hpr_v).mpr (Or.inr (Or.inl hv_P))
    rw [hinv.cnt_spec ⟨v, hv_lt⟩ ha_v hinit_v hpr_v, List.length_eq_zero_iff, List.filter_eq_nil_iff] at hcnt0
    have hwR : ⟨w, hw_lt⟩ ∈ Retired := by
      have := hcnt0 w hw_upF; simp only [decide_eq_true_eq, not_not] at this; exact this.2
    have hq_w := (quiescent_retired_iff hI hF st Pushed Retired hinv hq ⟨w, hw_lt⟩
      (hw_own ▸ a.isLt) (by convert ha_init using 1; exact Fin.ext hw_own) (hw_own ▸ ha_pr)).mp hwR
    rcases hdu with rfl | hdu
    · have h1 := hq_w.1; rw [hw_gid, hu_pr] at h1; cases h1
    · have h2 : st.present.getD u.val false = false := by
        apply hq_w.2 u
        convert hdu using 1
        · exact Fin.ext hw_own
        · exact Fin.ext hw_gid
      rw [hu_pr] at h2; cases h2
  · let S : Set (Fin n) := {b | H.Acceptable a b ∧ st.present.getD b.val false = true}
    have hSne : S.Nonempty := ⟨a, (H.isStrictOrder a).irrefl a, ha_pr⟩
    have hwf : WellFounded (fun x y : Fin n => H.lt a y x) := by
      have : IsStrictOrder (Fin n) (fun x y => H.lt a y x) :=
        { irrefl := fun x => (H.isStrictOrder a).irrefl x
          trans := fun x y z h1 h2 => (H.isStrictOrder a).trans z y x h2 h1 }
      exact Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨b, ⟨hb_acc, hb_pr⟩, hmax⟩ := hwf.has_min S hSne
    obtain ⟨v, hv_lt, hv_own, hv_gid⟩ := hF.exists_node hI a b hb_acc
    have ha_v : F.own.getD v 0 < n := hv_own ▸ a.isLt
    have hinit_v : ⟨F.own.getD v 0, ha_v⟩ ∈ init := by convert ha_init using 1; exact Fin.ext hv_own
    have hpr_v : st.present.getD (F.own.getD v 0) false = true := hv_own ▸ ha_pr
    have hcnt0 : st.cnt.getD v 0 = 0 := by
      rw [hinv.cnt_spec ⟨v, hv_lt⟩ ha_v hinit_v hpr_v, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hw_upF; simp only [decide_eq_true_eq, not_not]
      obtain ⟨hw_lt, hw_own, hw_up⟩ := (hF.upF_iff_cover hI hv_lt).mp hw_upF
      let d : Fin n := ⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩
      have h1 : (⟨F.own.getD v 0, hF.own_lt hv_lt⟩ : Fin n) = a := Fin.ext hv_own
      have h2 : (⟨F.gid.getD v 0, hF.gid_lt hv_lt⟩ : Fin n) = b := Fin.ext hv_gid
      rw [h1, h2] at hw_up
      have hbd : H.lt a b d := (((hI a).2.2.1 b d).mp hw_up).2.1
      have hnot_pr : ∀ u : Fin n, H.lt a b u → st.present.getD u.val false = false := by
        intro u hbu; by_contra h
        have hu_pr : st.present.getD u.val false = true := Bool.eq_true_of_not_eq_false h
        have hu_acc : H.Acceptable a u := fun hua => hb_acc ((H.isStrictOrder a).trans b u a hbu hua)
        exact hmax u ⟨hu_acc, hu_pr⟩ hbu
      refine ⟨hw_lt, (quiescent_retired_iff hI hF st Pushed Retired hinv hq ⟨w, hw_lt⟩
        (hw_own.trans hv_own ▸ a.isLt) (by convert ha_init using 1; exact Fin.ext (hw_own.trans hv_own))
        (hw_own.trans hv_own ▸ ha_pr)).mpr ⟨hnot_pr d hbd, fun u hdu => ?_⟩⟩
      apply hnot_pr u
      have hdu' : H.lt a d u := by
        have h1 : (⟨F.own.getD w 0, hF.own_lt hw_lt⟩ : Fin n) = a := Fin.ext (hw_own.trans hv_own)
        rw [← h1]; exact hdu
      exact (H.isStrictOrder a).trans b d u hbd hdu'
    rcases (hinv.cnt_zero_iff ⟨v, hv_lt⟩ ha_v hinit_v hpr_v).mp hcnt0 with hwork | hP | hR
    · rw [hq.1] at hwork; cases hwork
    · exact ⟨v, by rw [← hv_own]; exact hinv.pushed_in_Ust ⟨v, hv_lt⟩ hP hpr_v (hv_gid ▸ hb_pr), hv_gid ▸ hb_pr⟩
    · have hnp := hinv.retired_not_present ⟨v, hv_lt⟩ hR hpr_v
      rw [hv_gid, hb_pr] at hnp; cases hnp

lemma ttcCore_init_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (W : Finset (Fin n)) (fuel : ℕ) (hfuel : F.M < fuel)
    (inW : Array Bool) (hinW_sz : inW.size = n)
    (hinW_get : ∀ a : Fin n, inW.getD a.val false = decide (a ∈ W)) (c : ℕ) :
    let st0 : TTCSt :=
      { present := inW, cnt := Array.replicate F.M 0, Ust := Array.replicate n #[],
        occ := Array.replicate n #[], work := #[] }
    let res := (forL (List.range n) st0 fun st a => do
      let w ← rd inW a false
      if w then
        let o ← rd F.off a 0
        let o' ← rd F.off (a + 1) 0
        let st ← forL (List.range (o' - o)) st fun st i => do
          let outs ← rd F.upF (o + i) #[]
          let k ← lengthP outs.toList
          let cnt ← wr st.cnt (o + i) k
          if k = 0 then
            let work ← push st.work (o + i)
            pure { st with cnt := cnt, work := work }
          else opn 1 { st with cnt := cnt }
        ttcSettle F fuel st
      else opn 1 st).run c
    res.1.present = inW ∧
    ∃ Pushed Retired, TTCInv F W W res.1 Pushed Retired ∧ TTCQuiescent F res.1 Pushed Retired := by
  let st0 : TTCSt :=
    { present := inW, cnt := Array.replicate F.M 0, Ust := Array.replicate n #[],
      occ := Array.replicate n #[], work := #[] }
  let body := fun (st : TTCSt) (a : ℕ) => do
    let w ← rd inW a false
    if w then
      let o ← rd F.off a 0
      let o' ← rd F.off (a + 1) 0
      let st ← forL (List.range (o' - o)) st fun st i => do
        let outs ← rd F.upF (o + i) #[]
        let k ← lengthP outs.toList
        let cnt ← wr st.cnt (o + i) k
        if k = 0 then
          let work ← push st.work (o + i)
          pure { st with cnt := cnt, work := work }
        else opn 1 { st with cnt := cnt }
      ttcSettle F fuel st
    else opn 1 st
  have hL := forL_ind (List.range n) st0 c body
    (fun pre _ st _ =>
      st.present = inW ∧
      ∃ P R, TTCInv F W (W.filter (fun x : Fin n => x.val < pre.length)) st P R ∧
        TTCQuiescent F st P R)
    (⟨rfl, ∅, ∅,
      { present_sz := hinW_sz, cnt_sz := by simp [st0], Ust_sz := by simp [st0], occ_sz := by simp [st0],
        alive_sub_W := fun a ha => by simpa [st0, hinW_get a] using ha,
        work_lt := fun _ h => by simp [st0] at h, work_nodup := by simp [st0],
        work_disj := fun _ _ h => by simp [st0] at h,
        Ust_nodup := fun a ha => by simp [st0, getD_replicate, ha],
        Ust_spec := fun a ha v hv => by simp [st0, getD_replicate, ha] at hv,
        occ_nodup := fun b hb => by simp [st0, getD_replicate, hb],
        occ_spec := fun b hb v => by simp [st0, getD_replicate, hb],
        pushed_in_Ust := fun _ h => by simp at h, retired_not_present := fun _ h => by simp at h,
        cnt_spec := fun _ _ hi => by simp at hi, cnt_zero_iff := fun _ _ hi => by simp at hi,
        stage_init := fun _ h => by simp at h }, rfl, fun _ h => by simp at h⟩)
    (fun pre a suf st c1 hpre ⟨hpr_eq, P, R, hinv, hq⟩ => by
      have ha_eq : a = pre.length := by
        have hlt : pre.length < n := by have := congrArg List.length hpre; simp at this; omega
        have h1 : (pre ++ a :: suf)[pre.length]'(by simp) = a := by simp
        have h2 : (List.range n)[pre.length]'(by simp [hlt]) = pre.length := by simp
        have heq : (pre ++ a :: suf)[pre.length]'(by simp) = (List.range n)[pre.length]'(by simp [hlt]) := by congr 1
        rw [h1, h2] at heq; exact heq
      have ha_lt : a < n := by have := congrArg List.length hpre; simp at this; omega
      let af : Fin n := ⟨a, ha_lt⟩
      let init_old := W.filter (fun x : Fin n => x.val < pre.length)
      let init_new := W.filter (fun x : Fin n => x.val < (pre ++ [a]).length)
      by_cases haw : af ∈ W
      · have hwa : inW.getD a false = true := by simpa [af, haw] using hinW_get af
        have hinit_eq : init_new = insert af init_old := by
          ext x; simp only [init_new, init_old, Finset.mem_filter, Finset.mem_insert,
            List.length_append, List.length_singleton, Fin.ext_iff, af, ← ha_eq]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hxa : x.val = a
            · exact Or.inl hxa
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (hxa | ⟨h1, h2⟩)
            · exact ⟨by rw [show x = af from Fin.ext hxa]; exact haw, by omega⟩
            · exact ⟨h1, by omega⟩
        set o := F.off.getD a 0
        set o' := F.off.getD (a + 1) 0
        have hlen_eq : o' - o = (I.verts af).length := by
          have h1 := hF.off_step af; change o' = o + (I.verts af).length at h1; omega
        have ho_end : o + (I.verts af).length ≤ F.M := by
          have h1 := hF.off_step af; change o' = o + (I.verts af).length at h1
          have h2 := hF.off_mono (a + 1) n ha_lt le_rfl
          rw [hF.off_end] at h2; omega
        let f_in := fun (s : TTCSt) (i : ℕ) => do
          let outs ← rd F.upF (o + i) #[]
          let k ← lengthP outs.toList
          let cnt ← wr s.cnt (o + i) k
          if k = 0 then
            let work ← push s.work (o + i)
            pure { s with cnt := cnt, work := work }
          else opn 1 { s with cnt := cnt }
        have hinner := forL_ind (List.range (o' - o)) st (c1 + 4) f_in
          (fun pi _ s _ =>
            s.present = inW ∧ s.cnt.size = F.M ∧ s.Ust = st.Ust ∧ s.occ = st.occ ∧
            (∀ v ∈ s.work.toList, ∃ k < pi.length, v = o + k) ∧
            s.work.toList.Nodup ∧
            (∀ k (hk : k < pi.length),
              s.cnt.getD (o + k) 0 = (F.upF.getD (o + k) #[]).toList.length ∧
              (s.cnt.getD (o + k) 0 = 0 ↔ o + k ∈ s.work.toList)) ∧
            (∀ v : Fin F.M, F.own.getD v.val 0 ≠ a → s.cnt.getD v.val 0 = st.cnt.getD v.val 0))
          (⟨hpr_eq, hinv.cnt_sz, rfl, rfl, (fun v hv => by rw [hq.1] at hv; cases hv),
            (by rw [hq.1]; exact List.nodup_nil), (fun _ hk => by simp at hk), fun _ _ => rfl⟩)
          (fun pi i si_suf s c2 hpi ⟨hspr, hcsz, hUeq, hoeq, hwk_in, hwk_nd, hdone_i, hother⟩ => by
            have hi_eq : i = pi.length := by
              have hlt : pi.length < o' - o := by have := congrArg List.length hpi; simp at this; omega
              have h1 : (pi ++ i :: si_suf)[pi.length]'(by simp) = i := by simp
              have h2 : (List.range (o' - o))[pi.length]'(by simp [hlt]) = pi.length := by simp
              have heq : (pi ++ i :: si_suf)[pi.length]'(by simp) = (List.range (o' - o))[pi.length]'(by simp [hlt]) := by congr 1
              rw [h1, h2] at heq; exact heq
            have hi_lt : i < (I.verts af).length := by have := congrArg List.length hpi; simp at this; omega
            have hoi_lt : o + i < F.M := by omega
            have hoi_own : F.own.getD (o + i) 0 = a := (hF.node_spec af i hi_lt).2.1
            set k := (F.upF.getD (o + i) #[]).toList.length
            have hstep_i : ((f_in s i).run (c2 + 1)).1 =
                if k = 0 then { s with cnt := s.cnt.setIfInBounds (o + i) k, work := s.work.push (o + i) }
                else { s with cnt := s.cnt.setIfInBounds (o + i) k } := by
              by_cases hk0 : k = 0 <;>
                simp only [f_in, run_bind, run_rd, lengthP_val, run_wr, run_push, run_opn, run_pure, hk0, ↓reduceIte, k]
            rw [hstep_i]
            have hnot_wk : o + i ∉ s.work.toList := fun hm => by
              obtain ⟨k0, hk0, heq⟩ := hwk_in (o + i) hm; omega
            by_cases hk0 : k = 0
            · simp only [hk0, ↓reduceIte]
              refine ⟨hspr, by simp [hcsz], hUeq, hoeq, ?_, ?_, ?_, ?_⟩
              · intro v hv
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
                rcases hv with hv | rfl
                · obtain ⟨k0, hk0', rfl⟩ := hwk_in v hv; exact ⟨k0, by simp; omega, rfl⟩
                · exact ⟨i, by simp [hi_eq], rfl⟩
              · rw [Array.toList_push, List.nodup_append]
                exact ⟨hwk_nd, List.nodup_singleton _, fun x hx y hy hxy => by
                  simp at hy; subst hy; subst hxy; exact hnot_wk hx⟩
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                rw [getD_setIfInBounds]
                by_cases hji : j = i
                · rw [hji]; simp only [hcsz, hoi_lt, and_self, ↓reduceIte, Array.toList_push,
                    List.mem_append, List.mem_singleton, or_true]
                  exact ⟨hk0.symm, trivial⟩
                · have hjlt : j < pi.length := by omega
                  have hne : o + j ≠ o + i := by omega
                  simp only [hne, false_and, ↓reduceIte, Array.toList_push, List.mem_append,
                    List.mem_singleton, or_false]
                  exact hdone_i j hjlt
              · intro v hv_own
                rw [getD_setIfInBounds]
                have hne : v.val ≠ o + i := fun h => hv_own (h ▸ hoi_own)
                simp only [hne, false_and, ↓reduceIte]; exact hother v hv_own
            · simp only [hk0, ↓reduceIte]
              refine ⟨hspr, by simp [hcsz], hUeq, hoeq, ?_, hwk_nd, ?_, ?_⟩
              · intro v hv; obtain ⟨k0, hk0', rfl⟩ := hwk_in v hv; exact ⟨k0, by simp; omega, rfl⟩
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                rw [getD_setIfInBounds]
                by_cases hji : j = i
                · rw [hji]; simp only [hcsz, hoi_lt, and_self, ↓reduceIte]
                  exact ⟨rfl, iff_of_false hk0 hnot_wk⟩
                · have hjlt : j < pi.length := by omega
                  have hne : o + j ≠ o + i := by omega
                  simp only [hne, false_and, ↓reduceIte]; exact hdone_i j hjlt
              · intro v hv_own
                rw [getD_setIfInBounds]
                have hne : v.val ≠ o + i := fun h => hv_own (h ▸ hoi_own)
                simp only [hne, false_and, ↓reduceIte]; exact hother v hv_own)
        set res_in := (forL (List.range (o' - o)) st f_in).run (c1 + 4)
        obtain ⟨hspr, hcsz, hUeq, hoeq, hwk_in, hwk_nd, hdone_all, hother⟩ := hinner
        have hno_PR_a : ∀ v : Fin F.M, F.own.getD v.val 0 = a → v ∉ P ∧ v ∉ R := by
          intro v hown; constructor <;> intro hm <;>
          · obtain ⟨ha', hmem⟩ := hinv.stage_init v (by tauto)
            simp only [init_old, Finset.mem_filter] at hmem; omega
        have hinv_mid : TTCInv F W init_new res_in.1 P R := by
          rw [hinit_eq]
          exact
            { present_sz := hspr ▸ hinW_sz, cnt_sz := hcsz,
              Ust_sz := hUeq ▸ hinv.Ust_sz, occ_sz := hoeq ▸ hinv.occ_sz,
              alive_sub_W := fun x hx => hinv.alive_sub_W x (by rw [hpr_eq, ← hspr]; exact hx),
              work_lt := fun v hv => by obtain ⟨k, hk, rfl⟩ := hwk_in v hv; simp [hlen_eq] at hk; omega
              work_nodup := hwk_nd,
              work_disj := fun v hv hmem => by
                obtain ⟨k, hk, rfl⟩ := hwk_in v hmem; simp [hlen_eq] at hk
                have hown : F.own.getD (o + k) 0 = a := (hF.node_spec af k hk).2.1
                have ⟨h1, h2⟩ := hno_PR_a ⟨o + k, hv⟩ hown
                refine ⟨h1, h2, hown ▸ ha_lt, ?_, by rw [hspr, hown]; exact hwa⟩
                convert Finset.mem_insert_self af init_old using 1; exact Fin.ext hown
              Ust_nodup := hUeq ▸ hinv.Ust_nodup, Ust_spec := hUeq ▸ hinv.Ust_spec,
              occ_nodup := hoeq ▸ hinv.occ_nodup, occ_spec := hoeq ▸ hinv.occ_spec,
              pushed_in_Ust := fun v hv h1 h2 => by
                rw [hUeq]; exact hinv.pushed_in_Ust v hv (by rw [hpr_eq, ← hspr]; exact h1) (by rw [hpr_eq, ← hspr]; exact h2)
              retired_not_present := fun v hv h1 => by
                rw [hspr, ← hpr_eq]; exact hinv.retired_not_present v hv (by rw [hpr_eq, ← hspr]; exact h1)
              cnt_spec := fun v hav hinitv hprv => by
                by_cases hown : F.own.getD v.val 0 = a
                · obtain ⟨a', i, hi, hv_eq⟩ := hF.node_decompose v.val v.isLt
                  have ⟨_, ho', _⟩ := hF.node_spec a' i hi
                  have : a' = af := Fin.ext (by rw [← ho', ← hv_eq, hown]); subst this
                  rw [hv_eq, (hdone_all i (by simp [hlen_eq, hi])).1]
                  congr 1; symm; rw [List.filter_eq_self]
                  intro w hw; simp only [decide_eq_true_eq]
                  rintro ⟨hw_lt, hwR⟩
                  exact (hno_PR_a ⟨w, hw_lt⟩ ((hF.upF_lt_and_own (hv_eq ▸ v.isLt) hw).2.trans (hv_eq ▸ hown))).2 hwR
                · have hio : ⟨F.own.getD v.val 0, hav⟩ ∈ init_old := by
                    rcases Finset.mem_insert.mp hinitv with heq | hm
                    · exact absurd (congrArg Fin.val heq) hown
                    · exact hm
                  rw [hother v hown]; exact hinv.cnt_spec v hav hio (by rw [hpr_eq, ← hspr]; exact hprv)
              cnt_zero_iff := fun v hav hinitv hprv => by
                by_cases hown : F.own.getD v.val 0 = a
                · obtain ⟨a', i, hi, hv_eq⟩ := hF.node_decompose v.val v.isLt
                  have ⟨_, ho', _⟩ := hF.node_spec a' i hi
                  have : a' = af := Fin.ext (by rw [← ho', ← hv_eq, hown]); subst this
                  have ⟨h1, h2⟩ := hno_PR_a v hown
                  have hdone_i := (hdone_all i (by simp [hlen_eq, hi])).2
                  change v.val = o + i at hv_eq
                  rw [← hv_eq] at hdone_i
                  rw [hdone_i]; simp [h1, h2]
                · have hio : ⟨F.own.getD v.val 0, hav⟩ ∈ init_old := by
                    rcases Finset.mem_insert.mp hinitv with heq | hm
                    · exact absurd (congrArg Fin.val heq) hown
                    · exact hm
                  have hnot_wk : v.val ∉ res_in.1.work.toList := fun hm => by
                    obtain ⟨k, hk, hv_eq⟩ := hwk_in v.val hm; simp [hlen_eq] at hk
                    exact hown (hv_eq ▸ (hF.node_spec af k hk).2.1)
                  rw [hother v hown, hinv.cnt_zero_iff v hav hio (by rw [hpr_eq, ← hspr]; exact hprv), hq.1]
                  simp [hnot_wk]
              stage_init := fun v hv => by
                obtain ⟨hav, hmem⟩ := hinv.stage_init v hv
                exact ⟨hav, Finset.mem_insert_of_mem hmem⟩ }
        have hstep_run : (body st a).run (c1 + 1) = (ttcSettle F fuel res_in.1).run res_in.2 := by
          simp only [body, run_bind, run_rd, hwa, ↓reduceIte]; rfl
        rw [hstep_run]
        have ⟨hpr_end, P', R', _, _, hinv_end, hq_end⟩ := ttcSettle_spec hF fuel hfuel res_in.1 P R res_in.2
          hinv_mid (fun v hv h1 h2 => hq.2 v hv (by rw [hpr_eq, ← hspr]; exact h1) (by rw [hpr_eq, ← hspr]; exact h2))
        exact ⟨hpr_end.trans hspr, P', R', hinv_end, hq_end⟩
      · have hwa : inW.getD a false = false := by simpa [af, haw] using hinW_get af
        have hinit_eq : init_new = init_old := by
          ext x; simp only [init_new, init_old, Finset.mem_filter, List.length_append, List.length_singleton]
          constructor
          · rintro ⟨hxW, hxlt⟩
            refine ⟨hxW, ?_⟩
            by_cases hxa : x.val = a
            · exact absurd ((Fin.ext hxa : x = af) ▸ hxW) haw
            · omega
          · rintro ⟨hxW, hxlt⟩; exact ⟨hxW, by omega⟩
        have hstep_run : ((body st a).run (c1 + 1)).1 = st := by
          simp only [body, run_bind, run_rd, hwa, Bool.false_eq_true, ↓reduceIte, run_opn]
        rw [hstep_run]
        change st.present = inW ∧ ∃ P R, TTCInv F W init_new st P R ∧ TTCQuiescent F st P R
        rw [hinit_eq]
        exact ⟨hpr_eq, P, R, hinv, hq⟩)
  obtain ⟨hpr_fin, P, R, hinv_fin, hq_fin⟩ := hL
  have hfilt : W.filter (fun x : Fin n => x.val < (List.range n).length) = W := by ext x; simp
  rw [hfilt] at hinv_fin
  exact ⟨hpr_fin, P, R, hinv_fin, hq_fin⟩

structure TTCPathInv {n : ℕ} (H : Market (Fin n)) (F : Flat)
    (W : Finset (Fin n)) (S : TTCPath)
    (Pushed Retired : Finset (Fin F.M)) (curRound : ℕ) (round : Fin n → ℕ) : Prop where
  st_inv : TTCInv F W W S.st Pushed Retired
  st_quiesc : TTCQuiescent F S.st Pushed Retired
  onPath_sz : S.onPath.size = n
  nxt_sz : S.nxt.size = n
  ptr_le : S.ptr ≤ n
  ptr_done : ∀ k < S.ptr, S.st.present.getD k false = false
  path_lt : ∀ x ∈ S.path.toList, x < n
  path_nodup : S.path.toList.Nodup
  path_alive : ∀ x ∈ S.path.toList, S.st.present.getD x false = true
  onPath_iff : ∀ x < n, S.onPath.getD x false = decide (x ∈ S.path.toList)
  path_edges : ∀ (i : ℕ) (hi : i + 1 < S.path.toList.length),
    let a : Fin n := ⟨S.path.toList[i], path_lt _ (List.getElem_mem (by omega))⟩
    let b : Fin n := ⟨S.path.toList[i + 1], path_lt _ (List.getElem_mem hi)⟩
    S.nxt.getD a.val 0 = b.val ∧ H.Acceptable a b ∧
    ∀ u : Fin n, S.st.present.getD u.val false = true → ¬ H.lt a b u
  removed_round : ∀ a ∈ W, S.st.present.getD a.val false = false → round a < curRound
  removed_nxt : ∀ a ∈ W, S.st.present.getD a.val false = false →
    ∃ hb : S.nxt.getD a.val 0 < n,
      let b : Fin n := ⟨S.nxt.getD a.val 0, hb⟩
      b ∈ W ∧ S.st.present.getD b.val false = false ∧
      round b = round a ∧ H.Acceptable a b ∧
      ∀ u ∈ W, (S.st.present.getD u.val false = true ∨ round a ≤ round u) → ¬ H.lt a b u
  removed_inj : ∀ a1 ∈ W, ∀ a2 ∈ W,
    S.st.present.getD a1.val false = false → S.st.present.getD a2.val false = false →
    S.nxt.getD a1.val 0 = S.nxt.getD a2.val 0 → a1 = a2

def aliveCount (n : ℕ) (st : TTCSt) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => st.present.getD a.val false = true)).card

private def ttcPtrBody (n : ℕ) (present : Array Bool) (ptr : ℕ) : Prog (Option ℕ) := do
  if ptr < n then
    let pr ← rd present ptr false
    if pr then pure none else opn 1 (some (ptr + 1))
  else opn 1 none

private lemma ttcPtrLoop_spec (n fuel : ℕ) (present : Array Bool) (ptr0 c0 : ℕ)
    (hfuel : n < fuel) (hple : ptr0 ≤ n) (hpd : ∀ k < ptr0, present.getD k false = false) :
    let res := (whileF fuel ptr0 (ttcPtrBody n present)).run c0
    res.1 ≤ n ∧ (∀ k < res.1, present.getD k false = false) ∧
    (res.1 < n → present.getD res.1 false = true) :=
  whileF_ind
    (fun m1 ptr _ => ptr ≤ n ∧ (∀ k < ptr, present.getD k false = false) ∧ m1 = n - ptr)
    (fun ptr _ => ptr ≤ n ∧ (∀ k < ptr, present.getD k false = false) ∧
      (ptr < n → present.getD ptr false = true))
    (ttcPtrBody n present)
    (fun m1 ptr c_p ⟨hple', hpd', hm1⟩ => by
      by_cases hlt : ptr < n
      · by_cases hpr : present.getD ptr false = true
        · have hst : (ttcPtrBody n present ptr).run (c_p + 1) = (none, c_p + 2) := by
            simp only [ttcPtrBody, hlt, ↓reduceIte, run_bind, run_rd, hpr, run_pure]
          rw [hst]; exact ⟨hple', hpd', fun _ => hpr⟩
        · have hprf : present.getD ptr false = false := Bool.eq_false_iff.mpr hpr
          have hst : (ttcPtrBody n present ptr).run (c_p + 1) = (some (ptr + 1), c_p + 3) := by
            simp only [ttcPtrBody, hlt, ↓reduceIte, run_bind, run_rd, hprf, Bool.false_eq_true, run_opn]
          rw [hst]
          refine ⟨n - (ptr + 1), by omega, by omega, fun k hk => ?_, rfl⟩
          by_cases hkeq : k = ptr
          · subst hkeq; exact hprf
          · exact hpd' k (by omega)
      · have hst : (ttcPtrBody n present ptr).run (c_p + 1) = (none, c_p + 2) := by
          simp only [ttcPtrBody, hlt, ↓reduceIte, run_opn]
        rw [hst]; exact ⟨hple', hpd', fun h => absurd h hlt⟩)
    fuel (n - ptr0) ptr0 c0 (by omega) ⟨hple, hpd, rfl⟩

private def ttcStkBody (F : Flat) (present : Array Bool) (stk : Array ℕ) : Prog (Option (Array ℕ)) := do
  match stk.back? with
  | none => opn 1 none
  | some v => do
    let h ← rd F.gid v 0
    let pr ← rd present h false
    if pr then pure none
    else
      let (_, stk) ← pop stk
      pure (some stk)

private lemma ttcStkLoop_spec (F : Flat) (fuel : ℕ) (present : Array Bool) (stk0 : Array ℕ) (c0 : ℕ)
    (hfuel : stk0.size < fuel) (hstk0_nd : stk0.toList.Nodup) :
    let res := (whileF fuel stk0 (ttcStkBody F present)).run c0
    res.1.toList.Nodup ∧ (∀ v ∈ res.1.toList, v ∈ stk0.toList) ∧
    (∀ v ∈ stk0.toList, present.getD (F.gid.getD v 0) false = true → v ∈ res.1.toList) ∧
    (∀ v, res.1.back? = some v → present.getD (F.gid.getD v 0) false = true) ∧
    (res.1.back? = none → ∀ v ∈ stk0.toList, present.getD (F.gid.getD v 0) false = false) :=
  whileF_ind
    (fun m1 stk _ =>
      stk.toList.Nodup ∧ (∀ v ∈ stk.toList, v ∈ stk0.toList) ∧
      (∀ v ∈ stk0.toList, present.getD (F.gid.getD v 0) false = true → v ∈ stk.toList) ∧ m1 = stk.size)
    (fun stk _ =>
      stk.toList.Nodup ∧ (∀ v ∈ stk.toList, v ∈ stk0.toList) ∧
      (∀ v ∈ stk0.toList, present.getD (F.gid.getD v 0) false = true → v ∈ stk.toList) ∧
      (∀ v, stk.back? = some v → present.getD (F.gid.getD v 0) false = true) ∧
      (stk.back? = none → ∀ v ∈ stk0.toList, present.getD (F.gid.getD v 0) false = false))
    (ttcStkBody F present)
    (fun m1 stk c_s ⟨hnd, hsub, hkeep, hm1⟩ => by
      cases hb : stk.back? with
      | none =>
        have hst : (ttcStkBody F present stk).run (c_s + 1) = (none, c_s + 2) := by
          simp only [ttcStkBody, hb, run_opn]
        rw [hst]
        have hempty := (back?_none_iff stk).mp hb
        refine ⟨hnd, hsub, hkeep, (fun _ h => nomatch h), fun _ v hv => ?_⟩
        by_contra h
        have hmem := hkeep v hv (Bool.eq_true_of_not_eq_false h)
        rw [hempty] at hmem; cases hmem
      | some v =>
        by_cases hpr : present.getD (F.gid.getD v 0) false = true
        · have hst : (ttcStkBody F present stk).run (c_s + 1) = (none, c_s + 3) := by
            simp only [ttcStkBody, hb, run_bind, run_rd, hpr, ↓reduceIte, run_pure]
          rw [hst]
          exact ⟨hnd, hsub, hkeep, fun _ heq => (Option.some.inj heq) ▸ hpr,
            (fun h => nomatch h)⟩
        · have hprf : present.getD (F.gid.getD v 0) false = false := Bool.eq_false_iff.mpr hpr
          have hst : (ttcStkBody F present stk).run (c_s + 1) = (some stk.pop, c_s + 4) := by
            simp only [ttcStkBody, hb, run_bind, run_rd, hprf, Bool.false_eq_true, ↓reduceIte, run_pop, run_pure]
          rw [hst]
          have hlst := back?_some_toList stk v hb
          have hsz_pop : stk.pop.size < stk.size := by
            have := congrArg List.length hlst
            simp only [Array.length_toList, List.length_append, List.length_singleton] at this; omega
          refine ⟨stk.pop.size, by omega, ?_, ?_, ?_, rfl⟩
          · rw [hlst, List.nodup_append] at hnd; exact hnd.1
          · intro x hx; exact hsub x (by rw [hlst]; exact List.mem_append_left _ hx)
          · intro x hx hxpr
            have hxm := hkeep x hx hxpr
            rw [hlst, List.mem_append, List.mem_singleton] at hxm
            rcases hxm with hxm | rfl
            · exact hxm
            · rw [hprf] at hxpr; cases hxpr)
    fuel stk0.size stk0 c0 hfuel ⟨hstk0_nd, fun _ h => h, fun _ h _ => h, rfl⟩

private def ttcPopBody (F : Flat) (fuel next : ℕ)
    (s : Array ℕ × Array Bool × TTCSt × Bool) : Prog (Option (Array ℕ × Array Bool × TTCSt × Bool)) := do
  if s.2.2.2 then pure none
  else
    let (top, path) ← pop s.1
    match top with
    | none => pure none
    | some x => do
      let onPath ← wr s.2.1 x false
      let st ← ttcRemove F fuel s.2.2.1 x
      pure (some (path, onPath, st, x = next))

private lemma ttcPopLoop_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (W : Finset (Fin n)) (fuel next c0 : ℕ)
    (hfuel_M : F.M < fuel)
    (path0 : Array ℕ) (onPath0 : Array Bool) (st0 : TTCSt) (P0 R0 : Finset (Fin F.M))
    (hfuel_p : path0.size + 1 < fuel)
    (hpath_lt : ∀ x ∈ path0.toList, x < n)
    (hpath_nd : path0.toList.Nodup)
    (hpath_al : ∀ x ∈ path0.toList, st0.present.getD x false = true)
    (hnext_in : next ∈ path0.toList)
    (hon_sz : onPath0.size = n)
    (hon_iff : ∀ x < n, onPath0.getD x false = decide (x ∈ path0.toList))
    (hinv0 : TTCInv F W W st0 P0 R0)
    (hq0 : TTCQuiescent F st0 P0 R0) :
    let res := (whileF fuel (path0, onPath0, st0, false) (ttcPopBody F fuel next)).run c0
    ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
      path0.toList = res.1.1.toList ++ rem ∧ res.1.2.2.2 = true ∧ next ∈ rem ∧
      (match rem with | [] => False | y :: _ => y = next) ∧ res.1.2.1.size = n ∧
      (∀ x < n, res.1.2.1.getD x false = decide (x ∈ res.1.1.toList)) ∧
      TTCInv F W W res.1.2.2.1 P' R' ∧ TTCQuiescent F res.1.2.2.1 P' R' ∧
      (∀ x < n, res.1.2.2.1.present.getD x false = if x ∈ rem then false else st0.present.getD x false) := by
  let P_pop : ℕ → (Array ℕ × Array Bool × TTCSt × Bool) → ℕ → Prop :=
    fun m2 (path, onPath, st, done) _ =>
      ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
        path0.toList = path.toList ++ rem ∧ (done = true ↔ next ∈ rem) ∧
        (done = true → match rem with | [] => False | y :: _ => y = next) ∧
        (done = false → next ∈ path.toList) ∧ onPath.size = n ∧
        (∀ x < n, onPath.getD x false = decide (x ∈ path.toList)) ∧
        TTCInv F W W st P' R' ∧ TTCQuiescent F st P' R' ∧
        (∀ x < n, st.present.getD x false = if x ∈ rem then false else st0.present.getD x false) ∧
        m2 = path.size + if done then 0 else 1
  let Q_pop : (Array ℕ × Array Bool × TTCSt × Bool) → ℕ → Prop :=
    fun (path, onPath, st, done) _ =>
      ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
        path0.toList = path.toList ++ rem ∧ done = true ∧ next ∈ rem ∧
        (match rem with | [] => False | y :: _ => y = next) ∧ onPath.size = n ∧
        (∀ x < n, onPath.getD x false = decide (x ∈ path.toList)) ∧
        TTCInv F W W st P' R' ∧ TTCQuiescent F st P' R' ∧
        (∀ x < n, st.present.getD x false = if x ∈ rem then false else st0.present.getD x false)
  exact whileF_ind P_pop Q_pop (ttcPopBody F fuel next)
    (fun m2 (path, onPath, st, done) c_p
      ⟨rem, P', R', hsplit, hdone_iff, hhead_next, hnotdone, hon_sz', hon_iff', hinv', hq', hpr_diff, hm2⟩ => by
      by_cases hdn : done = true
      · subst hdn
        have hst : (ttcPopBody F fuel next (path, onPath, st, true)).run (c_p + 1) = (none, c_p + 1) := by
          simp only [ttcPopBody, ↓reduceIte, run_pure]
        rw [hst]; exact ⟨rem, P', R', hsplit, rfl, hdone_iff.mp rfl, hhead_next rfl,
          hon_sz', hon_iff', hinv', hq', hpr_diff⟩
      · have hdnf : done = false := Bool.eq_false_iff.mpr hdn; subst hdnf
        have hnext_in_p : next ∈ path.toList := hnotdone rfl
        cases hpb : path.back? with
        | none => rw [(back?_none_iff path).mp hpb] at hnext_in_p; cases hnext_in_p
        | some x =>
          have hplist := back?_some_toList path x hpb
          have hx_in_S : x ∈ path0.toList := by rw [hsplit, hplist]; simp
          have hx_lt : x < n := hpath_lt x hx_in_S
          have hx_not_rem : x ∉ rem := by
            have hnd := hpath_nd; rw [hsplit, hplist, List.append_assoc, List.nodup_append] at hnd
            exact (List.nodup_cons.mp hnd.2.1).1
          have hx_not_pop : x ∉ path.pop.toList := by
            have hnd := hpath_nd; rw [hsplit, hplist, List.nodup_append] at hnd
            intro h; exact (List.nodup_append.mp hnd.1).2.2 x h x (List.mem_cons_self ..) rfl
          have hx_pr : st.present.getD x false = true := by
            rw [hpr_diff x hx_lt, if_neg hx_not_rem]; exact hpath_al x hx_in_S
          have ⟨hpr_rem, P'', R'', _, _, hinv'', hq''⟩ :=
            ttcRemove_spec hF fuel hfuel_M st P' R' ⟨x, hx_lt⟩ (c_p + 3) hinv' hq' hx_pr
          cases hrem_eq : (ttcRemove F fuel st x).run (c_p + 3) with
          | mk st_rem c_rem =>
            rw [hrem_eq] at hpr_rem hinv'' hq''
            have hstep_pop : (ttcPopBody F fuel next (path, onPath, st, false)).run (c_p + 1) =
                (some (path.pop, onPath.setIfInBounds x false, st_rem, decide (x = next)), c_rem) := by
              simp only [ttcPopBody, Bool.false_eq_true, ↓reduceIte, run_bind, run_pop, hpb, run_wr, hrem_eq, run_pure]
            rw [hstep_pop]
            have hsz_pop : path.pop.size + 1 = path.size := by
              have := congrArg List.length hplist
              simp only [Array.length_toList, List.length_append, List.length_singleton] at this; omega
            refine ⟨path.pop.size + if decide (x = next) then 0 else 1,
              by by_cases hxn : x = next <;> simp [hxn, hm2] <;> omega,
              x :: rem, P'', R'', by rw [hsplit, hplist]; simp [List.append_assoc],
              ?_, fun hd => of_decide_eq_true hd, ?_, by simp [hon_sz'], ?_, hinv'', hq'', ?_, rfl⟩
            · by_cases hxn : x = next
              · subst hxn; simp
              · have : next ∉ rem := fun hm => by have := hdone_iff.mpr hm; cases this
                simp [hxn, Ne.symm hxn, this]
            · intro hd
              have hxn : x ≠ next := of_decide_eq_false hd
              rw [hplist, List.mem_append, List.mem_singleton] at hnext_in_p
              rcases hnext_in_p with h | h
              · exact h
              · exact absurd h.symm hxn
            · intro y hy; rw [getD_setIfInBounds]
              by_cases hyx : y = x
              · rw [hyx]; simp only [hon_sz', hx_lt, and_self, ↓reduceIte]; exact (decide_eq_false hx_not_pop).symm
              · simp only [hyx, false_and, ↓reduceIte, hon_iff' y hy, hplist, List.mem_append, List.mem_singleton, or_false]
            · intro y hy; rw [hpr_rem, getD_setIfInBounds]
              by_cases hyx : y = x
              · rw [hyx]; simp only [hinv'.present_sz, hx_lt, and_self, ↓reduceIte, List.mem_cons, true_or]
              · simp only [hyx, false_and, ↓reduceIte, List.mem_cons, false_or]; exact hpr_diff y hy)
    fuel (path0.size + 1) (path0, onPath0, st0, false) c0 hfuel_p
    (⟨[], P0, R0, by simp, by simp, (fun h => Bool.noConfusion h), fun _ => hnext_in,
      hon_sz, hon_iff, hinv0, hq0, fun _ _ => rfl, rfl⟩)

private def ttcOuterBody (n : ℕ) (F : Flat) (fuel : ℕ) (S : TTCPath) : Prog (Option TTCPath) := do
  match S.path.back? with
  | none => do
    let ptr ← whileF fuel S.ptr (ttcPtrBody n S.st.present)
    if ptr < n then
      let path ← push S.path ptr
      let onPath ← wr S.onPath ptr true
      pure (some { S with path := path, onPath := onPath, ptr := ptr })
    else pure none
  | some cur => do
    tick 1
    let stk0 ← rd S.st.Ust cur #[]
    let stk ← whileF fuel stk0 (ttcStkBody F S.st.present)
    let Ust ← wr S.st.Ust cur stk
    let S := { S with st := { S.st with Ust := Ust } }
    match stk.back? with
    | none => pure none
    | some v => do
      let next ← rd F.gid v 0
      let nxt ← wr S.nxt cur next
      let onp ← rd S.onPath next false
      if onp then
        let (path, onPath, st, _) ← whileF fuel (S.path, S.onPath, S.st, false) (ttcPopBody F fuel next)
        pure (some { S with path := path, onPath := onPath, st := st, nxt := nxt })
      else
        let path ← push S.path next
        let onPath ← wr S.onPath next true
        pure (some { S with path := path, onPath := onPath, nxt := nxt })

lemma ttcCore_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (W : Finset (Fin n))
    (inW : Array Bool) (hinW_sz : inW.size = n)
    (hinW_get : ∀ a : Fin n, inW.getD a.val false = decide (a ∈ W)) (c : ℕ) :
    let nxt := ((ttcCore n F (fuelOf I) inW).run c).1
    ∃ XW : Equiv.Perm (W : Set (Fin n)),
      (∀ a : (W : Set (Fin n)), nxt.getD a.1.val 0 = (XW a).1.val) ∧
      (H.restrict (W : Set (Fin n))).IsCore XW := by
  have hM_le : F.M ≤ I.size := hF.M_le_size
  have hfuel_M : F.M < fuelOf I := by simp only [fuelOf]; omega
  let c1 := c + F.M + n + n
  have hinit := ttcCore_init_spec hF W (fuelOf I) hfuel_M inW hinW_sz hinW_get c1
  set initRes := (forL (List.range n)
    { present := inW, cnt := Array.replicate F.M 0, Ust := Array.replicate n #[],
      occ := Array.replicate n #[], work := #[] } fun st a => do
      let w ← rd inW a false
      if w then
        let o ← rd F.off a 0
        let o' ← rd F.off (a + 1) 0
        let st ← forL (List.range (o' - o)) st fun st i => do
          let outs ← rd F.upF (o + i) #[]
          let k ← lengthP outs.toList
          let cnt ← wr st.cnt (o + i) k
          if k = 0 then
            let work ← push st.work (o + i)
            pure { st with cnt := cnt, work := work }
          else opn 1 { st with cnt := cnt }
        ttcSettle F (fuelOf I) st
      else opn 1 st).run c1
  let c2 := initRes.2 + n + n
  obtain ⟨hpr_init, P0, R0, hinv0, hq0⟩ := hinit
  let S0 : TTCPath :=
    { st := initRes.1, path := #[], onPath := Array.replicate n false, nxt := Array.replicate n 0, ptr := 0 }
  have hpath_le_alive : ∀ S : TTCPath,
      (∀ x ∈ S.path.toList, x < n) → S.path.toList.Nodup →
      (∀ x ∈ S.path.toList, S.st.present.getD x false = true) → S.path.size ≤ aliveCount n S.st := by
    intro S hlt hnd hal
    let fp : Finset (Fin n) := (S.path.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hlt).toFinset
    have hsub : fp ⊆ Finset.univ.filter (fun a : Fin n => S.st.present.getD a.val false = true) := by
      intro a ha; simp only [fp, List.mem_toFinset, List.mem_pmap] at ha
      obtain ⟨x, hx, hxa⟩ := ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa ▸ hal x hx⟩
    have hcard : fp.card = S.path.size := by
      have hndp : (S.path.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hlt).Nodup :=
        List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hnd
      rw [List.toFinset_card_of_nodup hndp, List.length_pmap, Array.length_toList]
    exact hcard ▸ Finset.card_le_card hsub
  let P_out : ℕ → TTCPath → ℕ → Prop := fun m S _ =>
    ∃ P R curRound round, TTCPathInv H F W S P R curRound round ∧ m = 2 * aliveCount n S.st - S.path.size
  let Q_out : TTCPath → ℕ → Prop := fun S _ =>
    (∀ a : Fin n, S.st.present.getD a.val false = false) ∧
    ∃ P R curRound round, TTCPathInv H F W S P R curRound round
  have hOuter := whileF_ind P_out Q_out (ttcOuterBody n F (fuelOf I))
    (fun m S c_it ⟨P, R, curRound, round, hpi, hm⟩ => by
      have hpa_le := hpath_le_alive S hpi.path_lt hpi.path_nodup hpi.path_alive
      cases hback : S.path.back? with
      | none =>
        have hpath_empty : S.path.toList = [] := (back?_none_iff S.path).mp hback
        have hptr := ttcPtrLoop_spec n (fuelOf I) S.st.present S.ptr (c_it + 1)
          (by simp only [fuelOf]; omega) hpi.ptr_le hpi.ptr_done
        obtain ⟨ptr1, c_ptr, hptr_eq⟩ : ∃ a b,
            (whileF (fuelOf I) S.ptr (ttcPtrBody n S.st.present)).run (c_it + 1) = (a, b) := ⟨_, _, rfl⟩
        rw [hptr_eq] at hptr; dsimp only at hptr
        obtain ⟨hptr_le, hptr_done, hptr_hit⟩ := hptr
        by_cases hlt : ptr1 < n
        · have hpr_ptr : S.st.present.getD ptr1 false = true := hptr_hit hlt
          have hstep : (ttcOuterBody n F (fuelOf I) S).run (c_it + 1) =
              (some { S with path := S.path.push ptr1,
                             onPath := S.onPath.setIfInBounds ptr1 true, ptr := ptr1 },
               c_ptr + 2) := by
            simp only [ttcOuterBody, hback, run_bind, hptr_eq, hlt, ↓reduceIte, run_push, run_wr, run_pure]
          rw [hstep]
          have hal_pos : 0 < aliveCount n S.st :=
            Finset.card_pos.mpr ⟨⟨ptr1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr_ptr⟩⟩
          have hsz0 : S.path.size = 0 := by rw [← Array.length_toList, hpath_empty]; rfl
          refine ⟨2 * aliveCount n S.st - (S.path.push ptr1).size, by simp [hsz0]; omega,
            P, R, curRound, round, ?_, rfl⟩
          exact
            { st_inv := hpi.st_inv, st_quiesc := hpi.st_quiesc,
              onPath_sz := by simp [hpi.onPath_sz], nxt_sz := hpi.nxt_sz,
              ptr_le := hptr_le, ptr_done := hptr_done,
              path_lt := fun x hx => by rw [Array.toList_push, hpath_empty] at hx; simp at hx; omega
              path_nodup := by rw [Array.toList_push, hpath_empty]; simp
              path_alive := fun x hx => by rw [Array.toList_push, hpath_empty] at hx; simp at hx; rw [hx]; exact hpr_ptr
              onPath_iff := fun x hx => by
                rw [getD_setIfInBounds, Array.toList_push, hpath_empty]
                simp [hpi.onPath_sz, hlt, hpi.onPath_iff x hx, hpath_empty]
              path_edges := fun i hi => by rw [Array.toList_push, hpath_empty] at hi; simp at hi
              removed_round := hpi.removed_round, removed_nxt := hpi.removed_nxt, removed_inj := hpi.removed_inj }
        · have hstep : (ttcOuterBody n F (fuelOf I) S).run (c_it + 1) = (none, c_ptr) := by
            simp only [ttcOuterBody, hback, run_bind, hptr_eq, hlt, ↓reduceIte, run_pure]
          rw [hstep]
          have hptr_n : ptr1 = n := by omega
          exact ⟨fun a => hptr_done a.val (hptr_n ▸ a.isLt), P, R, curRound, round, hpi⟩
      | some cur =>
        have hpath_list := back?_some_toList S.path cur hback
        have hcur_mem : cur ∈ S.path.toList := by rw [hpath_list]; simp
        have hcur_lt : cur < n := hpi.path_lt cur hcur_mem
        have hcur_al : S.st.present.getD cur false = true := hpi.path_alive cur hcur_mem
        let curf : Fin n := ⟨cur, hcur_lt⟩
        have hcur_W : curf ∈ W := hpi.st_inv.alive_sub_W curf hcur_al
        let stk0 := S.st.Ust.getD cur #[]
        have hstk0_nd : stk0.toList.Nodup := hpi.st_inv.Ust_nodup cur hcur_lt
        have hstk0_sz : stk0.size ≤ F.M := by
          have hsub : (stk0.toList.pmap (fun v hv => (⟨v, hv⟩ : Fin F.M))
              (fun v hv => (hpi.st_inv.Ust_spec cur hcur_lt v hv).1)).toFinset ⊆ Finset.univ := Finset.subset_univ _
          have hndp : (stk0.toList.pmap (fun v hv => (⟨v, hv⟩ : Fin F.M))
              (fun v hv => (hpi.st_inv.Ust_spec cur hcur_lt v hv).1)).Nodup :=
            List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hstk0_nd
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hndp, List.length_pmap, Array.length_toList] at hcard; simpa using hcard
        have hstk := ttcStkLoop_spec F (fuelOf I) S.st.present stk0 (c_it + 3) (by omega) hstk0_nd
        obtain ⟨stk1, c_stk, hstk_eq⟩ : ∃ a b,
            (whileF (fuelOf I) stk0 (ttcStkBody F S.st.present)).run (c_it + 3) = (a, b) := ⟨_, _, rfl⟩
        rw [hstk_eq] at hstk; dsimp only at hstk
        obtain ⟨hstk_nd, hstk_sub, hstk_keep, hstk_top_pr, hstk_none⟩ := hstk
        let st_u : TTCSt := { S.st with Ust := S.st.Ust.setIfInBounds cur stk1 }
        have hinv_u : TTCInv F W W st_u P R :=
          { present_sz := hpi.st_inv.present_sz, cnt_sz := hpi.st_inv.cnt_sz,
            Ust_sz := by simp [st_u, hpi.st_inv.Ust_sz], occ_sz := hpi.st_inv.occ_sz,
            alive_sub_W := hpi.st_inv.alive_sub_W, work_lt := hpi.st_inv.work_lt,
            work_nodup := hpi.st_inv.work_nodup, work_disj := hpi.st_inv.work_disj,
            Ust_nodup := fun a ha => by
              simp only [st_u, getD_setIfInBounds]
              by_cases heq : a = cur
              · rw [heq]; simp only [hpi.st_inv.Ust_sz, hcur_lt, and_self, ↓reduceIte]; exact hstk_nd
              · simp only [heq, false_and, ↓reduceIte]; exact hpi.st_inv.Ust_nodup a ha
            Ust_spec := fun a ha v hv => by
              simp only [st_u, getD_setIfInBounds] at hv
              by_cases heq : a = cur
              · rw [heq] at hv ⊢; simp only [hpi.st_inv.Ust_sz, hcur_lt, and_self, ↓reduceIte] at hv
                exact hpi.st_inv.Ust_spec cur hcur_lt v (hstk_sub v hv)
              · simp only [heq, false_and, ↓reduceIte] at hv; exact hpi.st_inv.Ust_spec a ha v hv
            occ_nodup := hpi.st_inv.occ_nodup, occ_spec := hpi.st_inv.occ_spec,
            pushed_in_Ust := fun v hv hpo hpg => by
              simp only [st_u, getD_setIfInBounds]
              by_cases heq : F.own.getD v.val 0 = cur
              · simp only [heq, true_and, hpi.st_inv.Ust_sz, hcur_lt, ↓reduceIte]
                have h0 := hpi.st_inv.pushed_in_Ust v hv hpo hpg; rw [heq] at h0; exact hstk_keep v.val h0 hpg
              · simp only [heq, false_and, ↓reduceIte]; exact hpi.st_inv.pushed_in_Ust v hv hpo hpg
            retired_not_present := hpi.st_inv.retired_not_present,
            cnt_spec := hpi.st_inv.cnt_spec, cnt_zero_iff := hpi.st_inv.cnt_zero_iff, stage_init := hpi.st_inv.stage_init }
        have hq_u : TTCQuiescent F st_u P R := hpi.st_quiesc
        have ⟨hUmax, v0, hv0_mem, hv0_pr⟩ :=
          quiescent_Ust_maximal hI hF S.st P R hpi.st_inv hpi.st_quiesc curf hcur_W hcur_al
        cases hstk_b : stk1.back? with
        | none =>
          have hcontra := hstk_none hstk_b v0 hv0_mem; rw [hv0_pr] at hcontra; cases hcontra
        | some v =>
          have hv_mem0 : v ∈ stk0.toList := hstk_sub v (by rw [back?_some_toList stk1 v hstk_b]; simp)
          have hv_pr : S.st.present.getD (F.gid.getD v 0) false = true := hstk_top_pr v hstk_b
          obtain ⟨hv_lt, hcur_acc, hcur_max⟩ := hUmax v hv_mem0 hv_pr
          set next := F.gid.getD v 0
          have hnext_lt : next < n := hF.gid_lt hv_lt
          let nxt1 := S.nxt.setIfInBounds cur next
          have hnxt1_sz : nxt1.size = n := by simp [nxt1, hpi.nxt_sz]
          have hnxt1_get : ∀ x, nxt1.getD x 0 = if x = cur then next else S.nxt.getD x 0 := fun x => by
            simp only [nxt1, getD_setIfInBounds, hpi.nxt_sz, hcur_lt, and_true]
          by_cases honp : S.onPath.getD next false = true
          · have hnext_in_path : next ∈ S.path.toList := by
              have := hpi.onPath_iff next hnext_lt; rw [honp] at this; simpa using this.symm
            have hpop := ttcPopLoop_spec hF W (fuelOf I) next (c_stk + 4) hfuel_M
              S.path S.onPath st_u P R
              (by
                have hal : aliveCount n S.st ≤ n := by
                  calc aliveCount n S.st ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset ..)
                    _ = n := by simp
                simp only [fuelOf]; omega)
              hpi.path_lt hpi.path_nodup hpi.path_alive hnext_in_path
              hpi.onPath_sz hpi.onPath_iff hinv_u hq_u
            obtain ⟨pop1, c_pop, hpop_eq⟩ : ∃ a b,
                (whileF (fuelOf I) (S.path, S.onPath, st_u, false) (ttcPopBody F (fuelOf I) next)).run (c_stk + 4) = (a, b) := ⟨_, _, rfl⟩
            rw [hpop_eq] at hpop; dsimp only at hpop
            set path_f := pop1.1; set onPath_f := pop1.2.1; set st_f := pop1.2.2.1
            obtain ⟨rem, P', R', hsplit, _, hnext_rem, hhead_next, hon_sz_f, hon_iff_f, hinv_f, hq_f, hpr_diff_f⟩ := hpop
            change ∀ x < n, st_f.present.getD x false = if x ∈ rem then false else S.st.present.getD x false at hpr_diff_f
            have hstep : (ttcOuterBody n F (fuelOf I) S).run (c_it + 1) =
                (some { S with path := path_f, onPath := onPath_f, st := st_f, nxt := nxt1 }, c_pop) := by
              have hc3 : c_it + 1 + 1 + 1 = c_it + 3 := by omega
              have hc4 : c_stk + 1 + 1 + 1 + 1 = c_stk + 4 := by omega
              simp only [stk0] at hstk_eq
              simp only [st_u, next] at hpop_eq
              simp only [ttcOuterBody, hback, run_bind, run_tick, run_rd, hc3, hstk_eq, run_wr,
                hstk_b, honp, ↓reduceIte, hc4, hpop_eq, run_pure, st_u, nxt1, path_f, onPath_f, st_f, next]
            rw [hstep]
            have hrem_ne : rem ≠ [] := fun h => by rw [h] at hnext_rem; cases hnext_rem
            have hrem_pos : 0 < rem.length := List.length_pos_of_ne_nil hrem_ne
            have hrem_nd : rem.Nodup := (List.nodup_append.mp (hsplit ▸ hpi.path_nodup)).2.1
            have hpf_nd : path_f.toList.Nodup := (List.nodup_append.mp (hsplit ▸ hpi.path_nodup)).1
            have hdisj_pr : ∀ x ∈ path_f.toList, x ∉ rem := fun x hx hxr =>
              (List.nodup_append.mp (hsplit ▸ hpi.path_nodup)).2.2 x hx x hxr rfl
            have hrem_in_S : ∀ x ∈ rem, x ∈ S.path.toList := fun x hx => by rw [hsplit]; simp [hx]
            have hpf_in_S : ∀ x ∈ path_f.toList, x ∈ S.path.toList := fun x hx => by rw [hsplit]; simp [hx]
            have hlast_S : S.path.toList[S.path.toList.length - 1]'(by rw [hpath_list]; simp) = cur := by
              simp only [hpath_list, List.length_append, List.length_singleton, Nat.add_sub_cancel,
                List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            have hcur_in_rem : cur ∈ rem := by
              have hlen_eq : S.path.toList.length = path_f.toList.length + rem.length := by rw [hsplit, List.length_append]
              have hlast_rem : S.path.toList[S.path.toList.length - 1]'(by rw [hpath_list]; simp) = rem[rem.length - 1] := by
                have h1 : (path_f.toList ++ rem)[S.path.toList.length - 1]'(by rw [← hsplit, hpath_list]; simp) = rem[rem.length - 1] := by
                  rw [List.getElem_append_right (by omega)]; congr 1; omega
                simpa only [← hsplit] using h1
              rw [← hlast_S, hlast_rem]; exact List.getElem_mem (by omega)
            have hrem_head : rem[0] = next :=
              match rem, hrem_pos, hhead_next with
              | _ :: _, _, h => h
            have halive_eq : aliveCount n st_f + rem.length = aliveCount n S.st := by
              let A_old := Finset.univ.filter (fun a : Fin n => S.st.present.getD a.val false = true)
              let A_new := Finset.univ.filter (fun a : Fin n => st_f.present.getD a.val false = true)
              let R_fin := (rem.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) (fun x hx => hpi.path_lt x (hrem_in_S x hx))).toFinset
              have hR_card : R_fin.card = rem.length := by
                have hndp : (rem.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) (fun x hx => hpi.path_lt x (hrem_in_S x hx))).Nodup :=
                  List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hrem_nd
                rw [List.toFinset_card_of_nodup hndp, List.length_pmap]
              have hR_mem : ∀ a : Fin n, a ∈ R_fin ↔ a.val ∈ rem := fun a => by
                simp only [R_fin, List.mem_toFinset, List.mem_pmap]
                exact ⟨fun ⟨_, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨a.val, ha, rfl⟩⟩
              have hunion : A_new ∪ R_fin = A_old := by
                ext a; simp only [A_new, A_old, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and, hR_mem, hpr_diff_f a.val a.isLt]
                by_cases harem : a.val ∈ rem
                · simp [harem, hpi.path_alive a.val (hrem_in_S a.val harem)]
                · simp [harem]
              have hdisj : Disjoint A_new R_fin := Finset.disjoint_left.mpr fun a haN haR => by
                simp only [A_new, Finset.mem_filter, Finset.mem_univ, true_and, hpr_diff_f a.val a.isLt] at haN
                rw [hR_mem] at haR; simp [haR] at haN
              have hc := Finset.card_union_of_disjoint hdisj
              rw [hunion, hR_card] at hc; exact hc.symm
            have hpath_sz_eq : path_f.size + rem.length = S.path.size := by
              have := congrArg List.length hsplit; simp at this; omega
            let round' : Fin n → ℕ := fun a => if a.val ∈ rem then curRound else round a
            refine ⟨2 * aliveCount n st_f - path_f.size, by omega, P', R', curRound + 1, round', ?_, rfl⟩
            have hcur_last : ∀ (k : ℕ) (hk : k < S.path.toList.length),
                S.path.toList[k] = cur ↔ k + 1 = S.path.toList.length := fun k hk =>
              ⟨fun h => by have := (List.Nodup.getElem_inj_iff hpi.path_nodup).mp (h.trans hlast_S.symm); omega,
               fun h => by rw [← hlast_S]; congr 1; omega⟩
            have hrem_step : ∀ (a : Fin n), a.val ∈ rem →
                ∃ hb : nxt1.getD a.val 0 < n,
                  let b : Fin n := ⟨nxt1.getD a.val 0, hb⟩
                  b.val ∈ rem ∧ H.Acceptable a b ∧
                  ∀ u : Fin n, S.st.present.getD u.val false = true → ¬ H.lt a b u := by
              intro a ha_rem
              obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha_rem
              let k := path_f.toList.length + j
              have hk_lt : k < S.path.toList.length := by rw [hsplit, List.length_append]; omega
              have hka : S.path.toList[k] = a.val := by
                conv_lhs => simp only [hsplit]
                rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa [k] using hja
              by_cases hlast : k + 1 = S.path.toList.length
              · have ha_cur : a.val = cur := hka.symm.trans ((hcur_last k hk_lt).mpr hlast)
                have ha_eq : a = curf := Fin.ext ha_cur
                rw [hnxt1_get, if_pos ha_cur]
                exact ⟨hnext_lt, hnext_rem, ha_eq ▸ hcur_acc, ha_eq ▸ hcur_max⟩
              · have hk1_lt : k + 1 < S.path.toList.length := by omega
                have ha_ne_cur : a.val ≠ cur := fun h => hlast ((hcur_last k hk_lt).mp (hka.trans h))
                have hedge := hpi.path_edges k hk1_lt
                have hnext_val : S.path.toList[k + 1] ∈ rem := by
                  have h1 : S.path.toList[k + 1] = rem[j + 1]'(by
                      have := congrArg List.length hsplit; simp [k] at this hk1_lt ⊢; omega) := by
                    conv_lhs => simp only [hsplit]
                    rw [List.getElem_append_right (by omega : path_f.toList.length ≤ k + 1)]; congr 1; omega
                  rw [h1]; exact List.getElem_mem _
                have hnxt_eq : nxt1.getD a.val 0 = S.path.toList[k + 1] := by
                  rw [hnxt1_get, if_neg ha_ne_cur, ← hka]; exact hedge.1
                have hblt : nxt1.getD a.val 0 < n := hnxt_eq ▸ hpi.path_lt _ (List.getElem_mem hk1_lt)
                have h1 : a = ⟨S.path.toList[k], hpi.path_lt _ (List.getElem_mem hk_lt)⟩ := Fin.ext hka.symm
                have h2 : (⟨nxt1.getD a.val 0, hblt⟩ : Fin n) = ⟨S.path.toList[k + 1], hpi.path_lt _ (List.getElem_mem hk1_lt)⟩ := Fin.ext hnxt_eq
                refine ⟨hblt, by dsimp only; rw [hnxt_eq]; exact hnext_val, ?_, fun u hu => ?_⟩
                · rw [h2, h1]; exact hedge.2.1
                · rw [h2, h1]; exact hedge.2.2 u hu
            exact
              { st_inv := hinv_f, st_quiesc := hq_f, onPath_sz := hon_sz_f, nxt_sz := hnxt1_sz,
                ptr_le := hpi.ptr_le,
                ptr_done := fun k hk => by
                  dsimp only at hk
                  have hkn : k < n := lt_of_lt_of_le hk hpi.ptr_le
                  rw [hpr_diff_f k hkn]; split_ifs
                  · rfl
                  · exact hpi.ptr_done k hk
                path_lt := fun x hx => hpi.path_lt x (hpf_in_S x hx), path_nodup := hpf_nd,
                path_alive := fun x hx => by
                  rw [hpr_diff_f x (hpi.path_lt x (hpf_in_S x hx)), if_neg (hdisj_pr x hx)]
                  exact hpi.path_alive x (hpf_in_S x hx)
                onPath_iff := hon_iff_f,
                path_edges := fun i hi => by
                  dsimp only at hi
                  have hi_S : i + 1 < S.path.toList.length := by rw [hsplit, List.length_append]; omega
                  have ha_eq : path_f.toList[i] = S.path.toList[i] := by
                    conv_rhs => simp only [hsplit]; rw [List.getElem_append_left (by omega : i < path_f.toList.length)]
                  have hb_eq : path_f.toList[i + 1] = S.path.toList[i + 1] := by
                    conv_rhs => simp only [hsplit]; rw [List.getElem_append_left hi]
                  have ha_ne_cur : path_f.toList[i] ≠ cur := fun h => hdisj_pr _ (List.getElem_mem (by omega)) (h ▸ hcur_in_rem)
                  have hedge := hpi.path_edges i hi_S
                  have h1 : (⟨path_f.toList[i], hpi.path_lt _ (hpf_in_S _ (List.getElem_mem (by omega)))⟩ : Fin n) =
                      ⟨S.path.toList[i], hpi.path_lt _ (List.getElem_mem (by omega))⟩ := Fin.ext ha_eq
                  have h2 : (⟨path_f.toList[i + 1], hpi.path_lt _ (hpf_in_S _ (List.getElem_mem hi))⟩ : Fin n) =
                      ⟨S.path.toList[i + 1], hpi.path_lt _ (List.getElem_mem hi_S)⟩ := Fin.ext hb_eq
                  refine ⟨by dsimp only; rw [hnxt1_get, if_neg ha_ne_cur, ha_eq, hb_eq]; exact hedge.1,
                    by dsimp only; rw [h1, h2]; exact hedge.2.1, fun u hu => ?_⟩
                  have hu_S : S.st.present.getD u.val false = true := by
                    rw [hpr_diff_f u.val u.isLt] at hu
                    by_cases h : u.val ∈ rem
                    · rw [if_pos h] at hu; exact absurd hu Bool.false_ne_true
                    · rw [if_neg h] at hu; exact hu
                  dsimp only; rw [h1, h2]; exact hedge.2.2 u hu_S
                removed_round := fun a ha hpr => by
                  simp only [round']; by_cases harem : a.val ∈ rem
                  · simp [harem]
                  · simp only [harem, ↓reduceIte]; rw [hpr_diff_f a.val a.isLt, if_neg harem] at hpr
                    have := hpi.removed_round a ha hpr; omega
                removed_nxt := fun a ha hpr => by
                  by_cases harem : a.val ∈ rem
                  · obtain ⟨hb, hb_rem, hacc, hmax⟩ := hrem_step a harem
                    let b : Fin n := ⟨nxt1.getD a.val 0, hb⟩
                    have hb_W : b ∈ W := hpi.st_inv.alive_sub_W b (hpi.path_alive b.val (hrem_in_S b.val hb_rem))
                    refine ⟨hb, hb_W, by rw [hpr_diff_f b.val b.isLt, if_pos hb_rem],
                      by simp only [round', harem, ↓reduceIte]; exact if_pos hb_rem, hacc, fun u hu hcond => hmax u ?_⟩
                    rcases hcond with h1 | h2
                    · rw [hpr_diff_f u.val u.isLt] at h1
                      by_cases h : u.val ∈ rem
                      · rw [if_pos h] at h1; exact absurd h1 Bool.false_ne_true
                      · rw [if_neg h] at h1; exact h1
                    · by_cases hurem : u.val ∈ rem
                      · exact hpi.path_alive u.val (hrem_in_S u.val hurem)
                      · simp only [round', harem, hurem, ↓reduceIte] at h2
                        by_contra hnot
                        have := hpi.removed_round u hu (Bool.eq_false_iff.mpr hnot); omega
                  · rw [hpr_diff_f a.val a.isLt, if_neg harem] at hpr
                    have ha_ne_cur : a.val ≠ cur := fun h => harem (h ▸ hcur_in_rem)
                    rw [hnxt1_get, if_neg ha_ne_cur]
                    obtain ⟨hb, hb_W, hb_f, hb_r, hb_acc, hb_max⟩ := hpi.removed_nxt a ha hpr
                    let b : Fin n := ⟨S.nxt.getD a.val 0, hb⟩
                    have hb_not_rem : b.val ∉ rem := fun hm => by
                      have := hpi.path_alive b.val (hrem_in_S b.val hm); rw [hb_f] at this; cases this
                    refine ⟨hb, hb_W, by rw [hpr_diff_f b.val hb, if_neg hb_not_rem]; exact hb_f,
                      by simp only [round', harem, ↓reduceIte]; rw [if_neg hb_not_rem]; exact hb_r, hb_acc, fun u hu hcond => hb_max u hu ?_⟩
                    by_cases hurem : u.val ∈ rem
                    · exact Or.inl (hpi.path_alive u.val (hrem_in_S u.val hurem))
                    · rcases hcond with h1 | h2
                      · rw [hpr_diff_f u.val u.isLt, if_neg hurem] at h1; exact Or.inl h1
                      · simp only [round', harem, hurem, ↓reduceIte] at h2; exact Or.inr h2
                removed_inj := fun a1 ha1 a2 ha2 hp1 hp2 heq => by
                  dsimp only at hp1 hp2 heq
                  by_cases h1 : a1.val ∈ rem <;> by_cases h2 : a2.val ∈ rem
                  · obtain ⟨j1, hj1, hja1⟩ := List.getElem_of_mem h1
                    obtain ⟨j2, hj2, hja2⟩ := List.getElem_of_mem h2
                    let k1 := path_f.toList.length + j1; let k2 := path_f.toList.length + j2
                    have hk1_lt : k1 < S.path.toList.length := by rw [hsplit, List.length_append]; omega
                    have hk2_lt : k2 < S.path.toList.length := by rw [hsplit, List.length_append]; omega
                    have hka1 : S.path.toList[k1] = a1.val := by
                      conv_lhs => simp only [hsplit]
                      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa [k1] using hja1
                    have hka2 : S.path.toList[k2] = a2.val := by
                      conv_lhs => simp only [hsplit]
                      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simpa [k2] using hja2
                    have hnext_at_pf : S.path.toList[path_f.toList.length]'(by rw [hsplit, List.length_append]; omega) = next := by
                      conv_lhs => simp only [hsplit]
                      rw [List.getElem_append_right (le_refl _)]; simpa using hrem_head
                    have hget_nxt : ∀ (a : Fin n) (k : ℕ) (hk : k < S.path.toList.length),
                        S.path.toList[k] = a.val →
                        (k + 1 = S.path.toList.length ∧ nxt1.getD a.val 0 = S.path.toList[path_f.toList.length]'(by rw [hsplit, List.length_append]; omega)) ∨
                        (∃ hk1 : k + 1 < S.path.toList.length, nxt1.getD a.val 0 = S.path.toList[k + 1]) := by
                      intro a k hk hka
                      by_cases hlast : k + 1 = S.path.toList.length
                      · left; exact ⟨hlast, by rw [hnxt1_get, if_pos (hka.symm.trans ((hcur_last k hk).mpr hlast)), hnext_at_pf]⟩
                      · right; have hk1 : k + 1 < S.path.toList.length := by omega
                        have hne : a.val ≠ cur := fun h => hlast ((hcur_last k hk).mp (hka.trans h))
                        exact ⟨hk1, by rw [hnxt1_get, if_neg hne, ← hka]; exact (hpi.path_edges k hk1).1⟩
                    rcases hget_nxt a1 k1 hk1_lt hka1 with ⟨hl1, hv1⟩ | ⟨hl1, hv1⟩ <;>
                    rcases hget_nxt a2 k2 hk2_lt hka2 with ⟨hl2, hv2⟩ | ⟨hl2, hv2⟩
                    · exact Fin.ext (by rw [← hka1, ← hka2]; congr 1; omega)
                    · rw [hv1, hv2] at heq; have := (List.Nodup.getElem_inj_iff hpi.path_nodup).mp heq; omega
                    · rw [hv1, hv2] at heq; have := (List.Nodup.getElem_inj_iff hpi.path_nodup).mp heq; omega
                    · rw [hv1, hv2] at heq; have := (List.Nodup.getElem_inj_iff hpi.path_nodup).mp heq
                      exact Fin.ext (by rw [← hka1, ← hka2]; congr 1; omega)
                  · obtain ⟨_, hb1_rem, _, _⟩ := hrem_step a1 h1
                    rw [hpr_diff_f a2.val a2.isLt, if_neg h2] at hp2
                    have ha2_ne : a2.val ≠ cur := fun h => h2 (h ▸ hcur_in_rem)
                    rw [hnxt1_get a2.val, if_neg ha2_ne] at heq
                    obtain ⟨_, _, hb2_f, _, _, _⟩ := hpi.removed_nxt a2 ha2 hp2
                    dsimp only at hb1_rem hb2_f
                    have hb2_al := hpi.path_alive (S.nxt.getD a2.val 0) (hrem_in_S _ (by rw [← heq]; exact hb1_rem))
                    rw [hb2_f] at hb2_al; cases hb2_al
                  · obtain ⟨_, hb2_rem, _, _⟩ := hrem_step a2 h2
                    rw [hpr_diff_f a1.val a1.isLt, if_neg h1] at hp1
                    have ha1_ne : a1.val ≠ cur := fun h => h1 (h ▸ hcur_in_rem)
                    rw [hnxt1_get a1.val, if_neg ha1_ne] at heq
                    obtain ⟨_, _, hb1_f, _, _, _⟩ := hpi.removed_nxt a1 ha1 hp1
                    dsimp only at hb2_rem hb1_f
                    have hb1_al := hpi.path_alive (S.nxt.getD a1.val 0) (hrem_in_S _ (by rw [heq]; exact hb2_rem))
                    rw [hb1_f] at hb1_al; cases hb1_al
                  · rw [hpr_diff_f a1.val a1.isLt, if_neg h1] at hp1
                    rw [hpr_diff_f a2.val a2.isLt, if_neg h2] at hp2
                    have ha1_ne : a1.val ≠ cur := fun h => h1 (h ▸ hcur_in_rem)
                    have ha2_ne : a2.val ≠ cur := fun h => h2 (h ▸ hcur_in_rem)
                    rw [hnxt1_get, if_neg ha1_ne, hnxt1_get, if_neg ha2_ne] at heq
                    exact hpi.removed_inj a1 ha1 a2 ha2 hp1 hp2 heq }
          · have honpf : S.onPath.getD next false = false := Bool.eq_false_iff.mpr honp
            have hnext_not_path : next ∉ S.path.toList := by
              have := hpi.onPath_iff next hnext_lt; rw [honpf] at this; simpa using this.symm
            have hstep : (ttcOuterBody n F (fuelOf I) S).run (c_it + 1) =
                (some { S with st := st_u, path := S.path.push next,
                               onPath := S.onPath.setIfInBounds next true, nxt := nxt1 }, c_stk + 6) := by
              have hc3 : c_it + 1 + 1 + 1 = c_it + 3 := by omega
              have hc6 : c_stk + 1 + 1 + 1 + 1 + 1 + 1 = c_stk + 6 := by omega
              simp only [stk0] at hstk_eq
              simp only [ttcOuterBody, hback, run_bind, run_tick, run_rd, hc3, hstk_eq, run_wr,
                hstk_b, honpf, Bool.false_eq_true, ↓reduceIte, run_push, run_pure, hc6, st_u, nxt1, next]
            rw [hstep]
            have hnd_new : (S.path.push next).toList.Nodup := by
              rw [Array.toList_push, List.nodup_append]
              exact ⟨hpi.path_nodup, List.nodup_singleton _, fun x hx y hy hxy => by
                simp at hy; subst hy; subst hxy; exact hnext_not_path hx⟩
            have hsz_lt : S.path.size < aliveCount n S.st := by
              have hle := hpath_le_alive { S with path := S.path.push next }
                (fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hpi.path_lt x hx
                  · exact hnext_lt)
                hnd_new
                (fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hpi.path_alive x hx
                  · exact hv_pr)
              simp only [Array.size_push] at hle; omega
            refine ⟨2 * aliveCount n st_u - (S.path.push next).size,
              by have hal_eq : aliveCount n st_u = aliveCount n S.st := rfl; rw [hal_eq, Array.size_push]; omega,
              P, R, curRound, round, ?_, rfl⟩
            exact
              { st_inv := hinv_u, st_quiesc := hq_u, onPath_sz := by simp [hpi.onPath_sz],
                nxt_sz := hnxt1_sz, ptr_le := hpi.ptr_le, ptr_done := hpi.ptr_done,
                path_lt := fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hpi.path_lt x hx
                  · exact hnext_lt
                path_nodup := hnd_new,
                path_alive := fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hpi.path_alive x hx
                  · exact hv_pr
                onPath_iff := fun x hx => by
                  rw [getD_setIfInBounds, Array.toList_push]
                  by_cases hxn : x = next
                  · subst hxn; simp [hpi.onPath_sz, hnext_lt]
                  · simp [hxn, hpi.onPath_iff x hx]
                path_edges := fun i hi => by
                  simp only [Array.toList_push, List.length_append, List.length_singleton] at hi
                  by_cases hlast : i + 1 = S.path.toList.length
                  · have hi_eq : i = S.path.pop.toList.length := by
                      have := congrArg List.length hpath_list
                      simp only [List.length_append, List.length_singleton] at this; omega
                    have ha_eq : (S.path.push next).toList[i] = cur := by
                      simp only [Array.toList_push, List.getElem_append_left (by omega : i < S.path.toList.length)]
                      conv_lhs => simp only [hpath_list]
                      rw [List.getElem_append_right (by omega)]; simp [hi_eq]
                    have hb_eq : (S.path.push next).toList[i + 1] = next := by
                      simp only [Array.toList_push, hlast, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
                    simp only [ha_eq, hb_eq, hnxt1_get, ↓reduceIte]
                    exact ⟨trivial, hcur_acc, hcur_max⟩
                  · have hi_lt : i + 1 < S.path.toList.length := by omega
                    have ha_eq : (S.path.push next).toList[i] = S.path.toList[i] := by
                      simp [Array.toList_push, List.getElem_append_left (by omega : i < S.path.toList.length)]
                    have hb_eq : (S.path.push next).toList[i + 1] = S.path.toList[i + 1] := by
                      simp [Array.toList_push, List.getElem_append_left hi_lt]
                    have ha_ne_cur : S.path.toList[i] ≠ cur := by
                      intro heq
                      have hcur_idx : S.path.toList[S.path.toList.length - 1] = cur := by
                        simp only [hpath_list, List.length_append, List.length_singleton, Nat.add_sub_cancel,
                          List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
                      have := (List.Nodup.getElem_inj_iff hpi.path_nodup).mp (heq.trans hcur_idx.symm); omega
                    have hprev := hpi.path_edges i hi_lt
                    simp only [ha_eq, hb_eq, hnxt1_get, ha_ne_cur, ↓reduceIte]; exact hprev
                removed_round := hpi.removed_round,
                removed_nxt := fun a ha hpr => by
                  have hne : a.val ≠ cur := fun h => by rw [h, hcur_al] at hpr; cases hpr
                  rw [hnxt1_get, if_neg hne]; exact hpi.removed_nxt a ha hpr
                removed_inj := fun a1 ha1 a2 ha2 hp1 hp2 heq => by
                  have hne1 : a1.val ≠ cur := fun h => by rw [h, hcur_al] at hp1; cases hp1
                  have hne2 : a2.val ≠ cur := fun h => by rw [h, hcur_al] at hp2; cases hp2
                  rw [hnxt1_get, if_neg hne1, hnxt1_get, if_neg hne2] at heq
                  exact hpi.removed_inj a1 ha1 a2 ha2 hp1 hp2 heq })
    (fuelOf I) (2 * aliveCount n S0.st - S0.path.size) S0 c2
    (by
      have hle : aliveCount n S0.st ≤ n := by
        calc aliveCount n S0.st ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset ..)
          _ = n := by simp
      simp only [fuelOf]; omega)
    (⟨P0, R0, 0, fun _ => 0,
      { st_inv := hinv0, st_quiesc := hq0, onPath_sz := by simp [S0], nxt_sz := by simp [S0],
        ptr_le := Nat.zero_le n, ptr_done := fun _ h => by simp [S0] at h,
        path_lt := fun _ h => by simp [S0] at h, path_nodup := by simp [S0],
        path_alive := fun _ h => by simp [S0] at h,
        onPath_iff := fun x hx => by simp [S0, getD_replicate, hx],
        path_edges := fun _ hi => by simp [S0] at hi,
        removed_round := fun a ha hpr => by rw [hpr_init, hinW_get a] at hpr; simp [ha] at hpr,
        removed_nxt := fun a ha hpr => by rw [hpr_init, hinW_get a] at hpr; simp [ha] at hpr,
        removed_inj := fun a1 ha1 _ _ hp1 => by rw [hpr_init, hinW_get a1] at hp1; simp [ha1] at hp1 }, rfl⟩)
  have hrun_core : ((ttcCore n F (fuelOf I) inW).run c).1 =
      ((whileF (fuelOf I) S0 (ttcOuterBody n F (fuelOf I))).run c2).1.nxt := by
    simp only [ttcCore, run_bind, run_alloc, run_pure]; rfl
  rw [hrun_core]
  obtain ⟨hall_false, P_f, R_f, curRound_f, round_f, hpi_f⟩ := hOuter
  set Sf := ((whileF (fuelOf I) S0 (ttcOuterBody n F (fuelOf I))).run c2).1
  let fW : ↥(W : Set (Fin n)) → ↥(W : Set (Fin n)) := fun a =>
    let h := hpi_f.removed_nxt a.1 a.2 (hall_false a.1)
    ⟨⟨Sf.nxt.getD a.1.val 0, h.1⟩, h.2.1⟩
  have hfW_inj : Function.Injective fW := fun a1 a2 h =>
    Subtype.ext (hpi_f.removed_inj a1.1 a1.2 a2.1 a2.2 (hall_false a1.1) (hall_false a2.1)
      (congrArg (fun x : ↥(W : Set (Fin n)) => x.1.val) h))
  let XW : Equiv.Perm (W : Set (Fin n)) := Equiv.ofBijective fW (Finite.injective_iff_bijective.mp hfW_inj)
  refine ⟨XW, fun a => rfl, fun a => (hpi_f.removed_nxt a.1 a.2 (hall_false a.1)).2.2.2.2.1, fun a hcyc => ?_⟩
  have hround_dec : ∀ x y : (W : Set (Fin n)),
      Relation.TransGen (fun u v : (W : Set (Fin n)) => (H.restrict (W : Set (Fin n))).lt u (XW u) v) x y →
      round_f y.1 < round_f x.1 := by
    intro x y hxy
    induction hxy with
    | single h =>
      by_contra hge
      exact (hpi_f.removed_nxt x.1 x.2 (hall_false x.1)).2.2.2.2.2 _ (Subtype.prop _) (Or.inr (Nat.le_of_not_lt hge)) h
    | @tail b c _ h2 ih =>
      have hlt : round_f c.1 < round_f b.1 := by
        by_contra hge
        exact (hpi_f.removed_nxt b.1 b.2 (hall_false b.1)).2.2.2.2.2 c.1 c.2 (Or.inr (Nat.le_of_not_lt hge)) h2
      omega
  exact Nat.lt_irrefl _ (hround_dec a a hcyc)

end TTCCoreProof

end TTCProof

universe u

theorem solution :
    (∀ {N : Type u} [Fintype N] (H : Market N), ∃ X : Equiv.Perm N, H.IsCore X) ∧
    (∀ (n : ℕ) (H : Market (Fin n)) (I : HassePres n) (W : Finset (Fin n)),
      Represents I H →
      ∃ XW : Equiv.Perm (W : Set (Fin n)),
        (∀ a : (W : Set (Fin n)), (ttcProg I fun b => decide (b ∈ W)).run' 0 a = (XW a).1) ∧
        (H.restrict (W : Set (Fin n))).IsCore XW) := by
  refine ⟨fun H => TTCProof.abstract_ttc_core H, fun n H I W hI => ?_⟩
  have hpre := preprocess_spec n H I 0 hI
  set F := ((preprocess I).run 0).1
  set c_pre := ((preprocess I).run 0).2
  have hF : TTCProof.ValidFlat H I F :=
    { off_size := hpre.2.2.1, gid_size := hpre.2.2.2.1, own_size := hpre.2.2.2.2.1,
      upF_size := hpre.2.2.2.2.2.1, dnF_size := hpre.2.2.2.2.2.2.1,
      off_zero := hpre.2.2.2.2.2.2.2.1, off_end := hpre.2.2.2.2.2.2.2.2.1,
      off_step := hpre.2.2.2.2.2.2.2.2.2.1, node_spec := hpre.2.2.2.2.2.2.2.2.2.2.1,
      upF_nodup := hpre.2.2.2.2.2.2.2.2.2.2.2.1, dnF_nodup := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1,
      upF_mem := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dnF_mem := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      dnF_lt := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, size_eq := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
  have hinW := TTCProof.forL_ind (List.finRange n) (Array.replicate n false) (c_pre + n)
    (fun inW a => wr inW a.val (decide (a ∈ W)))
    (fun pre _ arr _ => arr.size = n ∧ ∀ a : Fin n, arr.getD a.val false = if a ∈ pre then decide (a ∈ W) else false)
    (⟨by simp, fun a => by simp [a.isLt]⟩)
    (fun pre a suf arr c1 _ ⟨hsz, hget⟩ => by
      simp only [TTCProof.run_wr]
      refine ⟨by simp [hsz], fun x => ?_⟩
      rw [TTCProof.getD_setIfInBounds]
      by_cases hxa : x = a
      · subst hxa; simp [hsz, x.isLt]
      · have hne : x.val ≠ a.val := fun h => hxa (Fin.ext h)
        simp [hne, hxa, hget x])
  set inWRes := (forL (List.finRange n) (Array.replicate n false) fun inW a =>
    wr inW a.val (decide (a ∈ W))).run (c_pre + n)
  have hinW_sz : inWRes.1.size = n := hinW.1
  have hinW_get : ∀ a : Fin n, inWRes.1.getD a.val false = decide (a ∈ W) := fun a => by
    have := hinW.2 a; simpa [List.mem_finRange] using this
  obtain ⟨XW, hXW_eq, hXW_core⟩ :=
    TTCProof.ttcCore_spec hI hF W inWRes.1 hinW_sz hinW_get inWRes.2
  refine ⟨XW, fun a => ?_, hXW_core⟩
  change ((ttcProg I fun b => decide (b ∈ W)).run 0).1 a = (XW a).1
  have hprog : ((ttcProg I fun b => decide (b ∈ W)).run 0).1 =
      fun x : Fin n =>
        let nxt := ((ttcCore n F (fuelOf I) inWRes.1).run inWRes.2).1
        if h : nxt.getD x.val 0 < n then ⟨nxt.getD x.val 0, h⟩ else x := by
    simp only [ttcProg, readOut, TTCProof.run_bind, TTCProof.run_alloc, TTCProof.run_tick, TTCProof.run_pure]; rfl
  rw [hprog]
  simp only [hXW_eq a, (XW a).1.isLt, ↓reduceDIte, Fin.eta]
