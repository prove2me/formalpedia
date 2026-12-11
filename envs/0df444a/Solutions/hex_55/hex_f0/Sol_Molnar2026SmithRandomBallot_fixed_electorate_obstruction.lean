-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.fixed_electorate_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:50:48.717195+00:00
-- url     : https://prove2.me/submissions/13e2a531-46b8-48b4-813a-edeb5dc0b4f9

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

open Molnar2026SmithRandomBallot

namespace MolnarAux_fixed_electorate_obstruction

variable {α : Type*} [DecidableEq α]

theorem prefers_mem_left {l : List α} {x y : α} (h : Prefers l x y) : x ∈ l := by
  by_contra hx
  have h1 := List.idxOf_eq_length_iff.mpr hx
  have h2 := List.idxOf_le_length (l := l) (a := y)
  have h3 := h.2
  omega

theorem prefers_asymm {l : List α} {x y : α} (h : Prefers l x y) : ¬ Prefers l y x := by
  intro h'
  have h1 := h.2
  have h2 := h'.2
  omega

theorem prefers_ne {l : List α} {x y : α} (h : Prefers l x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h.2

theorem prefers_total {l : List α} {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    Prefers l x y ∨ Prefers l y x := by
  have hne : l.idxOf x ≠ l.idxOf y := fun h => hxy ((List.idxOf_inj hx).mp h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨hy, h⟩
  · exact Or.inr ⟨hx, h⟩

theorem prefers_trans {l : List α} {x y z : α} (h1 : Prefers l x y) (h2 : Prefers l y z) :
    Prefers l x z := ⟨h2.1, lt_trans h1.2 h2.2⟩

theorem support_add_le {n : ℕ} (R : Profile α n) (x y : α) :
    support R x y + support R y x ≤ n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem support_add_eq {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : support R x y + support R y x = n := by
  unfold support
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i => Prefers (R i) x y) ∪
        (Finset.univ.filter fun i => Prefers (R i) y x) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hxi : x ∈ R i := by have := (hR i).2; rw [← this] at hx; exact List.mem_toFinset.mp hx
      have hyi : y ∈ R i := by have := (hR i).2; rw [← this] at hy; exact List.mem_toFinset.mp hy
      exact prefers_total hxi hyi hxy
    rw [this]; simp
  · rw [Finset.disjoint_filter]
    intro i _ h
    exact prefers_asymm h

theorem beats_asymm {n : ℕ} {R : Profile α n} {x y : α} (h : Beats R x y) : ¬ Beats R y x :=
  fun h' => lt_asymm h h'

theorem dominant_nested {n : ℕ} (R : Profile α n) {A D₁ D₂ : Finset α} (h₁ : IsDominant R A D₁)
    (h₂ : IsDominant R A D₂) : D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h12, h21⟩ := h
  obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp h12
  obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp h21
  have b1 : Beats R x y := h₁.2.2 x hx1 y (h₂.2.1 hy2) hy1
  have b2 : Beats R y x := h₂.2.2 y hy2 x (h₁.2.1 hx1) hx2
  exact beats_asymm b1 b2

theorem smith_subset_of_dominant {n : ℕ} (R : Profile α n) {A D : Finset α}
    (hD : IsDominant R A D) : smith R A ⊆ D := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.2 D (Finset.mem_powerset.mpr hD.2.1) hD

theorem smith_subset {n : ℕ} (R : Profile α n) (A : Finset α) : smith R A ⊆ A := by
  intro x hx
  rw [smith, Finset.mem_filter] at hx
  exact hx.1

theorem dominant_self {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A A :=
  ⟨hA, Finset.Subset.refl _, fun _ _ _ hy hny => absurd hy hny⟩

theorem smith_dominant {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    IsDominant R A (smith R A) := by
  have hne : ((A.powerset).filter (fun D => IsDominant R A D)).Nonempty :=
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), dominant_self R hA⟩⟩
  obtain ⟨D₀, hD₀, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hD₀
  have hle : ∀ D, IsDominant R A D → D₀ ⊆ D := by
    intro D hD
    rcases dominant_nested R hD₀.2 hD with h | h
    · exact h
    · have hc := hmin D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.2.1, hD⟩)
      rw [Finset.eq_of_subset_of_card_le h hc]
  have heq : smith R A = D₀ := by
    apply Finset.Subset.antisymm (smith_subset_of_dominant R hD₀.2)
    intro x hx
    rw [smith, Finset.mem_filter]
    exact ⟨hD₀.2.2.1 hx, fun D _ hD => hle D hD hx⟩
  rw [heq]
  exact hD₀.2

theorem smith_nonempty {n : ℕ} (R : Profile α n) {A : Finset α} (hA : A.Nonempty) :
    (smith R A).Nonempty := (smith_dominant R hA).1

theorem mem_ballot {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R) (i : Fin n)
    {x : α} : x ∈ R i ↔ x ∈ A := by
  rw [← (hR i).2, List.mem_toFinset]

theorem top_mem {l : List α} {S : Finset α} {x : α} (h : top l S = some x) : x ∈ S ∧ x ∈ l := by
  unfold top at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨by simpa using h1, h2⟩

theorem top_exists {l : List α} {S : Finset α} (h : ∃ x ∈ l, x ∈ S) : ∃ y, top l S = some y := by
  unfold top
  obtain ⟨x, hx, hxS⟩ := h
  have : (l.find? (fun x => decide (x ∈ S))).isSome := by
    rw [List.find?_isSome]
    exact ⟨x, hx, by simpa using hxS⟩
  exact Option.isSome_iff_exists.mp this

theorem top_prefers {l : List α} {S : Finset α} {x y : α} (h : top l S = some x) (hy : y ∈ S)
    (hyl : y ∈ l) (hne : y ≠ x) : Prefers l x y := by
  unfold top at h
  obtain ⟨hpx, as, bs, hl, has⟩ := List.find?_eq_some_iff_append.mp h
  have hxas : x ∉ as := fun hm => by
    have := has x hm
    simp at this hpx
    exact this hpx
  have hyas : y ∉ as := fun hm => by
    have := has y hm
    simp at this
    exact this hy
  refine ⟨hyl, ?_⟩
  rw [hl, List.idxOf_append_of_notMem hxas, List.idxOf_append_of_notMem hyas, List.idxOf_cons_self,
    List.idxOf_cons_ne _ (Ne.symm hne)]
  omega

theorem top_eq_some_iff {l : List α} {S : Finset α} {x : α} :
    top l S = some x ↔ x ∈ S ∧ x ∈ l ∧ ∀ y ∈ S, y ∈ l → y ≠ x → Prefers l x y := by
  constructor
  · intro h
    exact ⟨(top_mem h).1, (top_mem h).2, fun y hy hyl hne => top_prefers h hy hyl hne⟩
  · rintro ⟨hxS, hxl, hall⟩
    obtain ⟨z, hz⟩ := top_exists ⟨x, hxl, hxS⟩
    by_cases hzx : z = x
    · rw [hz, hzx]
    · exfalso
      have h1 := top_prefers hz hxS hxl (Ne.symm hzx)
      have h2 := hall z (top_mem hz).1 (top_mem hz).2 hzx
      exact prefers_asymm h1 h2

theorem sum_topCount {n : ℕ} {A : Finset α} {R : Profile α n} (S : Finset α) (hS : S ⊆ A)
    (hex : ∀ i, ∃ y, top (R i) S = some y) : ∑ x ∈ A, topCount R S x = n := by
  unfold topCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ i : Fin n, ∑ x ∈ A, (if top (R i) S = some x then 1 else 0) = 1 := by
    intro i
    obtain ⟨y, hy⟩ := hex i
    have hyA : y ∈ A := hS (top_mem hy).1
    rw [hy]
    simp [hyA]
  simp [h1]

theorem top_exists_of_profile {n : ℕ} {A : Finset α} {R : Profile α n} (hR : IsProfileOn A R)
    {S : Finset α} (hS : S ⊆ A) (hne : S.Nonempty) (i : Fin n) : ∃ y, top (R i) S = some y := by
  obtain ⟨x, hx⟩ := hne
  exact top_exists ⟨x, (mem_ballot hR i).mpr (hS hx), hx⟩

theorem srb_eq_zero_of_not_mem {n : ℕ} (R : Profile α n) (A : Finset α) {x : α}
    (hx : x ∉ smith R A) : srb R A x = 0 := by
  unfold srb topCount
  have : (Finset.univ.filter fun i => top (R i) (smith R A) = some x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _ h
    exact hx (top_mem h).1
  rw [this]
  simp

theorem topCount_le {n : ℕ} (R : Profile α n) (S : Finset α) (x : α) : topCount R S x ≤ n := by
  unfold topCount
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

theorem prefers_cons {a : α} {t : List α} {x y : α} :
    Prefers (a :: t) x y ↔ (a = x ∧ y ≠ x ∧ y ∈ t) ∨ (a ≠ x ∧ a ≠ y ∧ Prefers t x y) := by
  unfold Prefers
  by_cases hax : a = x
  · subst hax
    by_cases hya : y = a
    · subst hya
      simp
    · have hay : a ≠ y := fun h => hya h.symm
      simp [List.idxOf_cons_ne _ hay, hya]
  · by_cases hay : a = y
    · subst hay
      simp [hax]
    · have hya : y ≠ a := fun h => hay h.symm
      simp [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay, hax, hay, hya]

theorem prefers_filter (p : α → Bool) {l : List α} {x y : α} (hx : p x = true) (hy : p y = true) :
    Prefers (l.filter p) x y ↔ Prefers l x y := by
  induction l with
  | nil => simp [Prefers]
  | cons a t ih =>
    by_cases hpa : p a = true
    · rw [List.filter_cons_of_pos hpa, prefers_cons, prefers_cons, ih]
      simp [List.mem_filter, hy]
    · rw [List.filter_cons_of_neg hpa, ih, prefers_cons]
      have hax : a ≠ x := fun h => hpa (h ▸ hx)
      have hay : a ≠ y := fun h => hpa (h ▸ hy)
      simp [hax, hay]

theorem prefers_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) (i : Fin n) : Prefers (restrict R B i) x y ↔ Prefers (R i) x y := by
  unfold restrict
  exact prefers_filter _ (by simpa using hx) (by simpa using hy)

theorem support_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : support (restrict R B) x y = support R x y := by
  unfold support
  congr 1
  apply Finset.filter_congr
  intro i _
  exact prefers_restrict R hx hy i

theorem beats_restrict {n : ℕ} (R : Profile α n) {B : Finset α} {x y : α} (hx : x ∈ B)
    (hy : y ∈ B) : Beats (restrict R B) x y ↔ Beats R x y := by
  unfold Beats
  rw [support_restrict R hx hy, support_restrict R hy hx]

theorem top_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (i : Fin n) :
    top (restrict R B i) S = top (R i) S := by
  unfold top restrict
  rw [List.find?_filter]
  congr 1
  funext x
  by_cases hx : x ∈ S
  · simp [hx, hS hx]
  · simp [hx]

theorem topCount_restrict {n : ℕ} (R : Profile α n) {B S : Finset α} (hS : S ⊆ B) (x : α) :
    topCount (restrict R B) S x = topCount R S x := by
  unfold topCount
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [top_restrict R hS i]

theorem srb_nonneg {n : ℕ} (R : Profile α n) (A : Finset α) (x : α) : 0 ≤ srb R A x := by
  unfold srb
  positivity

theorem srb_isLottery' {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n)
    (hA : A.Nonempty) (hR : IsProfileOn A R) : IsLottery A (srb R A) := by
  refine ⟨fun x => srb_nonneg R A x, fun x hx => ?_, ?_⟩
  · exact srb_eq_zero_of_not_mem R A (fun h => hx (smith_subset R A h))
  · unfold srb
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_topCount (smith R A) (smith_subset R A)
      (fun i => top_exists_of_profile hR (smith_subset R A) (smith_nonempty R hA) i)]
    have : (n : ℚ) ≠ 0 := by positivity
    exact div_self this

theorem sum_ite_top {n : ℕ} (R : Profile α n) (S : Finset α) (u : α → ℚ) (x : α) :
    (∑ j : Fin n, if top (R j) S = some x then u x else 0) = (topCount R S x : ℚ) * u x := by
  unfold topCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem expUtil_srb {n : ℕ} (A : Finset α) (R : Profile α n) (u : α → ℚ) :
    expUtil A u (srb R A) =
      (∑ j : Fin n, ∑ x ∈ A, if top (R j) (smith R A) = some x then u x else 0) / n := by
  unfold expUtil srb
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ite_top]
  ring

theorem sum_top_eq {A S : Finset α} (hS : S ⊆ A) {l : List α} {a : α} (h : top l S = some a)
    (u : α → ℚ) : (∑ x ∈ A, if top l S = some x then u x else 0) = u a := by
  rw [h]
  have : a ∈ A := hS (top_mem h).1
  simp [this]

theorem beats_total {n : ℕ} {A : Finset α} {R : Profile α n} (hn : Odd n) (hR : IsProfileOn A R)
    {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : Beats R a b ∨ Beats R b a := by
  have h := support_add_eq hR ha hb hab
  unfold Beats
  obtain ⟨k, hk⟩ := hn
  omega

theorem remove_outsider {n : ℕ} {A : Finset α} {R : Profile α n}
    (hA : A.Nonempty) {d : α} (hd : d ∉ smith R A) :
    smith (restrict R (A.erase d)) (A.erase d) = smith R A ∧
      ∀ y, srb (restrict R (A.erase d)) (A.erase d) y = srb R A y := by
  have hSA := smith_subset R A
  have hSB : smith R A ⊆ A.erase d :=
    fun x hx => Finset.mem_erase.mpr ⟨fun h => hd (h ▸ hx), hSA hx⟩
  have hSdom := smith_dominant R hA
  have hBne : (A.erase d).Nonempty := (hSdom.1).mono hSB
  have hdom1 : IsDominant (restrict R (A.erase d)) (A.erase d) (smith R A) := by
    refine ⟨hSdom.1, hSB, fun x hx y hy hyS => ?_⟩
    rw [beats_restrict R (hSB hx) hy]
    exact hSdom.2.2 x hx y (Finset.mem_of_mem_erase hy) hyS
  have hsub1 := smith_subset_of_dominant _ hdom1
  have hTdom := smith_dominant (restrict R (A.erase d)) hBne
  have hdom2 : IsDominant R A (smith (restrict R (A.erase d)) (A.erase d)) := by
    refine ⟨hTdom.1, fun x hx => Finset.mem_of_mem_erase (hTdom.2.1 hx), fun x hx y hy hyT => ?_⟩
    by_cases hyd : y = d
    · subst hyd
      exact hSdom.2.2 x (hsub1 hx) y hy hd
    · have hyB : y ∈ A.erase d := Finset.mem_erase.mpr ⟨hyd, hy⟩
      exact (beats_restrict R (hTdom.2.1 hx) hyB).mp (hTdom.2.2 x hx y hyB hyT)
  have heq : smith (restrict R (A.erase d)) (A.erase d) = smith R A :=
    Finset.Subset.antisymm hsub1 (smith_subset_of_dominant _ hdom2)
  refine ⟨heq, fun y => ?_⟩
  unfold srb
  rw [heq, topCount_restrict R hSB]

theorem card_fin_filter (n : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i : Fin n => q i.val).card = ((Finset.range n).filter q).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if q i then 1 else 0) n]

theorem card_fin_Ico (N a b : ℕ) (hb : b ≤ N) :
    (Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [card_fin_filter N (fun i => a ≤ i ∧ i < b)]
  have : (Finset.range N).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem prefers_three {x y z u v : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Prefers [x, y, z] u v ↔ (u = x ∧ v = y) ∨ (u = x ∧ v = z) ∨ (u = y ∧ v = z) := by
  rw [prefers_cons, prefers_cons, prefers_cons]
  have hnil : ¬ Prefers ([] : List α) u v := fun h => by simpa using h.1
  constructor
  · rintro (⟨rfl, -, hv⟩ | ⟨-, -, h⟩)
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inl ⟨rfl, hv⟩)
    · rcases h with ⟨rfl, -, hv⟩ | ⟨-, -, h⟩
      · rw [List.mem_singleton] at hv
        exact Or.inr (Or.inr ⟨rfl, hv⟩)
      · rcases h with ⟨-, -, hv⟩ | ⟨-, -, h⟩
        · exact absurd hv List.not_mem_nil
        · exact absurd h hnil
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hxy.symm, by simp⟩
    · exact Or.inl ⟨rfl, hxz.symm, by simp⟩
    · exact Or.inr ⟨hxy, hxz, Or.inl ⟨rfl, hyz.symm, by simp⟩⟩

theorem represents_three {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (u : α → ℚ)
    (h1 : u y < u x) (h2 : u z < u y) : Represents [x, y, z] u := by
  intro p q hpq
  rcases (prefers_three hxy hyz hxz).mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact lt_trans h2 h1
  · exact h2

theorem support_five {n k : ℕ} (hk : 1 ≤ k) (hnk : n = 2 * k + 1) (R : Profile α n)
    (l0 l1 l2 l3 l4 : List α)
    (h0 : ∀ i : Fin n, i.val = 0 → R i = l0) (h1 : ∀ i : Fin n, i.val = 1 → R i = l1)
    (h2 : ∀ i : Fin n, i.val = 2 → R i = l2)
    (h3 : ∀ i : Fin n, 3 ≤ i.val → i.val < k + 2 → R i = l3)
    (h4 : ∀ i : Fin n, k + 2 ≤ i.val → R i = l4) (x y : α) :
    support R x y = (if Prefers l0 x y then 1 else 0) + (if Prefers l1 x y then 1 else 0) +
      (if Prefers l2 x y then 1 else 0) + (k - 1) * (if Prefers l3 x y then 1 else 0) +
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
  subst hnk
  unfold support
  rw [Finset.card_filter]
  let g : ℕ → ℕ := fun m => if m = 0 then (if Prefers l0 x y then 1 else 0)
    else if m = 1 then (if Prefers l1 x y then 1 else 0)
    else if m = 2 then (if Prefers l2 x y then 1 else 0)
    else if m < k + 2 then (if Prefers l3 x y then 1 else 0)
    else (if Prefers l4 x y then 1 else 0)
  have hg : ∀ i : Fin (2 * k + 1), (if Prefers (R i) x y then 1 else 0) = g i.val := by
    intro i
    by_cases c0 : i.val = 0
    · simp [g, c0, h0 i c0]
    · by_cases c1 : i.val = 1
      · simp [g, c1, h1 i c1]
      · by_cases c2 : i.val = 2
        · simp [g, c2, h2 i c2]
        · by_cases c3 : i.val < k + 2
          · simp [g, c0, c1, c2, c3, h3 i (by omega) c3]
          · simp [g, c0, c1, c2, c3, h4 i (by omega)]
  rw [Finset.sum_congr rfl (fun i _ => hg i), Fin.sum_univ_eq_sum_range g (2 * k + 1),
    ← Finset.sum_range_add_sum_Ico g (show 3 ≤ 2 * k + 1 by omega),
    ← Finset.sum_Ico_consecutive g (show 3 ≤ k + 2 by omega) (show k + 2 ≤ 2 * k + 1 by omega)]
  have e1 : ∑ m ∈ Finset.range 3, g m = (if Prefers l0 x y then 1 else 0) +
      (if Prefers l1 x y then 1 else 0) + (if Prefers l2 x y then 1 else 0) := by
    simp [Finset.sum_range_succ, g]
  have e2 : ∑ m ∈ Finset.Ico 3 (k + 2), g m = (k - 1) * (if Prefers l3 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico 3 (k + 2), g m = (if Prefers l3 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hm.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show k + 2 - 3 = k - 1 by omega]
  have e3 : ∑ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m =
      (k - 1) * (if Prefers l4 x y then 1 else 0) := by
    have hc : ∀ m ∈ Finset.Ico (k + 2) (2 * k + 1), g m = (if Prefers l4 x y then 1 else 0) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show 2 * k + 1 - (k + 2) = k - 1 by omega]
  rw [e1, e2, e3]
  ring

theorem expUtil_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (u p : α → ℚ) :
    expUtil {a, b, c} u p = u a * p a + u b * p b + u c * p c := by
  unfold expUtil
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  ring

theorem lottery_three {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {p : α → ℚ}
    (hp : IsLottery {a, b, c} p) : p a + p b + p c = 1 := by
  have h := hp.2.2
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at h
  linarith

theorem head_of_prefers_next {ρ : List α} (hnd : ρ.Nodup) {x : α} (hx : x ∈ ρ)
    (h : Prefers ρ (ρ.next x hx) x) : ρ.head? = some (ρ.next x hx) := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  have hnext := List.next_getElem ρ hnd s hs
  rw [hnext] at h ⊢
  have hlt := h.2
  rw [hnd.idxOf_getElem, hnd.idxOf_getElem] at hlt
  have hs1 : s + 1 = ρ.length := by
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  have e : (s + 1) % ρ.length = 0 := by rw [hs1, Nat.mod_self]
  rw [getElem_congr_idx e, List.head?_eq_getElem?, List.getElem?_eq_getElem]

theorem next_ne_self {ρ : List α} (hnd : ρ.Nodup) (hlen : 2 ≤ ρ.length) {x : α} (hx : x ∈ ρ) :
    ρ.next x hx ≠ x := by
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  rw [List.next_getElem ρ hnd s hs]
  intro h
  have h2 := (hnd.getElem_inj_iff).mp h
  by_cases hs1 : s + 1 < ρ.length
  · rw [Nat.mod_eq_of_lt hs1] at h2
    omega
  · have : s + 1 = ρ.length := by omega
    rw [this, Nat.mod_self] at h2
    omega

theorem prefers_append {l₁ l₂ : List α} {x y : α} :
    Prefers (l₁ ++ l₂) x y ↔
      (x ∈ l₁ ∧ y ∉ l₁ ∧ y ∈ l₂) ∨ Prefers l₁ x y ∨ (x ∉ l₁ ∧ y ∉ l₁ ∧ Prefers l₂ x y) := by
  unfold Prefers
  by_cases hx : x ∈ l₁
  · have hxlt := List.idxOf_lt_length_of_mem hx
    by_cases hy : y ∈ l₁
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        exact Or.inr (Or.inl ⟨hy, h⟩)
      · rintro (⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact absurd hy h
        · exact ⟨List.mem_append_left _ hy, h⟩
        · exact absurd hx h
    · rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, _⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inl ⟨hx, hy, h⟩
      · rintro (⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨List.mem_append_right _ h, by omega⟩
        · exact absurd h hy
        · exact absurd hx h
  · have hxeq := List.idxOf_eq_length_iff.mpr hx
    by_cases hy : y ∈ l₁
    · have hylt := List.idxOf_lt_length_of_mem hy
      rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_mem hy]
      constructor
      · rintro ⟨_, h⟩
        omega
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩)
        · exact absurd h hx
        · omega
        · exact absurd hy h
    · rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy]
      constructor
      · rintro ⟨h, h'⟩
        rcases List.mem_append.mp h with h | h
        · exact absurd h hy
        · exact Or.inr (Or.inr ⟨hx, hy, h, by omega⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, h'⟩)
        · exact absurd h hx
        · exact absurd h hy
        · exact ⟨List.mem_append_right _ h, by omega⟩

theorem prefers_block_BB {p q L : List α} {c y y' : α} (hyL : y ∉ L) (hy'L : y' ∉ L)
    (hcy : c ≠ y) (hcy' : c ≠ y') :
    Prefers (p ++ (L ++ q)) y y' ↔ Prefers (p ++ c :: q) y y' := by
  have n1 : ¬ Prefers L y y' := fun h => hy'L h.1
  have hy'c : y' ≠ c := fun h => hcy' h.symm
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hy'L, n1, hcy, hcy', hy'c, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false]

theorem prefers_block_BC {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hcy : c ≠ y) :
    Prefers (p ++ (L ++ q)) y z ↔ Prefers (p ++ c :: q) y c := by
  have n1 : ¬ Prefers p y z := fun h => hzp h.1
  have n2 : ¬ Prefers p y c := fun h => hcp h.1
  have n3 : ¬ Prefers L y z := fun h => hyL (prefers_mem_left h)
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hcy, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

theorem prefers_block_CB {p q L : List α} {c y z : α} (hyL : y ∉ L) (hzL : z ∈ L)
    (hzp : z ∉ p) (hcp : c ∉ p) (hyc : y ≠ c) :
    Prefers (p ++ (L ++ q)) z y ↔ Prefers (p ++ c :: q) c y := by
  have n1 : ¬ Prefers p z y := fun h => hzp (prefers_mem_left h)
  have n2 : ¬ Prefers p c y := fun h => hcp (prefers_mem_left h)
  have n3 : ¬ Prefers L z y := fun h => hyL h.1
  rw [prefers_append (l₁ := p) (l₂ := L ++ q), prefers_append (l₁ := L),
    prefers_append (l₁ := p) (l₂ := c :: q), prefers_cons]
  simp only [List.mem_append, List.mem_cons, hyL, hzL, hzp, hcp, n1, n2, n3, hyc, ne_eq,
    not_false_eq_true, false_and, and_false, false_or, or_false, true_and, and_true,
    not_true_eq_false, true_or]

theorem beats_three {A : Finset α} {R' : Profile α 3} (hR' : IsProfileOn A R') {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (h : Beats R' x y) {u v : Fin 3} (huv : u ≠ v)
    (hu : Prefers (R' u) y x) : Prefers (R' v) x y := by
  by_contra hv
  have hu' : ¬ Prefers (R' u) x y := prefers_asymm hu
  have hxy : x ≠ y := by
    rintro rfl
    exact lt_irrefl _ h
  have hsum := support_add_eq hR' hx hy hxy
  have hle : support R' x y ≤ 1 := by
    unfold support
    have hsub : (Finset.univ.filter fun i => Prefers (R' i) x y) ⊆
        (Finset.univ.erase u).erase v := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨fun h => hv (h ▸ hi.2), fun h => hu' (h ▸ hi.2), Finset.mem_univ i⟩
    have hcard : ((Finset.univ.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u)]
      simp
    exact hcard ▸ Finset.card_le_card hsub
  unfold Beats at h
  omega

theorem feo_core (R : Profile (Fin 10) 3)
    (hR : R = ![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2],
      [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]])
    (Pa Pb Pc : Fin 10 → Fin 10 → Prop)
    (ta : ∀ x y z, Pa x y → Pa y z → Pa x z)
    (tb : ∀ x y z, Pb x y → Pb y z → Pb x z)
    (tc : ∀ x y z, Pc x y → Pc y z → Pc x z)
    (aa : ∀ x y, Pa x y → Pa y x → False)
    (ab : ∀ x y, Pb x y → Pb y x → False)
    (ac : ∀ x y, Pc x y → Pc y x → False)
    (oa : ∀ x y, x ≠ y → Pa x y ∨ Pa y x)
    (ob : ∀ x y, x ≠ y → Pb x y ∨ Pb y x)
    (oc : ∀ x y, x ≠ y → Pc x y ∨ Pc y x)
    (mab : ∀ x y, Beats R x y → Pa y x → Pb x y)
    (mac : ∀ x y, Beats R x y → Pa y x → Pc x y)
    (mba : ∀ x y, Beats R x y → Pb y x → Pa x y)
    (mbc : ∀ x y, Beats R x y → Pb y x → Pc x y)
    (mca : ∀ x y, Beats R x y → Pc y x → Pa x y)
    (mcb : ∀ x y, Beats R x y → Pc y x → Pb x y)
    (first : ∀ y, y ≠ 0 → Pa 0 y) : False := by
  subst hR
  have B_0_6 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 0 6 := by decide
  have B_0_9 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 0 9 := by decide
  have B_1_0 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 1 0 := by decide
  have B_1_4 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 1 4 := by decide
  have B_1_8 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 1 8 := by decide
  have B_2_0 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 2 0 := by decide
  have B_2_5 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 2 5 := by decide
  have B_2_6 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 2 6 := by decide
  have B_3_0 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 3 0 := by decide
  have B_3_2 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 3 2 := by decide
  have B_3_8 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 3 8 := by decide
  have B_4_0 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 4 0 := by decide
  have B_4_5 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 4 5 := by decide
  have B_4_9 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 4 9 := by decide
  have B_5_1 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 5 1 := by decide
  have B_5_3 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 5 3 := by decide
  have B_5_6 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 5 6 := by decide
  have B_5_9 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 5 9 := by decide
  have B_6_1 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 6 1 := by decide
  have B_6_3 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 6 3 := by decide
  have B_6_4 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 6 4 := by decide
  have B_6_7 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 6 7 := by decide
  have B_7_0 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 7 0 := by decide
  have B_7_5 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 7 5 := by decide
  have B_7_8 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 7 8 := by decide
  have B_8_2 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 8 2 := by decide
  have B_8_6 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 8 6 := by decide
  have B_8_9 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 8 9 := by decide
  have B_9_1 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 9 1 := by decide
  have B_9_2 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 9 2 := by decide
  have B_9_3 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 9 3 := by decide
  have B_9_6 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 9 6 := by decide
  have B_9_7 : Beats
      (![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2], 
        [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]] : Profile (Fin 10) 3) 9 7 := by decide
  have ha_0_1 : Pa 0 1 := first 1 (by decide)
  have ha_0_2 : Pa 0 2 := first 2 (by decide)
  have ha_0_3 : Pa 0 3 := first 3 (by decide)
  have ha_0_4 : Pa 0 4 := first 4 (by decide)
  have ha_0_7 : Pa 0 7 := first 7 (by decide)
  have hb_7_0 : Pb 7 0 := mab _ _ B_7_0 ha_0_7
  have hc_7_0 : Pc 7 0 := mac _ _ B_7_0 ha_0_7
  have hb_4_0 : Pb 4 0 := mab _ _ B_4_0 ha_0_4
  have hc_4_0 : Pc 4 0 := mac _ _ B_4_0 ha_0_4
  have hb_3_0 : Pb 3 0 := mab _ _ B_3_0 ha_0_3
  have hc_3_0 : Pc 3 0 := mac _ _ B_3_0 ha_0_3
  have hb_2_0 : Pb 2 0 := mab _ _ B_2_0 ha_0_2
  have hc_2_0 : Pc 2 0 := mac _ _ B_2_0 ha_0_2
  have hb_1_0 : Pb 1 0 := mab _ _ B_1_0 ha_0_1
  have hc_1_0 : Pc 1 0 := mac _ _ B_1_0 ha_0_1
  rcases oa 7 9 (by decide) with ha_7_9 | ha_9_7
  · have hb_9_7 : Pb 9 7 := mab _ _ B_9_7 ha_7_9
    have hc_9_7 : Pc 9 7 := mac _ _ B_9_7 ha_7_9
    have hc_9_0 : Pc 9 0 := tc _ _ _ hc_9_7 hc_7_0
    have hb_0_9 : Pb 0 9 := mcb _ _ B_0_9 hc_9_0
    exact ab _ _ (tb _ _ _ hb_0_9 hb_9_7) hb_7_0
  · rcases oa 6 7 (by decide) with ha_6_7 | ha_7_6
    · rcases oa 4 6 (by decide) with ha_4_6 | ha_6_4
      · have hb_6_4 : Pb 6 4 := mab _ _ B_6_4 ha_4_6
        have hc_6_4 : Pc 6 4 := mac _ _ B_6_4 ha_4_6
        have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_4 hc_4_0
        have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
        exact ab _ _ (tb _ _ _ hb_0_6 hb_6_4) hb_4_0
      · rcases oa 3 6 (by decide) with ha_3_6 | ha_6_3
        · have hb_6_3 : Pb 6 3 := mab _ _ B_6_3 ha_3_6
          have hc_6_3 : Pc 6 3 := mac _ _ B_6_3 ha_3_6
          have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_3 hc_3_0
          have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
          exact ab _ _ (tb _ _ _ hb_0_6 hb_6_3) hb_3_0
        · rcases oa 2 9 (by decide) with ha_2_9 | ha_9_2
          · have hb_9_2 : Pb 9 2 := mab _ _ B_9_2 ha_2_9
            have hc_9_2 : Pc 9 2 := mac _ _ B_9_2 ha_2_9
            have hc_9_0 : Pc 9 0 := tc _ _ _ hc_9_2 hc_2_0
            have hb_0_9 : Pb 0 9 := mcb _ _ B_0_9 hc_9_0
            exact ab _ _ (tb _ _ _ hb_0_9 hb_9_2) hb_2_0
          · rcases oa 1 9 (by decide) with ha_1_9 | ha_9_1
            · have hb_9_1 : Pb 9 1 := mab _ _ B_9_1 ha_1_9
              have hc_9_1 : Pc 9 1 := mac _ _ B_9_1 ha_1_9
              have hc_9_0 : Pc 9 0 := tc _ _ _ hc_9_1 hc_1_0
              have hb_0_9 : Pb 0 9 := mcb _ _ B_0_9 hc_9_0
              exact ab _ _ (tb _ _ _ hb_0_9 hb_9_1) hb_1_0
            · rcases oa 1 6 (by decide) with ha_1_6 | ha_6_1
              · have hb_6_1 : Pb 6 1 := mab _ _ B_6_1 ha_1_6
                have hc_6_1 : Pc 6 1 := mac _ _ B_6_1 ha_1_6
                have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_1 hc_1_0
                have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
                exact ab _ _ (tb _ _ _ hb_0_6 hb_6_1) hb_1_0
              · rcases oc 7 9 (by decide) with hc_7_9 | hc_9_7
                · have hb_9_7 : Pb 9 7 := mcb _ _ B_9_7 hc_7_9
                  have hb_9_0 : Pb 9 0 := tb _ _ _ hb_9_7 hb_7_0
                  have hc_0_9 : Pc 0 9 := mbc _ _ B_0_9 hb_9_0
                  have hc_1_9 : Pc 1 9 := tc _ _ _ hc_1_0 hc_0_9
                  have hc_2_9 : Pc 2 9 := tc _ _ _ hc_2_0 hc_0_9
                  have hc_3_9 : Pc 3 9 := tc _ _ _ hc_3_0 hc_0_9
                  have hc_4_9 : Pc 4 9 := tc _ _ _ hc_4_0 hc_0_9
                  have hb_9_2 : Pb 9 2 := mcb _ _ B_9_2 hc_2_9
                  have hb_9_1 : Pb 9 1 := mcb _ _ B_9_1 hc_1_9
                  rcases oc 7 8 (by decide) with hc_7_8 | hc_8_7
                  · rcases oc 5 7 (by decide) with hc_5_7 | hc_7_5
                    · have ha_7_5 : Pa 7 5 := mca _ _ B_7_5 hc_5_7
                      have hb_7_5 : Pb 7 5 := mcb _ _ B_7_5 hc_5_7
                      have hb_9_5 : Pb 9 5 := tb _ _ _ hb_9_7 hb_7_5
                      have ha_5_9 : Pa 5 9 := mba _ _ B_5_9 hb_9_5
                      exact aa _ _ (ta _ _ _ ha_5_9 ha_9_7) ha_7_5
                    · rcases oc 6 9 (by decide) with hc_6_9 | hc_9_6
                      · have ha_9_6 : Pa 9 6 := mca _ _ B_9_6 hc_6_9
                        have hb_9_6 : Pb 9 6 := mcb _ _ B_9_6 hc_6_9
                        have ha_9_4 : Pa 9 4 := ta _ _ _ ha_9_6 ha_6_4
                        have hb_4_9 : Pb 4 9 := mab _ _ B_4_9 ha_9_4
                        have hb_4_1 : Pb 4 1 := tb _ _ _ hb_4_9 hb_9_1
                        have hb_4_6 : Pb 4 6 := tb _ _ _ hb_4_9 hb_9_6
                        have hc_6_4 : Pc 6 4 := mbc _ _ B_6_4 hb_4_6
                        have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_4 hc_4_0
                        have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
                        have hb_7_6 : Pb 7 6 := tb _ _ _ hb_7_0 hb_0_6
                        have hc_6_7 : Pc 6 7 := mbc _ _ B_6_7 hb_7_6
                        have hc_6_5 : Pc 6 5 := tc _ _ _ hc_6_7 hc_7_5
                        have hc_6_8 : Pc 6 8 := tc _ _ _ hc_6_7 hc_7_8
                        have ha_8_6 : Pa 8 6 := mca _ _ B_8_6 hc_6_8
                        have ha_8_1 : Pa 8 1 := ta _ _ _ ha_8_6 ha_6_1
                        have ha_8_3 : Pa 8 3 := ta _ _ _ ha_8_6 ha_6_3
                        have hc_3_8 : Pc 3 8 := mac _ _ B_3_8 ha_8_3
                        have hb_1_8 : Pb 1 8 := mab _ _ B_1_8 ha_8_1
                        have ha_5_6 : Pa 5 6 := mca _ _ B_5_6 hc_6_5
                        have ha_5_4 : Pa 5 4 := ta _ _ _ ha_5_6 ha_6_4
                        have ha_5_7 : Pa 5 7 := ta _ _ _ ha_5_6 ha_6_7
                        have hb_7_5 : Pb 7 5 := mab _ _ B_7_5 ha_5_7
                        have hb_9_5 : Pb 9 5 := tb _ _ _ hb_9_7 hb_7_5
                        have ha_5_9 : Pa 5 9 := mba _ _ B_5_9 hb_9_5
                        have ha_5_2 : Pa 5 2 := ta _ _ _ ha_5_9 ha_9_2
                        have hb_2_5 : Pb 2 5 := mab _ _ B_2_5 ha_5_2
                        have hc_2_5 : Pc 2 5 := mac _ _ B_2_5 ha_5_2
                        have hc_4_5 : Pc 4 5 := mac _ _ B_4_5 ha_5_4
                        have hc_1_4 : Pc 1 4 := mbc _ _ B_1_4 hb_4_1
                        have hc_1_5 : Pc 1 5 := tc _ _ _ hc_1_4 hc_4_5
                        have hb_5_1 : Pb 5 1 := mcb _ _ B_5_1 hc_1_5
                        have hb_5_8 : Pb 5 8 := tb _ _ _ hb_5_1 hb_1_8
                        have hb_2_8 : Pb 2 8 := tb _ _ _ hb_2_5 hb_5_8
                        have hc_8_2 : Pc 8 2 := mbc _ _ B_8_2 hb_2_8
                        have hc_3_2 : Pc 3 2 := tc _ _ _ hc_3_8 hc_8_2
                        have hc_6_2 : Pc 6 2 := tc _ _ _ hc_6_8 hc_8_2
                        have ha_2_6 : Pa 2 6 := mca _ _ B_2_6 hc_6_2
                        have ha_2_3 : Pa 2 3 := ta _ _ _ ha_2_6 ha_6_3
                        have hb_3_2 : Pb 3 2 := mab _ _ B_3_2 ha_2_3
                        have hb_3_5 : Pb 3 5 := tb _ _ _ hb_3_2 hb_2_5
                        have hc_5_3 : Pc 5 3 := mbc _ _ B_5_3 hb_3_5
                        exact ac _ _ (tc _ _ _ hc_5_3 hc_3_2) hc_2_5
                      · have hc_3_6 : Pc 3 6 := tc _ _ _ hc_3_9 hc_9_6
                        have hc_4_6 : Pc 4 6 := tc _ _ _ hc_4_9 hc_9_6
                        have hc_7_6 : Pc 7 6 := tc _ _ _ hc_7_9 hc_9_6
                        have hb_6_7 : Pb 6 7 := mcb _ _ B_6_7 hc_7_6
                        have hb_6_4 : Pb 6 4 := mcb _ _ B_6_4 hc_4_6
                        have hb_6_3 : Pb 6 3 := mcb _ _ B_6_3 hc_3_6
                        rcases oc 1 4 (by decide) with hc_1_4 | hc_4_1
                        · rcases ob 5 9 (by decide) with hb_5_9 | hb_9_5
                          · have hb_5_2 : Pb 5 2 := tb _ _ _ hb_5_9 hb_9_2
                            have hb_5_7 : Pb 5 7 := tb _ _ _ hb_5_9 hb_9_7
                            have ha_7_5 : Pa 7 5 := mba _ _ B_7_5 hb_5_7
                            have ha_6_5 : Pa 6 5 := ta _ _ _ ha_6_7 ha_7_5
                            have hb_5_6 : Pb 5 6 := mab _ _ B_5_6 ha_6_5
                            have hb_5_4 : Pb 5 4 := tb _ _ _ hb_5_6 hb_6_4
                            have ha_4_5 : Pa 4 5 := mba _ _ B_4_5 hb_5_4
                            have hc_4_5 : Pc 4 5 := mbc _ _ B_4_5 hb_5_4
                            have hc_1_5 : Pc 1 5 := tc _ _ _ hc_1_4 hc_4_5
                            have ha_5_1 : Pa 5 1 := mca _ _ B_5_1 hc_1_5
                            have ha_4_1 : Pa 4 1 := ta _ _ _ ha_4_5 ha_5_1
                            have hb_1_4 : Pb 1 4 := mab _ _ B_1_4 ha_4_1
                            have hb_9_4 : Pb 9 4 := tb _ _ _ hb_9_1 hb_1_4
                            have ha_4_9 : Pa 4 9 := mba _ _ B_4_9 hb_9_4
                            have ha_6_9 : Pa 6 9 := ta _ _ _ ha_6_4 ha_4_9
                            have ha_6_2 : Pa 6 2 := ta _ _ _ ha_6_9 ha_9_2
                            have hb_2_6 : Pb 2 6 := mab _ _ B_2_6 ha_6_2
                            have hb_2_3 : Pb 2 3 := tb _ _ _ hb_2_6 hb_6_3
                            have ha_3_2 : Pa 3 2 := mba _ _ B_3_2 hb_2_3
                            have hc_3_2 : Pc 3 2 := mbc _ _ B_3_2 hb_2_3
                            have ha_2_5 : Pa 2 5 := mba _ _ B_2_5 hb_5_2
                            have hc_2_5 : Pc 2 5 := mbc _ _ B_2_5 hb_5_2
                            have hc_3_5 : Pc 3 5 := tc _ _ _ hc_3_2 hc_2_5
                            have ha_5_3 : Pa 5 3 := mca _ _ B_5_3 hc_3_5
                            exact aa _ _ (ta _ _ _ ha_5_3 ha_3_2) ha_2_5
                          · have ha_5_9 : Pa 5 9 := mba _ _ B_5_9 hb_9_5
                            have ha_5_2 : Pa 5 2 := ta _ _ _ ha_5_9 ha_9_2
                            have ha_5_7 : Pa 5 7 := ta _ _ _ ha_5_9 ha_9_7
                            have hb_7_5 : Pb 7 5 := mab _ _ B_7_5 ha_5_7
                            have hb_6_5 : Pb 6 5 := tb _ _ _ hb_6_7 hb_7_5
                            have ha_5_6 : Pa 5 6 := mba _ _ B_5_6 hb_6_5
                            have ha_5_4 : Pa 5 4 := ta _ _ _ ha_5_6 ha_6_4
                            have hb_4_5 : Pb 4 5 := mab _ _ B_4_5 ha_5_4
                            have hc_4_5 : Pc 4 5 := mac _ _ B_4_5 ha_5_4
                            have hc_1_5 : Pc 1 5 := tc _ _ _ hc_1_4 hc_4_5
                            have hb_5_1 : Pb 5 1 := mcb _ _ B_5_1 hc_1_5
                            have hb_4_1 : Pb 4 1 := tb _ _ _ hb_4_5 hb_5_1
                            have ha_1_4 : Pa 1 4 := mba _ _ B_1_4 hb_4_1
                            have ha_9_4 : Pa 9 4 := ta _ _ _ ha_9_1 ha_1_4
                            have hb_4_9 : Pb 4 9 := mab _ _ B_4_9 ha_9_4
                            have hb_6_9 : Pb 6 9 := tb _ _ _ hb_6_4 hb_4_9
                            have hb_6_2 : Pb 6 2 := tb _ _ _ hb_6_9 hb_9_2
                            have ha_2_6 : Pa 2 6 := mba _ _ B_2_6 hb_6_2
                            have ha_2_3 : Pa 2 3 := ta _ _ _ ha_2_6 ha_6_3
                            have hb_3_2 : Pb 3 2 := mab _ _ B_3_2 ha_2_3
                            have hc_3_2 : Pc 3 2 := mac _ _ B_3_2 ha_2_3
                            have hb_2_5 : Pb 2 5 := mab _ _ B_2_5 ha_5_2
                            have hc_2_5 : Pc 2 5 := mac _ _ B_2_5 ha_5_2
                            have hc_3_5 : Pc 3 5 := tc _ _ _ hc_3_2 hc_2_5
                            have hb_5_3 : Pb 5 3 := mcb _ _ B_5_3 hc_3_5
                            exact ab _ _ (tb _ _ _ hb_5_3 hb_3_2) hb_2_5
                        · have ha_1_4 : Pa 1 4 := mca _ _ B_1_4 hc_4_1
                          have hb_1_4 : Pb 1 4 := mcb _ _ B_1_4 hc_4_1
                          have hb_9_4 : Pb 9 4 := tb _ _ _ hb_9_1 hb_1_4
                          have ha_4_9 : Pa 4 9 := mba _ _ B_4_9 hb_9_4
                          exact aa _ _ (ta _ _ _ ha_4_9 ha_9_1) ha_1_4
                  · have ha_7_8 : Pa 7 8 := mca _ _ B_7_8 hc_8_7
                    have hb_7_8 : Pb 7 8 := mcb _ _ B_7_8 hc_8_7
                    have hb_9_8 : Pb 9 8 := tb _ _ _ hb_9_7 hb_7_8
                    have ha_8_9 : Pa 8 9 := mba _ _ B_8_9 hb_9_8
                    exact aa _ _ (ta _ _ _ ha_8_9 ha_9_7) ha_7_8
                · have hc_9_0 : Pc 9 0 := tc _ _ _ hc_9_7 hc_7_0
                  have hb_0_9 : Pb 0 9 := mcb _ _ B_0_9 hc_9_0
                  have hb_1_9 : Pb 1 9 := tb _ _ _ hb_1_0 hb_0_9
                  have hb_2_9 : Pb 2 9 := tb _ _ _ hb_2_0 hb_0_9
                  have hb_3_9 : Pb 3 9 := tb _ _ _ hb_3_0 hb_0_9
                  have hc_9_3 : Pc 9 3 := mbc _ _ B_9_3 hb_3_9
                  have hc_9_2 : Pc 9 2 := mbc _ _ B_9_2 hb_2_9
                  have hc_9_1 : Pc 9 1 := mbc _ _ B_9_1 hb_1_9
                  rcases ob 7 8 (by decide) with hb_7_8 | hb_8_7
                  · rcases oc 3 5 (by decide) with hc_3_5 | hc_5_3
                    · have hc_9_5 : Pc 9 5 := tc _ _ _ hc_9_3 hc_3_5
                      have hb_5_3 : Pb 5 3 := mcb _ _ B_5_3 hc_3_5
                      have ha_5_9 : Pa 5 9 := mca _ _ B_5_9 hc_9_5
                      have ha_5_2 : Pa 5 2 := ta _ _ _ ha_5_9 ha_9_2
                      have ha_5_7 : Pa 5 7 := ta _ _ _ ha_5_9 ha_9_7
                      have hc_7_5 : Pc 7 5 := mac _ _ B_7_5 ha_5_7
                      have hb_2_5 : Pb 2 5 := mab _ _ B_2_5 ha_5_2
                      have hc_2_5 : Pc 2 5 := mac _ _ B_2_5 ha_5_2
                      have hb_2_3 : Pb 2 3 := tb _ _ _ hb_2_5 hb_5_3
                      have ha_3_2 : Pa 3 2 := mba _ _ B_3_2 hb_2_3
                      have hc_3_2 : Pc 3 2 := mbc _ _ B_3_2 hb_2_3
                      have ha_6_2 : Pa 6 2 := ta _ _ _ ha_6_3 ha_3_2
                      have hb_2_6 : Pb 2 6 := mab _ _ B_2_6 ha_6_2
                      have hc_2_6 : Pc 2 6 := mac _ _ B_2_6 ha_6_2
                      have hc_3_6 : Pc 3 6 := tc _ _ _ hc_3_2 hc_2_6
                      have hc_9_6 : Pc 9 6 := tc _ _ _ hc_9_2 hc_2_6
                      have hb_6_3 : Pb 6 3 := mcb _ _ B_6_3 hc_3_6
                      have hb_6_9 : Pb 6 9 := tb _ _ _ hb_6_3 hb_3_9
                      have ha_9_6 : Pa 9 6 := mba _ _ B_9_6 hb_6_9
                      have ha_9_4 : Pa 9 4 := ta _ _ _ ha_9_6 ha_6_4
                      have ha_5_6 : Pa 5 6 := ta _ _ _ ha_5_9 ha_9_6
                      have ha_5_4 : Pa 5 4 := ta _ _ _ ha_5_6 ha_6_4
                      have hb_4_5 : Pb 4 5 := mab _ _ B_4_5 ha_5_4
                      have hc_4_9 : Pc 4 9 := mac _ _ B_4_9 ha_9_4
                      have hc_4_1 : Pc 4 1 := tc _ _ _ hc_4_9 hc_9_1
                      have hc_4_6 : Pc 4 6 := tc _ _ _ hc_4_9 hc_9_6
                      have hb_6_4 : Pb 6 4 := mcb _ _ B_6_4 hc_4_6
                      have hb_6_5 : Pb 6 5 := tb _ _ _ hb_6_4 hb_4_5
                      have hc_5_6 : Pc 5 6 := mbc _ _ B_5_6 hb_6_5
                      have hc_7_6 : Pc 7 6 := tc _ _ _ hc_7_5 hc_5_6
                      have hb_6_7 : Pb 6 7 := mcb _ _ B_6_7 hc_7_6
                      have hb_6_8 : Pb 6 8 := tb _ _ _ hb_6_7 hb_7_8
                      have hb_2_8 : Pb 2 8 := tb _ _ _ hb_2_6 hb_6_8
                      have ha_8_6 : Pa 8 6 := mba _ _ B_8_6 hb_6_8
                      have ha_8_1 : Pa 8 1 := ta _ _ _ ha_8_6 ha_6_1
                      have hc_1_8 : Pc 1 8 := mac _ _ B_1_8 ha_8_1
                      have hc_8_2 : Pc 8 2 := mbc _ _ B_8_2 hb_2_8
                      have hc_8_5 : Pc 8 5 := tc _ _ _ hc_8_2 hc_2_5
                      have hc_1_5 : Pc 1 5 := tc _ _ _ hc_1_8 hc_8_5
                      have hb_5_1 : Pb 5 1 := mcb _ _ B_5_1 hc_1_5
                      have hb_4_1 : Pb 4 1 := tb _ _ _ hb_4_5 hb_5_1
                      exact ac _ _ (mbc _ _ B_1_4 hb_4_1) hc_4_1
                    · rcases oc 2 3 (by decide) with hc_2_3 | hc_3_2
                      · have ha_3_2 : Pa 3 2 := mca _ _ B_3_2 hc_2_3
                        have hb_3_2 : Pb 3 2 := mcb _ _ B_3_2 hc_2_3
                        have ha_6_2 : Pa 6 2 := ta _ _ _ ha_6_3 ha_3_2
                        have hb_2_6 : Pb 2 6 := mab _ _ B_2_6 ha_6_2
                        have hc_2_6 : Pc 2 6 := mac _ _ B_2_6 ha_6_2
                        have hc_9_6 : Pc 9 6 := tc _ _ _ hc_9_2 hc_2_6
                        have hb_3_6 : Pb 3 6 := tb _ _ _ hb_3_2 hb_2_6
                        have hc_6_3 : Pc 6 3 := mbc _ _ B_6_3 hb_3_6
                        have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_3 hc_3_0
                        have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
                        have hb_4_6 : Pb 4 6 := tb _ _ _ hb_4_0 hb_0_6
                        have hb_7_6 : Pb 7 6 := tb _ _ _ hb_7_0 hb_0_6
                        have hc_6_7 : Pc 6 7 := mbc _ _ B_6_7 hb_7_6
                        have hc_6_4 : Pc 6 4 := mbc _ _ B_6_4 hb_4_6
                        have hc_9_4 : Pc 9 4 := tc _ _ _ hc_9_6 hc_6_4
                        have ha_4_9 : Pa 4 9 := mca _ _ B_4_9 hc_9_4
                        have ha_4_1 : Pa 4 1 := ta _ _ _ ha_4_9 ha_9_1
                        have hb_1_4 : Pb 1 4 := mab _ _ B_1_4 ha_4_1
                        have hc_1_4 : Pc 1 4 := mac _ _ B_1_4 ha_4_1
                        rcases oc 5 9 (by decide) with hc_5_9 | hc_9_5
                        · have hc_5_2 : Pc 5 2 := tc _ _ _ hc_5_9 hc_9_2
                          have ha_2_5 : Pa 2 5 := mca _ _ B_2_5 hc_5_2
                          have hb_2_5 : Pb 2 5 := mcb _ _ B_2_5 hc_5_2
                          have hb_3_5 : Pb 3 5 := tb _ _ _ hb_3_2 hb_2_5
                          have ha_5_3 : Pa 5 3 := mba _ _ B_5_3 hb_3_5
                          exact aa _ _ (ta _ _ _ ha_5_3 ha_3_2) ha_2_5
                        · have ha_5_9 : Pa 5 9 := mca _ _ B_5_9 hc_9_5
                          have ha_5_7 : Pa 5 7 := ta _ _ _ ha_5_9 ha_9_7
                          have hc_7_5 : Pc 7 5 := mac _ _ B_7_5 ha_5_7
                          have hc_6_5 : Pc 6 5 := tc _ _ _ hc_6_7 hc_7_5
                          have ha_5_6 : Pa 5 6 := mca _ _ B_5_6 hc_6_5
                          have ha_5_4 : Pa 5 4 := ta _ _ _ ha_5_6 ha_6_4
                          have hb_4_5 : Pb 4 5 := mab _ _ B_4_5 ha_5_4
                          have hc_4_5 : Pc 4 5 := mac _ _ B_4_5 ha_5_4
                          have hc_1_5 : Pc 1 5 := tc _ _ _ hc_1_4 hc_4_5
                          have hb_5_1 : Pb 5 1 := mcb _ _ B_5_1 hc_1_5
                          exact ab _ _ (tb _ _ _ hb_5_1 hb_1_4) hb_4_5
                      · have hc_5_2 : Pc 5 2 := tc _ _ _ hc_5_3 hc_3_2
                        have ha_2_5 : Pa 2 5 := mca _ _ B_2_5 hc_5_2
                        have ha_9_5 : Pa 9 5 := ta _ _ _ ha_9_2 ha_2_5
                        have hc_5_9 : Pc 5 9 := mac _ _ B_5_9 ha_9_5
                        have hc_5_7 : Pc 5 7 := tc _ _ _ hc_5_9 hc_9_7
                        have ha_7_5 : Pa 7 5 := mca _ _ B_7_5 hc_5_7
                        have hb_7_5 : Pb 7 5 := mcb _ _ B_7_5 hc_5_7
                        have ha_6_5 : Pa 6 5 := ta _ _ _ ha_6_7 ha_7_5
                        have hb_5_6 : Pb 5 6 := mab _ _ B_5_6 ha_6_5
                        have hc_5_6 : Pc 5 6 := mac _ _ B_5_6 ha_6_5
                        have hb_7_6 : Pb 7 6 := tb _ _ _ hb_7_5 hb_5_6
                        have hc_6_7 : Pc 6 7 := mbc _ _ B_6_7 hb_7_6
                        have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_7 hc_7_0
                        have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
                        have hb_3_6 : Pb 3 6 := tb _ _ _ hb_3_0 hb_0_6
                        have hb_4_6 : Pb 4 6 := tb _ _ _ hb_4_0 hb_0_6
                        have hc_6_4 : Pc 6 4 := mbc _ _ B_6_4 hb_4_6
                        have hc_5_4 : Pc 5 4 := tc _ _ _ hc_5_6 hc_6_4
                        have ha_4_5 : Pa 4 5 := mca _ _ B_4_5 hc_5_4
                        have hb_4_5 : Pb 4 5 := mcb _ _ B_4_5 hc_5_4
                        have hc_6_3 : Pc 6 3 := mbc _ _ B_6_3 hb_3_6
                        have hc_6_2 : Pc 6 2 := tc _ _ _ hc_6_3 hc_3_2
                        have ha_2_6 : Pa 2 6 := mca _ _ B_2_6 hc_6_2
                        have ha_9_6 : Pa 9 6 := ta _ _ _ ha_9_2 ha_2_6
                        have ha_9_4 : Pa 9 4 := ta _ _ _ ha_9_6 ha_6_4
                        have hc_4_9 : Pc 4 9 := mac _ _ B_4_9 ha_9_4
                        have hc_4_1 : Pc 4 1 := tc _ _ _ hc_4_9 hc_9_1
                        have ha_1_4 : Pa 1 4 := mca _ _ B_1_4 hc_4_1
                        have hb_1_4 : Pb 1 4 := mcb _ _ B_1_4 hc_4_1
                        have hb_1_5 : Pb 1 5 := tb _ _ _ hb_1_4 hb_4_5
                        have ha_5_1 : Pa 5 1 := mba _ _ B_5_1 hb_1_5
                        exact aa _ _ (ta _ _ _ ha_5_1 ha_1_4) ha_4_5
                  · have ha_7_8 : Pa 7 8 := mba _ _ B_7_8 hb_8_7
                    have hc_7_8 : Pc 7 8 := mbc _ _ B_7_8 hb_8_7
                    have hc_9_8 : Pc 9 8 := tc _ _ _ hc_9_7 hc_7_8
                    have ha_8_9 : Pa 8 9 := mca _ _ B_8_9 hc_9_8
                    exact aa _ _ (ta _ _ _ ha_8_9 ha_9_7) ha_7_8
    · have hb_6_7 : Pb 6 7 := mab _ _ B_6_7 ha_7_6
      have hc_6_7 : Pc 6 7 := mac _ _ B_6_7 ha_7_6
      have hc_6_0 : Pc 6 0 := tc _ _ _ hc_6_7 hc_7_0
      have hb_0_6 : Pb 0 6 := mcb _ _ B_0_6 hc_6_0
      exact ab _ _ (tb _ _ _ hb_0_6 hb_6_7) hb_7_0

end MolnarAux_fixed_electorate_obstruction

open MolnarAux_fixed_electorate_obstruction

theorem solution :
    let R : Profile (Fin 10) 3 := ![[9, 2, 6, 7, 1, 4, 5, 3, 0, 8], [5, 1, 8, 0, 6, 4, 9, 7, 3, 2],
      [7, 4, 3, 8, 2, 5, 0, 9, 6, 1]]
    ∀ R' : Profile (Fin 10) 3, IsProfileOn Finset.univ R' →
      (∀ x y : Fin 10, Beats R' x y ↔ Beats R x y) → ∀ i, (R' i).head? ≠ some 0 := by
  intro R R' hR' hB i h0
  have hmem : ∀ (v : Fin 3) (x : Fin 10), x ∈ R' v :=
    fun v x => (mem_ballot hR' v).mpr (Finset.mem_univ x)
  have T : ∀ v x y z, Prefers (R' v) x y → Prefers (R' v) y z → Prefers (R' v) x z :=
    fun v x y z => prefers_trans
  have As : ∀ v x y, Prefers (R' v) x y → Prefers (R' v) y x → False :=
    fun v x y h h' => prefers_asymm h h'
  have O : ∀ v x y, x ≠ y → Prefers (R' v) x y ∨ Prefers (R' v) y x :=
    fun v x y h => prefers_total (hmem v x) (hmem v y) h
  have M : ∀ u v, u ≠ v → ∀ x y, Beats R x y → Prefers (R' u) y x → Prefers (R' v) x y :=
    fun u v huv x y hb hp =>
      beats_three hR' (Finset.mem_univ x) (Finset.mem_univ y) ((hB x y).mpr hb) huv hp
  have F : ∀ y, y ≠ 0 → Prefers (R' i) 0 y := by
    intro y hy
    obtain ⟨t, ht⟩ : ∃ t, R' i = 0 :: t := by
      cases hl : R' i with
      | nil => rw [hl] at h0; simp at h0
      | cons a t =>
        rw [hl] at h0
        simp only [List.head?_cons, Option.some.injEq] at h0
        exact ⟨t, by rw [h0]⟩
    have hy' := hmem i y
    rw [ht] at hy' ⊢
    rw [prefers_cons]
    exact Or.inl ⟨rfl, hy, (List.mem_cons.mp hy').resolve_left hy⟩
  have hjk : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j, k, hij, hik, hjk⟩ := hjk i
  exact feo_core R rfl (fun x y => Prefers (R' i) x y) (fun x y => Prefers (R' j) x y)
    (fun x y => Prefers (R' k) x y) (T i) (T j) (T k) (As i) (As j) (As k) (O i) (O j) (O k)
    (M i j hij) (M i k hik) (M j i hij.symm) (M j k hjk) (M k i hik.symm) (M k j hjk.symm) F
