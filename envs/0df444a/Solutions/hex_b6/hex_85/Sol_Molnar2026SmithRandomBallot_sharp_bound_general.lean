-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.sharp_bound_general
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:30:26.295921+00:00
-- url     : https://prove2.me/submissions/223d42a5-0b73-418e-a03f-42f887c1629e

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

open Molnar2026SmithRandomBallot

namespace MolnarAux_sharp_bound_general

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

end MolnarAux_sharp_bound_general

open MolnarAux_sharp_bound_general

theorem solution (r : ℕ) (hr : 1 ≤ r) :
    let R : Profile (Fin 3) (2 * r + 1) := fun i =>
      if i.val < r then [0, 1, 2] else if i.val < 2 * r then [1, 2, 0] else [2, 0, 1]
    IsFullSmith R Finset.univ ∧ srb R Finset.univ 0 = (r : ℚ) / (2 * r + 1) ∧
      srb R Finset.univ 1 = (r : ℚ) / (2 * r + 1) := by
  intro R
  have hcase : ∀ i : Fin (2 * r + 1), (i.val < r ∧ R i = [0, 1, 2]) ∨
      (r ≤ i.val ∧ i.val < 2 * r ∧ R i = [1, 2, 0]) ∨ (2 * r ≤ i.val ∧ R i = [2, 0, 1]) := by
    intro i
    by_cases h1 : i.val < r
    · exact Or.inl ⟨h1, by simp [R, h1]⟩
    · by_cases h2 : i.val < 2 * r
      · exact Or.inr (Or.inl ⟨by omega, h2, by simp [R, h1, h2]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by simp [R, h1, h2]⟩)
  have hprof : IsProfileOn Finset.univ R := by
    intro i
    rcases hcase i with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact ⟨by decide, by decide⟩
  have hsupp : ∀ (x y : Fin 3) (a b : ℕ), b ≤ 2 * r + 1 →
      (∀ i : Fin (2 * r + 1), Prefers (R i) x y ↔ a ≤ i.val ∧ i.val < b) →
      support R x y = b - a := by
    intro x y a b hb hiff
    unfold support
    rw [← card_fin_Ico (2 * r + 1) a b hb]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact hiff i
  have s10 : support R 1 0 = 2 * r - r := by
    apply hsupp 1 0 r (2 * r) (by omega)
    intro i
    rcases hcase i with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => by decide⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
  have s21 : support R 2 1 = 2 * r + 1 - 2 * r := by
    apply hsupp 2 1 (2 * r) (2 * r + 1) (le_refl _)
    intro i
    rcases hcase i with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun _ => ⟨h, i.isLt⟩, fun _ => by decide⟩
  have s02 : support R 0 2 = r - 0 := by
    apply hsupp 0 2 0 r (by omega)
    intro i
    rcases hcase i with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun _ => ⟨Nat.zero_le _, h⟩, fun _ => by decide⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
  have a01 := support_add_eq hprof (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ (1 : Fin 3))
    (by decide)
  have a12 := support_add_eq hprof (Finset.mem_univ (1 : Fin 3)) (Finset.mem_univ (2 : Fin 3))
    (by decide)
  have a20 := support_add_eq hprof (Finset.mem_univ (2 : Fin 3)) (Finset.mem_univ (0 : Fin 3))
    (by decide)
  have b01 : Beats R 0 1 := by unfold Beats; omega
  have b12 : Beats R 1 2 := by unfold Beats; omega
  have b20 : Beats R 2 0 := by unfold Beats; omega
  have hdom := smith_dominant R (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
  have h02 : (0 : Fin 3) ∈ smith R Finset.univ → (2 : Fin 3) ∈ smith R Finset.univ := by
    intro h
    by_contra h2
    exact beats_asymm b20 (hdom.2.2 0 h 2 (Finset.mem_univ _) h2)
  have h21 : (2 : Fin 3) ∈ smith R Finset.univ → (1 : Fin 3) ∈ smith R Finset.univ := by
    intro h
    by_contra h2
    exact beats_asymm b12 (hdom.2.2 2 h 1 (Finset.mem_univ _) h2)
  have h10 : (1 : Fin 3) ∈ smith R Finset.univ → (0 : Fin 3) ∈ smith R Finset.univ := by
    intro h
    by_contra h2
    exact beats_asymm b01 (hdom.2.2 1 h 0 (Finset.mem_univ _) h2)
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hfull : smith R Finset.univ = Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    obtain ⟨y, hy⟩ := hdom.1
    have hall : (0 : Fin 3) ∈ smith R Finset.univ ∧ (1 : Fin 3) ∈ smith R Finset.univ ∧
        (2 : Fin 3) ∈ smith R Finset.univ := by
      rcases h3 y with rfl | rfl | rfl
      · exact ⟨hy, h21 (h02 hy), h02 hy⟩
      · exact ⟨h10 hy, hy, h02 (h10 hy)⟩
      · exact ⟨h10 (h21 hy), h21 hy, hy⟩
    intro x _
    rcases h3 x with rfl | rfl | rfl
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  have htop : ∀ (x : Fin 3) (a b : ℕ), b ≤ 2 * r + 1 →
      (∀ i : Fin (2 * r + 1), top (R i) Finset.univ = some x ↔ a ≤ i.val ∧ i.val < b) →
      topCount R Finset.univ x = b - a := by
    intro x a b hb hiff
    unfold topCount
    rw [← card_fin_Ico (2 * r + 1) a b hb]
    congr 1
    apply Finset.filter_congr
    intro i _
    exact hiff i
  have t0 : topCount R Finset.univ 0 = r - 0 := by
    apply htop 0 0 r (by omega)
    intro i
    rcases hcase i with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun _ => ⟨Nat.zero_le _, h⟩, fun _ => by decide⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
  have t1 : topCount R Finset.univ 1 = 2 * r - r := by
    apply htop 1 r (2 * r) (by omega)
    intro i
    rcases hcase i with ⟨h, e⟩ | ⟨h1, h2, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
    · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => by decide⟩
    · exact ⟨fun hp => absurd hp (by decide), fun hh => by omega⟩
  refine ⟨hfull, ?_, ?_⟩
  · unfold srb
    rw [hfull, t0, Nat.sub_zero]
    push_cast
    ring
  · unfold srb
    rw [hfull, t1, show 2 * r - r = r by omega]
    push_cast
    ring
