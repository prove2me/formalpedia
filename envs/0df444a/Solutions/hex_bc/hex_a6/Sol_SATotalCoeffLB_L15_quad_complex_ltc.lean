-- Prove2me | solution 1 for SATotalCoeffLB.L15.quad_complex_ltc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:00.365724+00:00
-- url     : https://prove2.me/submissions/e9f4cb66-fa27-4d8c-98dd-22f268eaaab5

import Mathlib
import Theorems.hex_a3.hex_3c.Thm_SATotalCoeffLB_L15_quad_dispute_bound
set_option linter.unusedSectionVars false
namespace L15LB
open Finset
lemma card_split {α : Type} [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (univ.filter P).card =
      (univ.filter fun x => Q x ∧ P x).card + (univ.filter fun x => ¬ Q x ∧ P x).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter P) Q]
  simp only [Finset.filter_filter]
  congr 2 <;> ext x <;> simp [and_comm]
lemma loc_change {α β : Type} [Fintype α] [Fintype β] (P P' inc : α → Prop) (e : β → α)
    (Q Q' : β → Prop)
    [DecidablePred P] [DecidablePred P'] [DecidablePred inc] [DecidablePred Q] [DecidablePred Q']
    (heq : ∀ x, ¬ inc x → (P x ↔ P' x))
    (hb : (univ.filter fun x => inc x ∧ P x).card = (univ.filter fun b => P (e b)).card)
    (hb' : (univ.filter fun x => inc x ∧ P' x).card = (univ.filter fun b => P' (e b)).card)
    (hQ : ∀ b, P (e b) ↔ Q b) (hQ' : ∀ b, P' (e b) ↔ Q' b) :
    (univ.filter P').card + (univ.filter Q).card =
      (univ.filter P).card + (univ.filter Q').card := by
  rw [card_split P inc, card_split P' inc, hb, hb']
  have e1 : (univ.filter fun x => ¬ inc x ∧ P' x) = univ.filter fun x => ¬ inc x ∧ P x :=
    Finset.filter_congr fun x _ => ⟨fun h => ⟨h.1, (heq x h.1).2 h.2⟩, fun h => ⟨h.1, (heq x h.1).1 h.2⟩⟩
  have e2 : (univ.filter fun b => P (e b)) = univ.filter Q := Finset.filter_congr fun b _ => hQ b
  have e3 : (univ.filter fun b => P' (e b)) = univ.filter Q' := Finset.filter_congr fun b _ => hQ' b
  rw [e1, e2, e3]; ring
section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
lemma slice0 (j0 : Fin 2) (g0 : G) (P : Fin 2 × G × A → Prop) [DecidablePred P] :
    (univ.filter fun p : Fin 2 × G × A => (p.1 = j0 ∧ p.2.1 = g0) ∧ P p).card =
      (univ.filter fun a => P (j0, g0, a)).card := by
  apply Finset.card_nbij' (fun p => p.2.2) (fun a => (j0, g0, a))
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := hp; exact h3
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    simpa using ha
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, _⟩ := hp; rfl
  · intro a _; rfl
lemma slice1A (φ : A → G) (j0 : Fin 2) (g0 : G) (P : Fin 2 × G × A → Prop) [DecidablePred P] :
    (univ.filter fun p : Fin 2 × G × A => (p.1 = j0 ∧ φ p.2.2 * p.2.1 = g0) ∧ P p).card =
      (univ.filter fun a => P (j0, (φ a)⁻¹ * g0, a)).card := by
  apply Finset.card_nbij' (fun p => p.2.2) (fun a => (j0, (φ a)⁻¹ * g0, a))
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := hp; simpa using h3
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    simpa using ha
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, _⟩ := hp; simp
  · intro a _; rfl
lemma slice1B (φ : A → G) (i0 : Fin 2) (g0 : G) (P : Fin 2 × G × A → Prop) [DecidablePred P] :
    (univ.filter fun p : Fin 2 × G × A => (p.1 = i0 ∧ p.2.1 * φ p.2.2 = g0) ∧ P p).card =
      (univ.filter fun b => P (i0, g0 * (φ b)⁻¹, b)).card := by
  apply Finset.card_nbij' (fun p => p.2.2) (fun b => (i0, g0 * (φ b)⁻¹, b))
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨⟨rfl, rfl⟩, h3⟩ := hp; simpa using h3
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    simpa using ha
  · rintro ⟨j, g, a⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨rfl, rfl⟩, _⟩ := hp; simp
  · intro a _; rfl
end
section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
abbrev Wt (G A : Type) := Fin 2 → Fin 2 → G → A → A → ZMod 2
abbrev InT (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (u : A → A → ZMod 2) : Prop :=
  (∀ a, u a ∈ C₀) ∧ ∀ b, (fun a => u a b) ∈ C₀
def rowNb (φ : A → G) (W : Wt G A) (i j : Fin 2) (g : G) (a : A) : A → ZMod 2 :=
  if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a
def colNb (φ : A → G) (W : Wt G A) (i j : Fin 2) (g : G) (b : A) : A → ZMod 2 :=
  if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b
def locR (φ : A → G) (W : Wt G A) (i j : Fin 2) (g : G) (u : A → A → ZMod 2) : ℕ :=
  (univ.filter fun a => u a ≠ rowNb φ W i j g a).card
def locC (φ : A → G) (W : Wt G A) (i j : Fin 2) (g : G) (u : A → A → ZMod 2) : ℕ :=
  (univ.filter fun b => (fun a => u a b) ≠ colNb φ W i j g b).card
def DA (φ : A → G) (W : Wt G A) : ℕ :=
  (univ.filter fun p : Fin 2 × G × A => W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card
def DB (φ : A → G) (W : Wt G A) : ℕ :=
  (univ.filter fun p : Fin 2 × G × A =>
    (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card
def upd (W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) : Wt G A :=
  fun i j g => if i = i0 ∧ j = j0 ∧ g = g0 then w else W i j g
lemma upd_self (W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) :
    upd W i0 j0 g0 w i0 j0 g0 = w := by simp [upd]
lemma upd_ne (W : Wt G A) {i0 j0 : Fin 2} {g0 : G} {w : A → A → ZMod 2} {i j : Fin 2} {g : G}
    (h : ¬ (i = i0 ∧ j = j0 ∧ g = g0)) : upd W i0 j0 g0 w i j g = W i j g := by
  unfold upd; rw [if_neg h]
lemma DA_upd (φ : A → G) (W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) :
    DA φ (upd W i0 j0 g0 w) + locR φ W i0 j0 g0 (W i0 j0 g0) =
      DA φ W + locR φ W i0 j0 g0 w := by
  obtain rfl | rfl : i0 = 0 ∨ i0 = 1 := by fin_cases i0 <;> simp
  · refine loc_change _ _ (fun p : Fin 2 × G × A => p.1 = j0 ∧ p.2.1 = g0) (fun a => (j0, g0, a)) _ _
      ?_ (slice0 j0 g0 _) (slice0 j0 g0 _) ?_ ?_
    · rintro ⟨j, g, a⟩ hn
      simp only at hn ⊢
      rw [upd_ne W (by simpa using hn), upd_ne W (by simp)]
    · intro a; simp [rowNb]
    · intro a; simp only; rw [upd_self, upd_ne W (by simp)]; simp [rowNb]
  · refine loc_change _ _ (fun p : Fin 2 × G × A => p.1 = j0 ∧ φ p.2.2 * p.2.1 = g0)
      (fun a => (j0, (φ a)⁻¹ * g0, a)) _ _ ?_ (slice1A φ j0 g0 _) (slice1A φ j0 g0 _) ?_ ?_
    · rintro ⟨j, g, a⟩ hn
      simp only at hn ⊢
      rw [upd_ne W (by simp), upd_ne W (by simpa using hn)]
    · intro a; simp [rowNb, ne_comm]
    · intro a; simp only; rw [mul_inv_cancel_left, upd_self, upd_ne W (by simp)]; simp [rowNb, ne_comm]
lemma DB_upd (φ : A → G) (W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) :
    DB φ (upd W i0 j0 g0 w) + locC φ W i0 j0 g0 (W i0 j0 g0) =
      DB φ W + locC φ W i0 j0 g0 w := by
  obtain rfl | rfl : j0 = 0 ∨ j0 = 1 := by fin_cases j0 <;> simp
  · refine loc_change _ _ (fun p : Fin 2 × G × A => p.1 = i0 ∧ p.2.1 = g0) (fun b => (i0, g0, b)) _ _
      ?_ (slice0 i0 g0 _) (slice0 i0 g0 _) ?_ ?_
    · rintro ⟨i, g, b⟩ hn
      simp only at hn ⊢
      rw [upd_ne W (by simpa using hn), upd_ne W (by simp)]
    · intro b; simp [colNb]
    · intro b; simp only; rw [upd_self, upd_ne W (by simp)]; simp [colNb]
  · refine loc_change _ _ (fun p : Fin 2 × G × A => p.1 = i0 ∧ p.2.1 * φ p.2.2 = g0)
      (fun b => (i0, g0 * (φ b)⁻¹, b)) _ _ ?_ (slice1B φ i0 g0 _) (slice1B φ i0 g0 _) ?_ ?_
    · rintro ⟨i, g, b⟩ hn
      simp only at hn ⊢
      rw [upd_ne W (by simp), upd_ne W (by simpa using hn)]
    · intro b; simp [colNb, ne_comm]
    · intro b; simp only; rw [inv_mul_cancel_right, upd_self, upd_ne W (by simp)]; simp [colNb, ne_comm]
end
section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
def chg (W0 W : Wt G A) : ℕ :=
  (univ.filter fun v : Fin 2 × Fin 2 × G => W v.1 v.2.1 v.2.2 ≠ W0 v.1 v.2.1 v.2.2).card
lemma chg_upd (W0 W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) :
    chg W0 (upd W i0 j0 g0 w) ≤ chg W0 W + 1 := by
  unfold chg
  refine le_trans (Finset.card_le_card (t := insert (i0, j0, g0)
    (univ.filter fun v : Fin 2 × Fin 2 × G => W v.1 v.2.1 v.2.2 ≠ W0 v.1 v.2.1 v.2.2)) ?_)
    (Finset.card_insert_le _ _)
  rintro ⟨i, j, g⟩ hv
  simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq] at hv ⊢
  by_cases h : i = i0 ∧ j = j0 ∧ g = g0
  · exact Or.inl h
  · right; rwa [upd_ne W h] at hv
lemma chg_self (W0 : Wt G A) : chg W0 W0 = 0 := by
  unfold chg; simp
lemma D_upd (φ : A → G) (W : Wt G A) (i0 j0 : Fin 2) (g0 : G) (w : A → A → ZMod 2) :
    (DA φ (upd W i0 j0 g0 w) + DB φ (upd W i0 j0 g0 w)) +
        (locR φ W i0 j0 g0 (W i0 j0 g0) + locC φ W i0 j0 g0 (W i0 j0 g0)) =
      (DA φ W + DB φ W) + (locR φ W i0 j0 g0 w + locC φ W i0 j0 g0 w) := by
  have h1 := DA_upd φ W i0 j0 g0 w
  have h2 := DB_upd φ W i0 j0 g0 w
  omega
lemma exists_opt (φ : A → G) (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (W0 : Wt G A)
    (hW0 : ∀ i j g, InT C₀ (W0 i j g)) :
    ∃ W' : Wt G A, (∀ i j g, InT C₀ (W' i j g)) ∧
      (∀ i j g (w : A → A → ZMod 2), InT C₀ w →
        locR φ W' i j g (W' i j g) + locC φ W' i j g (W' i j g) ≤ locR φ W' i j g w + locC φ W' i j g w) ∧
      chg W0 W' + (DA φ W' + DB φ W') ≤ DA φ W0 + DB φ W0 := by
  classical
  let i1 : Fintype (A → ZMod 2) := Pi.instFintype
  let i2 : Fintype (A → A → ZMod 2) := Pi.instFintype
  let i3 : Fintype (G → A → A → ZMod 2) := Pi.instFintype
  let i4 : Fintype (Fin 2 → G → A → A → ZMod 2) := Pi.instFintype
  let i5 : Fintype (Wt G A) := Pi.instFintype
  let S : Finset (Wt G A) := univ.filter fun W => ∀ i j g, InT C₀ (W i j g)
  let Φ : Wt G A → ℕ := fun W => chg W0 W + (DA φ W + DB φ W)
  have hW0S : W0 ∈ S := by simp only [S, mem_filter, mem_univ, true_and]; exact hW0
  obtain ⟨W1, hW1S, hW1min⟩ := S.exists_min_image Φ ⟨W0, hW0S⟩
  let S2 := S.filter fun W => Φ W = Φ W1
  obtain ⟨W', hW'S2, hW'min⟩ := S2.exists_min_image (fun W => DA φ W + DB φ W)
    ⟨W1, by simp [S2, hW1S]⟩
  have hW'S : W' ∈ S := (Finset.mem_filter.mp hW'S2).1
  have hW'Φ : Φ W' = Φ W1 := (Finset.mem_filter.mp hW'S2).2
  have hT : ∀ i j g, InT C₀ (W' i j g) := by simpa [S] using hW'S
  refine ⟨W', hT, ?_, ?_⟩
  · intro i j g w hw
    by_contra hlt
    have hlt := not_le.mp hlt
    set W'' := upd W' i j g w with hW''
    have hT'' : W'' ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      intro i' j' g'
      by_cases h : i' = i ∧ j' = j ∧ g' = g
      · obtain ⟨rfl, rfl, rfl⟩ := h; rw [hW'', upd_self]; exact hw
      · rw [hW'', upd_ne W' h]; exact hT i' j' g'
    have hD := D_upd φ W' i j g w
    have hc := chg_upd W0 W' i j g w
    have h1 : Φ W1 ≤ Φ W'' := hW1min W'' hT''
    have hΦ : Φ W'' = Φ W1 := by
      simp only [Φ] at hW'Φ h1 ⊢; rw [← hW''] at hD hc; omega
    have h2 := hW'min W'' (by simp [S2, hT'', hΦ])
    rw [← hW''] at hD; omega
  · have h1 : Φ W1 ≤ Φ W0 := hW1min W0 hW0S
    simp only [Φ, chg_self] at h1 hW'Φ ⊢; omega
end
section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
def view (φ : A → G) (x : G → A → A → ZMod 2) (i j : Fin 2) (g : G) : A → A → ZMod 2 :=
  fun a b => x ((if i = 0 then 1 else (φ a)⁻¹) * g * (if j = 0 then 1 else (φ b)⁻¹)) a b
lemma view00 (φ : A → G) (x : G → A → A → ZMod 2) (g : G) :
    view φ x 0 0 g = fun a b => x g a b := by funext a b; simp [view]
lemma view10 (φ : A → G) (x : G → A → A → ZMod 2) (g : G) :
    view φ x 1 0 g = fun a b => x ((φ a)⁻¹ * g) a b := by funext a b; simp [view]
lemma view01 (φ : A → G) (x : G → A → A → ZMod 2) (g : G) :
    view φ x 0 1 g = fun a b => x (g * (φ b)⁻¹) a b := by funext a b; simp [view]
lemma view11 (φ : A → G) (x : G → A → A → ZMod 2) (g : G) :
    view φ x 1 1 g = fun a b => x ((φ a)⁻¹ * g * (φ b)⁻¹) a b := by funext a b; simp [view]
lemma rowA (φ : A → G) (x : G → A → A → ZMod 2) (j : Fin 2) (g : G) (a : A) :
    view φ x 0 j g a = view φ x 1 j (φ a * g) a := by funext b; simp [view]
lemma colB (φ : A → G) (x : G → A → A → ZMod 2) (i : Fin 2) (g : G) (b : A) :
    (fun a => view φ x i 0 g a b) = (fun a => view φ x i 1 (g * φ b) a b) := by
  funext a; simp [view, mul_assoc]
variable (C₀ : Submodule (ZMod 2) (A → ZMod 2)) [DecidablePred (· ∈ C₀)]
def W0 (φ : A → G) (x : G → A → A → ZMod 2) : Wt G A :=
  fun i j g => if InT C₀ (view φ x i j g) then view φ x i j g else 0
lemma InT_zero : InT C₀ (0 : A → A → ZMod 2) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · exact C₀.zero_mem
  · exact C₀.zero_mem
lemma W0_InT (φ : A → G) (x : G → A → A → ZMod 2) (i j : Fin 2) (g : G) :
    InT C₀ (W0 C₀ φ x i j g) := by
  unfold W0; split_ifs with h
  · exact h
  · exact InT_zero C₀
lemma count1 (R : G → Prop) [DecidablePred R] (T : G → G) (hT : Function.Bijective T) :
    (univ.filter fun h => R (T h)).card = (univ.filter R).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact hT.sum_comp (fun g => if R g then 1 else 0)
lemma count_perm (R : Fin 2 → G → Prop) [∀ j, DecidablePred (R j)] (T : A → G → G)
    (hT : ∀ a, Function.Bijective (T a)) :
    (univ.filter fun p : Fin 2 × G × A => R p.1 (T p.2.2 p.2.1)).card =
      Fintype.card A * ((univ.filter (R 0)).card + (univ.filter (R 1)).card) := by
  have key : ∀ j : Fin 2, (∑ g : G, ∑ a : A, if R j (T a g) then 1 else 0) =
      Fintype.card A * (univ.filter (R j)).card := by
    intro j
    rw [Finset.sum_comm]
    have : ∀ a : A, (∑ g : G, if R j (T a g) then 1 else 0) = (univ.filter (R j)).card := by
      intro a; rw [Finset.card_filter]; exact (hT a).sum_comp (fun g => if R j g then 1 else 0)
    simp [this]
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  rw [key 0, key 1]; ring
def Z (φ : A → G) (x : G → A → A → ZMod 2) (i j : Fin 2) : ℕ :=
  (univ.filter fun g => ¬ InT C₀ (view φ x i j g)).card
lemma rej10 (φ : A → G) (x : G → A → A → ZMod 2) (h : G) (hr : ¬ InT C₀ (view φ x 1 0 h)) :
    (∃ a, ¬ InT C₀ (view φ x 0 0 ((φ a)⁻¹ * h))) ∨ ∃ b, ¬ InT C₀ (view φ x 1 1 (h * φ b)) := by
  by_contra hc
  simp only [not_or, not_exists, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  apply hr
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have := (h1 a).1 a; rw [view00] at this; rw [view10]; exact this
  · have := (h2 b).2 b; rw [view11] at this; rw [view10]; simpa [mul_assoc] using this
lemma rej01 (φ : A → G) (x : G → A → A → ZMod 2) (h : G) (hr : ¬ InT C₀ (view φ x 0 1 h)) :
    (∃ b, ¬ InT C₀ (view φ x 0 0 (h * (φ b)⁻¹))) ∨ ∃ a, ¬ InT C₀ (view φ x 1 1 (φ a * h)) := by
  by_contra hc
  simp only [not_or, not_exists, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  apply hr
  refine ⟨fun a => ?_, fun b => ?_⟩
  · have := (h2 a).1 a; rw [view11] at this; rw [view01]; simpa [mul_assoc] using this
  · have := (h1 b).2 b; rw [view00] at this; rw [view01]; exact this
lemma Z10_le (φ : A → G) (x : G → A → A → ZMod 2) :
    Z C₀ φ x 1 0 ≤ Fintype.card A * Z C₀ φ x 0 0 + Fintype.card A * Z C₀ φ x 1 1 := by
  unfold Z
  calc (univ.filter fun g => ¬ InT C₀ (view φ x 1 0 g)).card
      ≤ ((univ.biUnion fun a : A => univ.filter fun h => ¬ InT C₀ (view φ x 0 0 ((φ a)⁻¹ * h))) ∪
          (univ.biUnion fun b : A => univ.filter fun h => ¬ InT C₀ (view φ x 1 1 (h * φ b)))).card := by
        apply Finset.card_le_card
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh
        rcases rej10 C₀ φ x h hh with ⟨a, ha⟩ | ⟨b, hb⟩
        · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _, by simpa using ha⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_univ _, by simpa using hb⟩)
    _ ≤ (∑ a : A, (univ.filter fun h => ¬ InT C₀ (view φ x 0 0 ((φ a)⁻¹ * h))).card) +
          ∑ b : A, (univ.filter fun h => ¬ InT C₀ (view φ x 1 1 (h * φ b))).card :=
        (card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le)
    _ = _ := by
        rw [Finset.sum_congr rfl (fun a _ => count1 (fun g => ¬ InT C₀ (view φ x 0 0 g))
              (fun h => (φ a)⁻¹ * h) (Group.mulLeft_bijective _)),
            Finset.sum_congr rfl (fun b _ => count1 (fun g => ¬ InT C₀ (view φ x 1 1 g))
              (fun h => h * φ b) (Group.mulRight_bijective _))]
        simp
lemma Z01_le (φ : A → G) (x : G → A → A → ZMod 2) :
    Z C₀ φ x 0 1 ≤ Fintype.card A * Z C₀ φ x 0 0 + Fintype.card A * Z C₀ φ x 1 1 := by
  unfold Z
  calc (univ.filter fun g => ¬ InT C₀ (view φ x 0 1 g)).card
      ≤ ((univ.biUnion fun b : A => univ.filter fun h => ¬ InT C₀ (view φ x 0 0 (h * (φ b)⁻¹))) ∪
          (univ.biUnion fun a : A => univ.filter fun h => ¬ InT C₀ (view φ x 1 1 (φ a * h)))).card := by
        apply Finset.card_le_card
        intro h hh
        simp only [mem_filter, mem_univ, true_and] at hh
        rcases rej01 C₀ φ x h hh with ⟨b, hb⟩ | ⟨a, ha⟩
        · exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_univ _, by simpa using hb⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, by simpa using ha⟩)
    _ ≤ (∑ b : A, (univ.filter fun h => ¬ InT C₀ (view φ x 0 0 (h * (φ b)⁻¹))).card) +
          ∑ a : A, (univ.filter fun h => ¬ InT C₀ (view φ x 1 1 (φ a * h))).card :=
        (card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le)
    _ = _ := by
        rw [Finset.sum_congr rfl (fun b _ => count1 (fun g => ¬ InT C₀ (view φ x 0 0 g))
              (fun h => h * (φ b)⁻¹) (Group.mulRight_bijective _)),
            Finset.sum_congr rfl (fun a _ => count1 (fun g => ¬ InT C₀ (view φ x 1 1 g))
              (fun h => φ a * h) (Group.mulLeft_bijective _))]
        simp
lemma DA_W0 (φ : A → G) (x : G → A → A → ZMod 2) :
    DA φ (W0 C₀ φ x) ≤ Fintype.card A * (Z C₀ φ x 0 0 + Z C₀ φ x 0 1) +
      Fintype.card A * (Z C₀ φ x 1 0 + Z C₀ φ x 1 1) := by
  have c1 := count_perm (fun j g => ¬ InT C₀ (view φ x 0 j g)) (fun (_ : A) (g : G) => g)
    (fun _ => Function.bijective_id)
  have c2 := count_perm (fun j g => ¬ InT C₀ (view φ x 1 j g)) (fun a g => φ a * g)
    (fun a => Group.mulLeft_bijective _)
  try simp only at c1 c2
  unfold DA Z
  rw [← c1, ← c2]
  refine le_trans (Finset.card_le_card ?_) (card_union_le _ _)
  rintro ⟨j, g, a⟩ hp
  simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
  by_contra hc
  simp only [not_or, not_not] at hc
  apply hp
  simp only [W0, if_pos hc.1, if_pos hc.2]
  exact rowA φ x j g a
lemma DB_W0 (φ : A → G) (x : G → A → A → ZMod 2) :
    DB φ (W0 C₀ φ x) ≤ Fintype.card A * (Z C₀ φ x 0 0 + Z C₀ φ x 1 0) +
      Fintype.card A * (Z C₀ φ x 0 1 + Z C₀ φ x 1 1) := by
  have c1 := count_perm (fun i g => ¬ InT C₀ (view φ x i 0 g)) (fun (_ : A) (g : G) => g)
    (fun _ => Function.bijective_id)
  have c2 := count_perm (fun i g => ¬ InT C₀ (view φ x i 1 g)) (fun b g => g * φ b)
    (fun b => Group.mulRight_bijective _)
  try simp only at c1 c2
  unfold DB Z
  rw [← c1, ← c2]
  refine le_trans (Finset.card_le_card ?_) (card_union_le _ _)
  rintro ⟨i, g, b⟩ hp
  simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
  by_contra hc
  simp only [not_or, not_not] at hc
  apply hp
  simp only [W0, if_pos hc.1, if_pos hc.2]
  exact colB φ x i g b
lemma D_W0 (φ : A → G) (x : G → A → A → ZMod 2) :
    DA φ (W0 C₀ φ x) + DB φ (W0 C₀ φ x) ≤
      2 * Fintype.card A * (1 + 2 * Fintype.card A) * (Z C₀ φ x 0 0 + Z C₀ φ x 1 1) := by
  have h1 := DA_W0 C₀ φ x
  have h2 := DB_W0 C₀ φ x
  have h3 := Z10_le C₀ φ x
  have h4 := Z01_le C₀ φ x
  set Δ := Fintype.card A
  set S := Z C₀ φ x 0 0 + Z C₀ φ x 1 1
  have hT : Z C₀ φ x 1 0 + Z C₀ φ x 0 1 ≤ 2 * Δ * S := by
    have : 2 * Δ * S = Δ * Z C₀ φ x 0 0 + Δ * Z C₀ φ x 1 1 + (Δ * Z C₀ φ x 0 0 + Δ * Z C₀ φ x 1 1) := by
      simp only [S]; ring
    omega
  have hsum : DA φ (W0 C₀ φ x) + DB φ (W0 C₀ φ x) ≤ 2 * Δ * (S + (Z C₀ φ x 1 0 + Z C₀ φ x 0 1)) := by
    have : 2 * Δ * (S + (Z C₀ φ x 1 0 + Z C₀ φ x 0 1)) =
        Δ * (Z C₀ φ x 0 0 + Z C₀ φ x 0 1) + Δ * (Z C₀ φ x 1 0 + Z C₀ φ x 1 1) +
        (Δ * (Z C₀ φ x 0 0 + Z C₀ φ x 1 0) + Δ * (Z C₀ φ x 0 1 + Z C₀ φ x 1 1)) := by
      simp only [S]; ring
    omega
  calc _ ≤ 2 * Δ * (S + (Z C₀ φ x 1 0 + Z C₀ φ x 0 1)) := hsum
    _ ≤ 2 * Δ * (S + 2 * Δ * S) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * Δ * (1 + 2 * Δ) * S := by ring
end
section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {A : Type} [Fintype A] [DecidableEq A]
lemma nodisp_key (φ : A → G) (W : Wt G A) (hDA : DA φ W = 0) (hDB : DB φ W = 0) :
    ∀ h a b, W 1 1 h a b = W 0 0 ((φ a)⁻¹ * h * (φ b)⁻¹) a b := by
  have hA : ∀ j g a, W 0 j g a = W 1 j (φ a * g) a := by
    intro j g a
    have := Finset.card_eq_zero.mp hDA
    rw [Finset.filter_eq_empty_iff] at this
    simpa using this (x := (j, g, a)) (mem_univ _)
  have hB : ∀ i g b, (fun a => W i 0 g a b) = (fun a => W i 1 (g * φ b) a b) := by
    intro i g b
    have := Finset.card_eq_zero.mp hDB
    rw [Finset.filter_eq_empty_iff] at this
    simpa using this (x := (i, g, b)) (mem_univ _)
  intro h a b
  have e1 := congrFun (hB 1 (h * (φ b)⁻¹) b) a
  simp only [inv_mul_cancel_right] at e1
  have e2 := congrFun (hA 0 ((φ a)⁻¹ * h * (φ b)⁻¹) a) b
  have e3 : φ a * ((φ a)⁻¹ * h * (φ b)⁻¹) = h * (φ b)⁻¹ := by group
  rw [e3] at e2
  rw [e2, e1]
lemma cardFst (B : G → Prop) [DecidablePred B] :
    (univ.filter fun p : G × A × A => B p.1).card =
      (univ.filter B).card * (Fintype.card A * Fintype.card A) := by
  have : (univ.filter fun p : G × A × A => B p.1) = (univ.filter B) ×ˢ (univ : Finset (A × A)) := by
    ext ⟨g, a, b⟩; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod]
end
open SATotalCoeffLB.L15 in
theorem main_ltc {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) [DecidablePred (· ∈ C₀)] (δ₀ κ₀ : ℝ) (hδ₀ : 0 < δ₀) (hκ₀ : 0 < κ₀)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (hc : lam < κ₀ / (8 + κ₀) * δ₀)
    (x : G → A → A → ZMod 2) :
    ∃ y : G → A → A → ZMod 2,
      ((∀ g a, (fun b => y g a b) ∈ C₀) ∧ (∀ g b, (fun a => y g a b) ∈ C₀) ∧
        (∀ h a, (fun b => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
        (∀ h b, (fun a => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)) ∧
      ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ y p.1 p.2.1 p.2.2).card : ℝ) ≤
        (Fintype.card A : ℝ) ^ 2 * (1 + 2 * Fintype.card A) ^ 2 *
            (1 + 1 / (κ₀ / (8 + κ₀) * δ₀ - lam)) *
          (((Finset.univ.filter fun g =>
              ¬ ((∀ a, (fun b => x g a b) ∈ C₀) ∧ ∀ b, (fun a => x g a b) ∈ C₀)).card : ℝ) +
            ((Finset.univ.filter fun h =>
              ¬ ((∀ a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
                  ∀ b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)).card : ℝ)) := by
  set c := κ₀ / (8 + κ₀) * δ₀ with hcdef
  have hcl : 0 < c - lam := by linarith
  set Δ := Fintype.card A with hΔ
  have hΔpos : 1 ≤ Δ := Fintype.card_pos
  set ζ0 := (Finset.univ.filter fun g =>
              ¬ ((∀ a, (fun b => x g a b) ∈ C₀) ∧ ∀ b, (fun a => x g a b) ∈ C₀)).card with hζ0
  set ζ1 := (Finset.univ.filter fun h =>
              ¬ ((∀ a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
                  ∀ b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)).card with hζ1
  have hZ0 : Z C₀ φ x 0 0 = ζ0 := by
    unfold Z; rw [hζ0]; apply congrArg; apply Finset.filter_congr; intro g _; rw [view00]
  have hZ1 : Z C₀ φ x 1 1 = ζ1 := by
    unfold Z; rw [hζ1]; apply congrArg; apply Finset.filter_congr; intro g _; rw [view11]
  obtain ⟨W', hW'T, hW'opt, hW'Φ⟩ := exists_opt φ C₀ (W0 C₀ φ x) (W0_InT C₀ φ x)
  have hD0 := D_W0 C₀ φ x
  rw [hZ0, hZ1, ← hΔ] at hD0
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1) := ⟨_, rfl⟩
  rw [← hM] at hD0
  have ht : (0 : ℝ) ≤ 1 / (c - lam) := le_of_lt (one_div_pos.mpr hcl)
  have hK1 : (1 : ℝ) ≤ 1 + 1 / (c - lam) := by linarith
  have hζnn : (0 : ℝ) ≤ (ζ0 : ℝ) + ζ1 := by positivity
  by_cases hD : DA φ W' + DB φ W' = 0
  · have hDA : DA φ W' = 0 := by omega
    have hDB : DB φ W' = 0 := by omega
    have key := nodisp_key φ W' hDA hDB
    refine ⟨W' 0 0, ⟨fun g a => (hW'T 0 0 g).1 a, fun g b => (hW'T 0 0 g).2 b, fun h a => ?_,
      fun h b => ?_⟩, ?_⟩
    · have : (fun b => W' 0 0 ((φ a)⁻¹ * h * (φ b)⁻¹) a b) = W' 1 1 h a := by
        funext b; rw [key]
      rw [this]; exact (hW'T 1 1 h).1 a
    · have : (fun a => W' 0 0 ((φ a)⁻¹ * h * (φ b)⁻¹) a b) = (fun a => W' 1 1 h a b) := by
        funext a; rw [key]
      rw [this]; exact (hW'T 1 1 h).2 b
    · 
      have hsub : (univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ W' 0 0 p.1 p.2.1 p.2.2) ⊆
          univ.filter fun p : G × A × A =>
            (¬ InT C₀ (view φ x 0 0 p.1) ∨ W' 0 0 p.1 ≠ W0 C₀ φ x 0 0 p.1) := by
        rintro ⟨g, a, b⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        by_contra hcon
        simp only [not_or, not_not] at hcon
        apply hp
        rw [hcon.2]
        unfold W0; rw [if_pos hcon.1, view00]
      have hc1 := Finset.card_le_card hsub
      rw [cardFst (fun g => ¬ InT C₀ (view φ x 0 0 g) ∨ W' 0 0 g ≠ W0 C₀ φ x 0 0 g)] at hc1
      have hc2 : (univ.filter fun g : G =>
            (¬ InT C₀ (view φ x 0 0 g) ∨ W' 0 0 g ≠ W0 C₀ φ x 0 0 g)).card ≤ ζ0 + chg (W0 C₀ φ x) W' := by
        refine le_trans (by rw [Finset.filter_or]; exact card_union_le _ _) (add_le_add ?_ ?_)
        · rw [← hZ0]; rfl
        · unfold chg
          refine Finset.card_le_card_of_injOn (fun g => ((0 : Fin 2), (0 : Fin 2), g)) ?_ ?_
          · intro g hg; simpa using hg
          · intro g _ g' _ h; simpa using h
      have hnat : (univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ W' 0 0 p.1 p.2.1 p.2.2).card ≤
          Δ * Δ * (ζ0 + 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1)) := by
        calc _ ≤ _ := hc1
          _ ≤ (ζ0 + chg (W0 C₀ φ x) W') * (Δ * Δ) := Nat.mul_le_mul_right _ hc2
          _ ≤ (ζ0 + 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1)) * (Δ * Δ) := by
              apply Nat.mul_le_mul_right; rw [← hM]; omega
          _ = _ := by ring
      have hreal : ((univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ W' 0 0 p.1 p.2.1 p.2.2).card : ℝ) ≤
          (Δ : ℝ) * Δ * (ζ0 + 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1)) := by exact_mod_cast hnat
      have hΔr : (0 : ℝ) ≤ Δ := by positivity
      have hζ0r : (0 : ℝ) ≤ ζ0 := by positivity
      have hζ1r : (0 : ℝ) ≤ ζ1 := by positivity
      have h2 : (Δ : ℝ) * Δ * (ζ0 + 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1)) ≤
          (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) := by
        have : (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) -
            (Δ : ℝ) * Δ * (ζ0 + 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1)) =
            (Δ : ℝ) ^ 2 * (ζ1 + 2 * Δ * (ζ0 + ζ1)) := by ring
        have : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 * (ζ1 + 2 * Δ * (ζ0 + ζ1)) := by positivity
        linarith
      have h3 : (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) ≤
          (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) := by
        have e : (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) =
            (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) +
              ((Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1)) * (1 / (c - lam)) := by ring
        have hp : (0 : ℝ) ≤ (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) := by positivity
        have := mul_nonneg hp ht
        linarith
      linarith
  · have hdisp : (∃ j g a, W' 0 j g a ≠ W' 1 j (φ a * g) a) ∨
        ∃ i g b, (fun a => W' i 0 g a b) ≠ (fun a => W' i 1 (g * φ b) a b) := by
      by_cases hA : DA φ W' = 0
      · right
        have hB : DB φ W' ≠ 0 := by omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB)
        simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨p.1, p.2.1, p.2.2, hp⟩
      · left
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA)
        simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨p.1, p.2.1, p.2.2, hp⟩
    have hb := quad_dispute_bound φ lam hlam hL hR C₀ δ₀ κ₀ hδ₀ hκ₀ hd hagr W' hW'T
      (fun i j g w h1 h2 => hW'opt i j g w ⟨h1, h2⟩) hdisp
    have hbD : (c - lam) * Fintype.card G ≤ ((DA φ W' + DB φ W' : ℕ) : ℝ) := by
      push_cast; exact hb
    have hDle : DA φ W' + DB φ W' ≤ 2 * Δ * (1 + 2 * Δ) * (ζ0 + ζ1) := by rw [← hM]; omega
    have hDler : ((DA φ W' + DB φ W' : ℕ) : ℝ) ≤ 2 * Δ * (1 + 2 * Δ) * ((ζ0 : ℝ) + ζ1) := by
      exact_mod_cast hDle
    refine ⟨0, ⟨fun g a => C₀.zero_mem, fun g b => C₀.zero_mem, fun h a => C₀.zero_mem,
      fun h b => C₀.zero_mem⟩, ?_⟩
    have hcard : ((univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ (0 : G → A → A → ZMod 2) p.1 p.2.1 p.2.2).card : ℝ) ≤
        (Fintype.card G : ℝ) * (Δ * Δ) := by
      have : (univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ (0 : G → A → A → ZMod 2) p.1 p.2.1 p.2.2).card ≤
          Fintype.card G * (Δ * Δ) := by
        refine le_trans (Finset.card_le_univ _) (le_of_eq ?_)
        rw [Fintype.card_prod, Fintype.card_prod]
      exact_mod_cast this
    have hΔr : (0 : ℝ) ≤ Δ := by positivity
    have hG : (Fintype.card G : ℝ) ≤ (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) / (c - lam) := by
      rw [le_div_iff₀ hcl]
      have : 2 * (Δ : ℝ) * (1 + 2 * Δ) * ((ζ0 : ℝ) + ζ1) ≤ (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) := by
        have : (1 + 2 * (Δ : ℝ)) ^ 2 * ((ζ0 : ℝ) + ζ1) - 2 * (Δ : ℝ) * (1 + 2 * Δ) * ((ζ0 : ℝ) + ζ1)
            = (1 + 2 * Δ) * ((ζ0 : ℝ) + ζ1) := by ring
        have : (0 : ℝ) ≤ (1 + 2 * Δ) * ((ζ0 : ℝ) + ζ1) := by positivity
        linarith
      linarith [mul_comm (Fintype.card G : ℝ) (c - lam)]
    have hfin : (Fintype.card G : ℝ) * (Δ * Δ) ≤
        (Δ : ℝ) ^ 2 * (1 + 2 * Δ) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) := by
      have e : (1 + 2 * (Δ : ℝ)) ^ 2 * ((ζ0 : ℝ) + ζ1) / (c - lam) =
          (1 + 2 * Δ) ^ 2 * (1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) := by ring
      rw [e] at hG
      have hq : (0 : ℝ) ≤ (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) := by positivity
      have h1 : (Fintype.card G : ℝ) ≤ (1 + 2 * Δ) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) := by
        have e2 : (1 + 2 * (Δ : ℝ)) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) =
            (1 + 2 * Δ) ^ 2 * (1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) + (1 + 2 * Δ) ^ 2 * ((ζ0 : ℝ) + ζ1) := by ring
        linarith
      have hΔ2 : (0 : ℝ) ≤ (Δ : ℝ) * Δ := by positivity
      calc (Fintype.card G : ℝ) * (Δ * Δ) ≤
          (1 + 2 * Δ) ^ 2 * (1 + 1 / (c - lam)) * ((ζ0 : ℝ) + ζ1) * (Δ * Δ) :=
            mul_le_mul_of_nonneg_right h1 hΔ2
        _ = _ := by ring
    exact hcard.trans hfin
end L15LB
open SATotalCoeffLB.L15 in
theorem solution {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) [DecidablePred (· ∈ C₀)] (δ₀ κ₀ : ℝ) (hδ₀ : 0 < δ₀) (hκ₀ : 0 < κ₀)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (hc : lam < κ₀ / (8 + κ₀) * δ₀)
    (x : G → A → A → ZMod 2) :
    ∃ y : G → A → A → ZMod 2,
      ((∀ g a, (fun b => y g a b) ∈ C₀) ∧ (∀ g b, (fun a => y g a b) ∈ C₀) ∧
        (∀ h a, (fun b => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
        (∀ h b, (fun a => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)) ∧
      ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ y p.1 p.2.1 p.2.2).card : ℝ) ≤
        (Fintype.card A : ℝ) ^ 2 * (1 + 2 * Fintype.card A) ^ 2 *
            (1 + 1 / (κ₀ / (8 + κ₀) * δ₀ - lam)) *
          (((Finset.univ.filter fun g =>
              ¬ ((∀ a, (fun b => x g a b) ∈ C₀) ∧ ∀ b, (fun a => x g a b) ∈ C₀)).card : ℝ) +
            ((Finset.univ.filter fun h =>
              ¬ ((∀ a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
                  ∀ b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)).card : ℝ)) :=
  L15LB.main_ltc φ lam hlam hL hR C₀ δ₀ κ₀ hδ₀ hκ₀ hd hagr hc x
