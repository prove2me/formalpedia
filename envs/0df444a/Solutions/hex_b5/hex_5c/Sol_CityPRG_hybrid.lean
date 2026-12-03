-- Prove2me | solution 1 for CityPRG.hybrid
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T23:29:20.476571+00:00
-- url     : https://prove2.me/submissions/a9cfc82b-47c8-4b59-9e29-5d40d2535720

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_split {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E = prob (fun w => E w ∧ F w) + prob (fun w => E w ∧ ¬ F w) := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  congr 1
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2; ext w; by_cases h : F w <;> simp [h]
  · rw [Finset.disjoint_left]; intro w h1 h2; simp at h1 h2; exact h2.2 h1.2

lemma prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_eq_card]
  have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  field_simp

lemma prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  have h := prob_split (fun _ : Ω => True) E
  rw [prob_true] at h
  simp only [true_and] at h
  linarith

/-- an involution that negates an event makes it have probability `1/2`. -/
lemma prob_half {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (σ : Ω ≃ Ω)
    (h : ∀ w, E (σ w) ↔ ¬ E w) : prob E = 1 / 2 := by
  have h1 := prob_equiv σ E
  rw [prob_congr _ _ h, prob_compl] at h1
  linarith

lemma prob_dummy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun p : X × Y => E p.1) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (univ.filter (fun p : X × Y => E p.1)) = (univ.filter E) ×ˢ (univ : Finset Y) := by
    ext p; simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

/-- flip bit `i` of a string. -/
def flip {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun y := Function.update y i (!y i)
  invFun y := Function.update y i (!y i)
  left_inv y := by funext j; by_cases h : j = i <;> simp [Function.update, h]
  right_inv y := by funext j; by_cases h : j = i <;> simp [Function.update, h]

lemma flip_self {n : ℕ} (i : Fin n) (y : Fin n → Bool) : flip i y i = !y i := by
  simp [flip]

lemma flip_ne {n : ℕ} (i j : Fin n) (h : j ≠ i) (y : Fin n → Bool) : flip i y j = y j := by
  simp [flip, Function.update, h]

end CityPRG


namespace CityPRG

open Finset

/-- swap coordinate `j` of a vector with an extra value. -/
def swapE {q : ℕ} {T : Type} (j : Fin q) : (Fin q → T) × T ≃ (Fin q → T) × T where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by
    obtain ⟨v, t⟩ := p
    simp
  right_inv p := by
    obtain ⟨v, t⟩ := p
    simp

variable {S : Type} [Fintype S] [Nonempty S] {q n : ℕ} (G : S → Fin n → Bool) (D : DistQ q n)

/-- hybrid `t`: the first `t` samples are generator outputs, the rest uniform. -/
noncomputable def Hq (t : ℕ) : ℝ :=
  prob (fun p : D.Ω × (Fin q → S) × (Fin q → Fin n → Bool) =>
    D.run p.1 (fun k => if k.val < t then G (p.2.1 k) else p.2.2 k) = true)

lemma hyb_real (j : Fin q) :
    prob (fun p : (hybRed G D j).Ω × S => (hybRed G D j).run p.1 (G p.2) = true) =
      Hq G D (j.val + 1) := by
  let e : (D.Ω × (Fin q → S) × (Fin q → Fin n → Bool)) × S ≃
      (D.Ω × (Fin q → S) × (Fin q → Fin n → Bool)) × S :=
    { toFun := fun p => ((p.1.1, (swapE j (p.1.2.1, p.2)).1, p.1.2.2), (swapE j (p.1.2.1, p.2)).2)
      invFun := fun p => ((p.1.1, (swapE j (p.1.2.1, p.2)).1, p.1.2.2), (swapE j (p.1.2.1, p.2)).2)
      left_inv := fun p => by
        obtain ⟨⟨ω, xs, ys⟩, x⟩ := p
        simp [swapE]
      right_inv := fun p => by
        obtain ⟨⟨ω, xs, ys⟩, x⟩ := p
        simp [swapE] }
  unfold Hq
  rw [← prob_dummy (Y := S) (fun p : D.Ω × (Fin q → S) × (Fin q → Fin n → Bool) =>
    D.run p.1 (fun k => if k.val < j.val + 1 then G (p.2.1 k) else p.2.2 k) = true)]
  refine Eq.trans ?_ (prob_equiv e _)
  apply prob_congr
  rintro ⟨⟨ω, xs, ys⟩, x⟩
  show D.run ω (fun k => if k < j then G (xs k) else if k = j then G x else ys k) = true ↔
    D.run ω (fun k => if k.val < j.val + 1 then G (Function.update xs j x k) else ys k) = true
  have : (fun k => if k < j then G (xs k) else if k = j then G x else ys k) =
      (fun k : Fin q => if k.val < j.val + 1 then G (Function.update xs j x k) else ys k) := by
    funext k
    by_cases h1 : k < j
    · have h2 : k.val < j.val + 1 := by have := Fin.lt_def.1 h1; omega
      have h3 : k ≠ j := ne_of_lt h1
      simp [h1, h2, h3]
    · by_cases h3 : k = j
      · subst h3; simp
      · have h2 : ¬ k.val < j.val + 1 := by
          intro h; apply h3; have := Fin.not_lt.1 h1; ext; have := Fin.le_def.1 this; omega
        simp [h1, h2, h3]
  rw [this]

lemma hyb_unif (j : Fin q) :
    prob (fun p : (hybRed G D j).Ω × (Fin n → Bool) => (hybRed G D j).run p.1 p.2 = true) =
      Hq G D j.val := by
  let e : (D.Ω × (Fin q → S) × (Fin q → Fin n → Bool)) × (Fin n → Bool) ≃
      (D.Ω × (Fin q → S) × (Fin q → Fin n → Bool)) × (Fin n → Bool) :=
    { toFun := fun p => ((p.1.1, p.1.2.1, (swapE j (p.1.2.2, p.2)).1), (swapE j (p.1.2.2, p.2)).2)
      invFun := fun p => ((p.1.1, p.1.2.1, (swapE j (p.1.2.2, p.2)).1), (swapE j (p.1.2.2, p.2)).2)
      left_inv := fun p => by
        obtain ⟨⟨ω, xs, ys⟩, x⟩ := p
        simp [swapE]
      right_inv := fun p => by
        obtain ⟨⟨ω, xs, ys⟩, x⟩ := p
        simp [swapE] }
  unfold Hq
  rw [← prob_dummy (Y := Fin n → Bool) (fun p : D.Ω × (Fin q → S) × (Fin q → Fin n → Bool) =>
    D.run p.1 (fun k => if k.val < j.val then G (p.2.1 k) else p.2.2 k) = true)]
  refine Eq.trans ?_ (prob_equiv e _)
  apply prob_congr
  rintro ⟨⟨ω, xs, ys⟩, y⟩
  show D.run ω (fun k => if k < j then G (xs k) else if k = j then y else ys k) = true ↔
    D.run ω (fun k => if k.val < j.val then G (xs k) else Function.update ys j y k) = true
  have : (fun k => if k < j then G (xs k) else if k = j then y else ys k) =
      (fun k : Fin q => if k.val < j.val then G (xs k) else Function.update ys j y k) := by
    funext k
    by_cases h1 : k < j
    · have h2 : k.val < j.val := Fin.lt_def.1 h1
      simp [h1, h2]
    · have h2 : ¬ k.val < j.val := fun h => h1 (Fin.lt_def.2 h)
      by_cases h3 : k = j
      · subst h3; simp
      · simp [h1, h2, h3]
  rw [this]

lemma Hq_q : Hq G D q = prob (fun p : D.Ω × (Fin q → S) => D.run p.1 (fun k => G (p.2 k)) = true) := by
  let e : (D.Ω × (Fin q → S)) × (Fin q → Fin n → Bool) ≃ D.Ω × (Fin q → S) × (Fin q → Fin n → Bool) :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun p => ((p.1, p.2.1), p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Hq
  rw [← prob_equiv e]
  refine Eq.trans ?_ (prob_dummy (Y := Fin q → Fin n → Bool)
    (fun p : D.Ω × (Fin q → S) => D.run p.1 (fun k => G (p.2 k)) = true))
  apply prob_congr
  rintro ⟨⟨ω, xs⟩, ys⟩
  show D.run ω (fun k => if k.val < q then G (xs k) else ys k) = true ↔ D.run ω (fun k => G (xs k)) = true
  have : (fun k : Fin q => if k.val < q then G (xs k) else ys k) = fun k => G (xs k) := by
    funext k; simp [k.isLt]
  rw [this]

lemma Hq_0 : Hq G D 0 = prob (fun p : D.Ω × (Fin q → Fin n → Bool) => D.run p.1 p.2 = true) := by
  let e : (D.Ω × (Fin q → Fin n → Bool)) × (Fin q → S) ≃ D.Ω × (Fin q → S) × (Fin q → Fin n → Bool) :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun p => ((p.1, p.2.2), p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Hq
  rw [← prob_equiv e]
  refine Eq.trans ?_ (prob_dummy (Y := Fin q → S)
    (fun p : D.Ω × (Fin q → Fin n → Bool) => D.run p.1 p.2 = true))
  apply prob_congr
  rintro ⟨⟨ω, ys⟩, xs⟩
  show D.run ω (fun k => if k.val < 0 then G (xs k) else ys k) = true ↔ D.run ω ys = true
  have : (fun k : Fin q => if k.val < 0 then G (xs k) else ys k) = ys := by
    funext k; simp
  rw [this]

theorem hybrid' : advPRGq G D ≤ ∑ j : Fin q, advPRG G (hybRed G D j) := by
  have htel : ∑ j : Fin q, (Hq G D (j.val + 1) - Hq G D j.val) = Hq G D q - Hq G D 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Hq G D (i + 1) - Hq G D i) q]
    exact Finset.sum_range_sub (Hq G D) q
  unfold advPRGq
  rw [← Hq_q G D, ← Hq_0 G D, ← htel]
  refine (Finset.abs_sum_le_sum_abs (fun j : Fin q => Hq G D (j.val + 1) - Hq G D j.val)
    univ).trans (Finset.sum_le_sum (fun j _ => ?_))
  unfold advPRG
  rw [hyb_real, hyb_unif]

end CityPRG

open CityPRG in
theorem solution {S : Type} [Fintype S] [Nonempty S] {q n : ℕ}
    (G : S → Fin n → Bool) (D : DistQ q n) :
    advPRGq G D ≤ ∑ j : Fin q, advPRG G (hybRed G D j) :=
  CityPRG.hybrid' G D
