-- Prove2me | solution 1 for CityElGamal.ddh_rsr
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:06:18.668981+00:00
-- url     : https://prove2.me/submissions/6375ce20-4662-41e1-8a0b-4a63908ea20f

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

-- ===== Basic =====

namespace CityElGamal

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

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w => by simpa using h w)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun w => E w ∨ F w) ≤ prob E + prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

/-- identical until bad. -/
lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop) (h : ∀ w, E w → F w ∨ B w) :
    prob E - prob F ≤ prob B := by
  have := (prob_mono _ _ h).trans (prob_or_le F B)
  linarith

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h1 : ∀ w, E w → F w ∨ B w) (h2 : ∀ w, F w → E w ∨ B w) :
    |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E B h2; linarith
  · exact prob_sub_le E F B h1

/-- averaging over a uniform bit. -/
lemma prob_bool {X : Type*} [Fintype X] (E : Bool → X → Prop) :
    prob (fun w : Bool × X => E w.1 w.2) = (prob (E false) + prob (E true)) / 2 := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card]
  have hc : (univ.filter (fun w : Bool × X => E w.1 w.2)).card =
      (univ.filter (E false)).card + (univ.filter (E true)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
      Fintype.sum_bool]
    ring
  rw [hc, Fintype.card_prod, Fintype.card_bool]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
  · simp [h]
  · field_simp

/-- union bound over a guessed index, through an equivalence. -/
lemma prob_guess {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (q : ℕ)
    (e : Ω₁ × Fin q ≃ Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop)
    (h : ∀ w, E w → ∃ j, F (e (w, j))) : prob E ≤ q * prob F := by
  classical
  rw [← prob_equiv e F]
  rw [prob_eq_card, prob_eq_card, Fintype.card_prod, Fintype.card_fin]
  set G := univ.filter (fun p : Ω₁ × Fin q => F (e p))
  have hle : (univ.filter E).card ≤ G.card := by
    calc (univ.filter E).card ≤ (G.image Prod.fst).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          obtain ⟨j, hj⟩ := h w hw
          exact Finset.mem_image.2 ⟨(w, j), by simp [G, hj], rfl⟩
      _ ≤ G.card := Finset.card_image_le
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have : (univ.filter E) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hw; obtain ⟨j, _⟩ := h w hw; exact j.elim0
    simp [this]
  · rcases Nat.eq_zero_or_pos (Fintype.card Ω₁) with h0 | h0
    · simp [h0]
    · have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have h0' : (0:ℝ) < Fintype.card Ω₁ := by exact_mod_cast h0
      rw [show (q:ℝ) * ((G.card : ℝ) / ((Fintype.card Ω₁ : ℕ) * (q : ℕ) : ℕ)) =
          (G.card : ℝ) / (Fintype.card Ω₁ : ℝ) by push_cast; field_simp]
      apply div_le_div_of_nonneg_right _ h0'.le
      exact_mod_cast hle

/-! ## exponent arithmetic -/

section Group

variable {G : Type} [CommGroup G] [Fintype G]

lemma pw_add (x : G) (a b : Zq G) : pw x (a + b) = pw x a * pw x b := by
  unfold pw
  rw [ZMod.val_add, pow_mod_card, pow_add]

lemma pw_mul (x : G) (a b : Zq G) : pw x (a * b) = pw (pw x a) b := by
  unfold pw
  rw [ZMod.val_mul, pow_mod_card, pow_mul]

lemma pw_mul_base (x y : G) (a : Zq G) : pw (x * y) a = pw x a * pw y a := by
  unfold pw; rw [mul_pow]

lemma pw_zero (x : G) : pw x 0 = 1 := by simp [pw]

lemma pw_one_base (a : Zq G) : pw (1 : G) a = 1 := by simp [pw]

lemma pw_neg (x : G) (a : Zq G) : pw x (-a) = (pw x a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pw_add, neg_add_cancel, pw_zero]

lemma pw_inv_base (x : G) (a : Zq G) : pw x⁻¹ a = (pw x a)⁻¹ := by
  unfold pw; rw [inv_pow]

lemma pw_sub (x : G) (a b : Zq G) : pw x (a - b) = pw x a * (pw x b)⁻¹ := by
  rw [sub_eq_add_neg, pw_add, pw_neg]

lemma pw_comm (x : G) (a b : Zq G) : pw (pw x a) b = pw (pw x b) a := by
  rw [← pw_mul, ← pw_mul, mul_comm]

/-- in a group of prime order, exponentiation of `y ≠ 1` is injective. -/
lemma pw_injective (hG : (Fintype.card G).Prime) {y : G} (hy : y ≠ 1) :
    Function.Injective (pw y) := by
  intro a b hab
  unfold pw at hab
  have ho : orderOf y = Fintype.card G := by
    have := orderOf_dvd_card (x := y)
    rcases (Nat.dvd_prime hG).1 this with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hy
    · exact h
  rw [pow_eq_pow_iff_modEq, ho] at hab
  apply ZMod.val_injective
  have h1 := a.val_lt
  have h2 := b.val_lt
  unfold Nat.ModEq at hab
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hab

lemma pw_bijective (hG : (Fintype.card G).Prime) {g : G} (hg : g ≠ 1) :
    Function.Bijective (pw g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨pw_injective hG hg, by simp [Zq, ZMod.card]⟩

lemma pw_bijective_of_order {g : G} (hg : orderOf g = Fintype.card G) :
    Function.Bijective (pw g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Zq, ZMod.card]⟩
  intro a b hab
  unfold pw at hab
  rw [pow_eq_pow_iff_modEq, hg] at hab
  apply ZMod.val_injective
  unfold Nat.ModEq at hab
  rwa [Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at hab

end Group

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

/-- uniform probability over a product, as an average over the first coordinate. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / (Fintype.card α : ℝ) := by
  classical
  rw [prob_eq_card]
  simp_rw [prob_eq_card]
  rw [← Finset.sum_div, Fintype.card_prod]
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.card_filter]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  rcases Nat.eq_zero_or_pos (Fintype.card β) with h' | h'
  · simp [h']
  field_simp

/-- an event that ignores the first coordinate. -/
lemma prob_prod_snd {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (E : β → Prop) :
    prob (fun p : α × β => E p.2) = prob E := by
  rw [prob_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp

end CityElGamal

-- ===== Simple =====

namespace CityElGamal

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

lemma cancel_aux1 {H : Type} [CommGroup H] (a m c : H) : a * m * c⁻¹ = m ↔ c = a := by
  rw [mul_inv_eq_iff_eq_mul, mul_comm a m, mul_left_cancel_iff, eq_comm]

lemma cancel_aux2 {H : Type} [CommGroup H] (a m c : H) : a * m * c⁻¹ = a ↔ c = m := by
  rw [mul_inv_eq_iff_eq_mul, mul_left_cancel_iff, eq_comm]

lemma prob_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω)) E
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [Finset.card_univ] at h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  have h2 : (univ.filter (fun w => ¬ E w)).card + (univ.filter E).card =
      Fintype.card Ω := by omega
  exact_mod_cast h2

lemma prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  classical
  rw [prob_eq_card]; simp

/-- drop a trailing irrelevant coordinate. -/
lemma prob_drop_last {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (E : α × β → Prop) :
    prob (fun p : α × β × γ => E (p.1, p.2.1)) = prob E := by
  let e : α × β × γ ≃ γ × (α × β) :=
    { toFun := fun p => (p.2.2, (p.1, p.2.1))
      invFun := fun q => (q.2.1, q.2.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_prod_snd (α := γ) E, ← prob_equiv e]
  rfl

theorem eg_correct' (g : G) (x r : Zq G) (m : G) :
    (EG g).dec ((EG g).keygen x).2 ((EG g).enc ((EG g).keygen x).1 m r) = some m := by
  simp only [EG, Option.some.injEq]
  rw [pw_comm g x r, mul_right_comm, mul_inv_cancel, one_mul]

theorem cdh_le_ow' (g : G) (C : CDHAdv G) :
    advCDH g C = advOW g (owOfCDH C) := by
  unfold advOW advCDH
  let e : C.Ω × Zq G × G × Zq G ≃ G × (C.Ω × Zq G × Zq G) :=
    { toFun := fun p => (p.2.2.1, (p.1, p.2.1, p.2.2.2))
      invFun := fun q => (q.2.1, q.2.2.1, q.1, q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_prod_snd (α := G), ← prob_equiv e]
  apply prob_congr
  rintro ⟨ω, x, m, r⟩
  simp only [owOfCDH, EG, e, Equiv.coe_fn_mk]
  rw [← pw_mul, cancel_aux1]

theorem eg_cpa_converse' (g : G) (D : DDHAdv G) :
    advDDH g D = advCPA (EG g) (ddhCPA g D) := by
  unfold advDDH advCPA
  congr 2
  · -- real world ↔ b = 0
    let e : (D.Ω × Zq G) × Zq G × Zq G ≃ (D.Ω × Zq G × Zq G) × Zq G :=
      { toFun := fun p => ((p.1.1, p.2.1, p.2.2), p.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2.1, q.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e2 : D.Ω × Zq G × Zq G × Zq G ≃ (D.Ω × Zq G × Zq G) × Zq G :=
      { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := prob_equiv e2 (fun q : (D.Ω × Zq G × Zq G) × Zq G =>
      D.run q.1.1 (pw g q.1.2.1) (pw g q.1.2.2) (pw g (q.1.2.1 * q.1.2.2)) = true)
    have h2 := prob_equiv e (fun q : (D.Ω × Zq G × Zq G) × Zq G =>
      D.run q.1.1 (pw g q.1.2.1) (pw g q.1.2.2) (pw g (q.1.2.1 * q.1.2.2)) = true)
    simp only [e, e2, Equiv.coe_fn_mk] at h1 h2
    rw [h1, ← h2]
    apply prob_congr
    rintro ⟨⟨ω, s⟩, x, r⟩
    simp [cpaOut, ddhCPA, EG, pw_mul]
  · -- random world ↔ b = 1
    let e : (D.Ω × Zq G) × Zq G × Zq G ≃ D.Ω × Zq G × Zq G × Zq G :=
      { toFun := fun p => (p.1.1, p.2.1, p.2.2, p.2.1 * p.2.2 + p.1.2)
        invFun := fun q => ((q.1, q.2.2.2 - q.2.1 * q.2.2.1), q.2.1, q.2.2.1)
        left_inv := fun p => by simp
        right_inv := fun q => by simp }
    rw [← prob_equiv e]
    apply prob_congr
    rintro ⟨⟨ω, s⟩, x, r⟩
    simp [cpaOut, ddhCPA, EG, e, pw_add, pw_mul]

theorem ow_le_cdh' (g : G) (hg : orderOf g = Fintype.card G) (I : OWAdv G) :
    advOW g I = advCDH g (cdhOfOW g I) := by
  unfold advOW advCDH
  set eg := Equiv.ofBijective _ (pw_bijective_of_order hg)
  let e : I.Ω × Zq G × G × Zq G ≃ (I.Ω × Zq G) × Zq G × Zq G :=
    { toFun := fun p => ((p.1, eg.symm (pw (pw g p.2.1) p.2.2.2 * p.2.2.1)), p.2.1, p.2.2.2)
      invFun := fun q => (q.1.1, q.2.1, (pw (pw g q.2.1) q.2.2)⁻¹ * pw g q.1.2, q.2.2)
      left_inv := fun p => by
        rcases p with ⟨ω, x, m, r⟩
        have : pw g (eg.symm (pw (pw g x) r * m)) = pw (pw g x) r * m :=
          eg.apply_symm_apply _
        simp only [Prod.mk.injEq, true_and]
        rw [this]; simp
      right_inv := fun q => by
        rcases q with ⟨⟨ω, s⟩, x, r⟩
        simp only [Prod.mk.injEq, and_true, true_and]
        rw [mul_inv_cancel_left]
        exact eg.symm_apply_apply s }
  refine Eq.trans ?_ (prob_equiv (Ω' := (cdhOfOW g I).Ω × Zq G × Zq G) e _)
  apply prob_congr
  rintro ⟨ω, x, m, r⟩
  have hs : pw g (eg.symm (pw (pw g x) r * m)) = pw (pw g x) r * m := eg.apply_symm_apply _
  show I.run ω (pw g x) (pw g r, pw (pw g x) r * m) = m ↔
    pw g (eg.symm (pw (pw g x) r * m)) *
      (I.run ω (pw g x) (pw g r, pw g (eg.symm (pw (pw g x) r * m))))⁻¹ = pw g (x * r)
  rw [hs, ← pw_mul, cancel_aux2]

end CityElGamal

-- ===== Cpa =====

namespace CityElGamal

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

lemma prob_drop4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty δ] (E : α × β × γ → Prop) :
    prob (fun p : α × β × γ × δ => E (p.1, p.2.1, p.2.2.1)) = prob E := by
  let e : α × β × γ × δ ≃ δ × (α × β × γ) :=
    { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
      invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_prod_snd (α := δ) E, ← prob_equiv e]
  rfl

/-- pull out the first-coordinate bit of a reduction's coins. -/
lemma prob_bool_assoc {Ω X : Type*} [Fintype Ω] [Fintype X] (E : Bool → Ω × X → Prop) :
    prob (fun p : (Bool × Ω) × X => E p.1.1 (p.1.2, p.2)) =
      (prob (E false) + prob (E true)) / 2 := by
  let e : (Bool × Ω) × X ≃ Bool × (Ω × X) :=
    { toFun := fun p => (p.1.1, (p.1.2, p.2))
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_bool E, ← prob_equiv e]
  rfl

theorem eg_cpa' (g : G) (hg : orderOf g = Fintype.card G) (A : CPAAdv G G (G × G)) :
    advCPA (EG g) A = 2 * advDDH g (egDDH A) := by
  rcases isEmpty_or_nonempty A.Ω with hA | hA
  · haveI : IsEmpty (egDDH A).Ω := inferInstanceAs (IsEmpty (Bool × A.Ω))
    unfold advCPA advDDH
    simp [prob_empty]
  set m : Bool → A.Ω → G → G := fun c ω X => if c then (A.choose ω X).2 else (A.choose ω X).1
  set P : Bool → ℝ := fun c => prob (fun w : A.Ω × Zq G × Zq G => cpaOut (EG g) A c w = true)
  set Q : ℝ := prob (fun p : A.Ω × Zq G × Zq G × Zq G =>
    A.guess p.1 (pw g p.2.1) (pw g p.2.2.1, pw g p.2.2.2) = true)
  -- real world
  have hreal : prob (fun p : (egDDH A).Ω × Zq G × Zq G × Zq G =>
      (egDDH A).run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g (p.2.1 * p.2.2.1)) = true) =
      ((1 - P false) + P true) / 2 := by
    have := prob_bool_assoc (Ω := A.Ω) (X := Zq G × Zq G × Zq G)
      (fun c q => decide (A.guess q.1 (pw g q.2.1)
        (pw g q.2.2.1, pw g (q.2.1 * q.2.2.1) * m c q.1 (pw g q.2.1)) = c) = true)
    refine this.trans ?_
    congr 2
    · rw [← prob_not]
      rw [← prob_drop4 (δ := Zq G) (fun w : A.Ω × Zq G × Zq G => ¬ cpaOut (EG g) A false w = true)]
      apply prob_congr
      rintro ⟨ω, x, y, t⟩
      simp [cpaOut, m, pw_mul]
    · show _ = prob (fun w : A.Ω × Zq G × Zq G => cpaOut (EG g) A true w = true)
      rw [← prob_drop4 (δ := Zq G) (fun w : A.Ω × Zq G × Zq G => cpaOut (EG g) A true w = true)]
      apply prob_congr
      rintro ⟨ω, x, y, t⟩
      simp [cpaOut, m, pw_mul]
  -- random world
  have hQ : ∀ c, prob (fun p : A.Ω × Zq G × Zq G × Zq G =>
      A.guess p.1 (pw g p.2.1) (pw g p.2.2.1, pw g p.2.2.2 * m c p.1 (pw g p.2.1)) = true) = Q := by
    intro c
    set eg := Equiv.ofBijective _ (pw_bijective_of_order hg)
    let e : A.Ω × Zq G × Zq G × Zq G ≃ A.Ω × Zq G × Zq G × Zq G :=
      { toFun := fun p => (p.1, p.2.1, p.2.2.1,
          eg.symm (pw g p.2.2.2 * (m c p.1 (pw g p.2.1))⁻¹))
        invFun := fun p => (p.1, p.2.1, p.2.2.1, eg.symm (pw g p.2.2.2 * m c p.1 (pw g p.2.1)))
        left_inv := fun p => by
          rcases p with ⟨ω, x, y, t⟩
          simp only [Prod.mk.injEq, true_and]
          have h1 : pw g (eg.symm (pw g t * (m c ω (pw g x))⁻¹)) =
              pw g t * (m c ω (pw g x))⁻¹ := eg.apply_symm_apply _
          rw [h1, inv_mul_cancel_right]
          exact eg.symm_apply_apply t
        right_inv := fun p => by
          rcases p with ⟨ω, x, y, t⟩
          simp only [Prod.mk.injEq, true_and]
          have h1 : pw g (eg.symm (pw g t * m c ω (pw g x))) = pw g t * m c ω (pw g x) :=
            eg.apply_symm_apply _
          rw [h1, mul_inv_cancel_right]
          exact eg.symm_apply_apply t }
    rw [← prob_equiv e]
    apply prob_congr
    rintro ⟨ω, x, y, t⟩
    have h1 : pw g (eg.symm (pw g t * (m c ω (pw g x))⁻¹)) = pw g t * (m c ω (pw g x))⁻¹ :=
      eg.apply_symm_apply _
    show A.guess ω (pw g x) (pw g y,
        pw g (eg.symm (pw g t * (m c ω (pw g x))⁻¹)) * m c ω (pw g x)) = true ↔
      A.guess ω (pw g x) (pw g y, pw g t) = true
    rw [h1, inv_mul_cancel_right]
  have hrand : prob (fun p : (egDDH A).Ω × Zq G × Zq G × Zq G =>
      (egDDH A).run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g p.2.2.2) = true) = 1 / 2 := by
    have := prob_bool_assoc (Ω := A.Ω) (X := Zq G × Zq G × Zq G)
      (fun c q => decide (A.guess q.1 (pw g q.2.1)
        (pw g q.2.2.1, pw g q.2.2.2 * m c q.1 (pw g q.2.1)) = c) = true)
    refine this.trans ?_
    have h0 : prob (fun q : A.Ω × Zq G × Zq G × Zq G => decide (A.guess q.1 (pw g q.2.1)
        (pw g q.2.2.1, pw g q.2.2.2 * m false q.1 (pw g q.2.1)) = false) = true) = 1 - Q := by
      rw [← hQ false, ← prob_not]
      apply prob_congr; intro q; simp
    have h1 : prob (fun q : A.Ω × Zq G × Zq G × Zq G => decide (A.guess q.1 (pw g q.2.1)
        (pw g q.2.2.1, pw g q.2.2.2 * m true q.1 (pw g q.2.1)) = true) = true) = Q := by
      rw [← hQ true]
      apply prob_congr; intro q; simp
    rw [h0, h1]; ring
  unfold advDDH
  rw [hreal, hrand]
  unfold advCPA
  rw [show ((1 - P false) + P true) / 2 - 1 / 2 = (P true - P false) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), abs_sub_comm]
  ring

end CityElGamal

-- ===== Rsr =====

namespace CityElGamal

open Finset

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

lemma rerand_eq (g : G) (x y z u v w : Zq G) :
    ddhRerand g (pw g x) (pw g y) (pw g z) u v w =
      (pw g (x * w + u), pw g (y + v), pw g (z * w + x * (w * v) + y * u + u * v)) := by
  simp only [ddhRerand, ← pw_mul, ← pw_add]

theorem ddh_rsr' (g : G) (hp : (Fintype.card G).Prime) (x y z : Zq G)
    (E : G × G × G → Prop) :
    prob (fun c : Zq G × Zq G × Zq G =>
        E (ddhRerand g (pw g x) (pw g y) (pw g z) c.1 c.2.1 c.2.2)) =
      if z = x * y then
        prob (fun a : Zq G × Zq G => E (pw g a.1, pw g a.2, pw g (a.1 * a.2)))
      else
        prob (fun a : Zq G × Zq G × Zq G => E (pw g a.1, pw g a.2.1, pw g a.2.2)) := by
  have : Fact (Fintype.card G).Prime := ⟨hp⟩
  simp_rw [rerand_eq]
  split_ifs with hz
  · subst hz
    let e : Zq G × Zq G × Zq G ≃ Zq G × Zq G × Zq G :=
      { toFun := fun c => (x * c.2.2 + c.1, y + c.2.1, c.2.2)
        invFun := fun a => (a.1 - x * a.2.2, a.2.1 - y, a.2.2)
        left_inv := fun c => by simp
        right_inv := fun a => by simp }
    rw [← prob_drop_last (γ := Zq G)
      (fun a : Zq G × Zq G => E (pw g a.1, pw g a.2, pw g (a.1 * a.2))),
      ← prob_equiv e (fun p : Zq G × Zq G × Zq G =>
        (fun a : Zq G × Zq G => E (pw g a.1, pw g a.2, pw g (a.1 * a.2))) (p.1, p.2.1))]
    apply prob_congr
    rintro ⟨u, v, w⟩
    show E _ ↔ E (pw g (x * w + u), pw g (y + v), pw g ((x * w + u) * (y + v)))
    rw [show x * y * w + x * (w * v) + y * u + u * v = (x * w + u) * (y + v) by ring]
  · have he : z - x * y ≠ 0 := sub_ne_zero.2 hz
    let e : Zq G × Zq G × Zq G ≃ Zq G × Zq G × Zq G :=
      { toFun := fun c => (x * c.2.2 + c.1, y + c.2.1,
          (x * c.2.2 + c.1) * (y + c.2.1) + (z - x * y) * c.2.2)
        invFun := fun a => (a.1 - x * ((a.2.2 - a.1 * a.2.1) / (z - x * y)), a.2.1 - y,
          (a.2.2 - a.1 * a.2.1) / (z - x * y))
        left_inv := fun c => by
          rcases c with ⟨u, v, w⟩
          simp only [Prod.mk.injEq]
          have : ((x * w + u) * (y + v) + (z - x * y) * w - (x * w + u) * (y + v)) /
              (z - x * y) = w := by
            rw [add_sub_cancel_left, mul_div_cancel_left₀ _ he]
          rw [this]
          refine ⟨by ring, by ring, rfl⟩
        right_inv := fun a => by
          rcases a with ⟨a, b, c⟩
          simp only [Prod.mk.injEq]
          refine ⟨by ring, by ring, ?_⟩
          rw [show x * ((c - a * b) / (z - x * y)) + (a - x * ((c - a * b) / (z - x * y))) = a
            by ring, show y + (b - y) = b by ring, mul_div_cancel₀ _ he]
          ring }
    rw [← prob_equiv e (fun a : Zq G × Zq G × Zq G => E (pw g a.1, pw g a.2.1, pw g a.2.2))]
    apply prob_congr
    rintro ⟨u, v, w⟩
    show E _ ↔ E (pw g (x * w + u), pw g (y + v),
      pw g ((x * w + u) * (y + v) + (z - x * y) * w))
    rw [show z * w + x * (w * v) + y * u + u * v = (x * w + u) * (y + v) + (z - x * y) * w
      by ring]

end CityElGamal

-- ===== Hybrid =====

namespace CityElGamal

open Finset

/-! ## generic simulation lemmas -/

lemma OComp.run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (f : α → OComp Q R β) (s : S) :
    (c.bind f).run O s = (f (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih => exact ih _ _

/-- a simulation by a handler agrees with a direct oracle, under a step invariant. -/
lemma OComp.run_sim {Q R Q' R' α S T U : Type} (h : S → Q → OComp Q' R' (R × S))
    (O : T → Q' → R' × T) (OH : U → Q → R × U) (Rel : U → S → T → Prop)
    (step : ∀ u s t q, Rel u s t →
      ((h s q).run O t).1.1 = (OH u q).1 ∧
        Rel (OH u q).2 ((h s q).run O t).1.2 ((h s q).run O t).2)
    (c : OComp Q R α) (u : U) (s : S) (t : T) (hr : Rel u s t) :
    ((OComp.sim h c s).run O t).1.1 = (c.run OH u).1 := by
  induction c generalizing u s t with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.sim, OComp.run_bind, OComp.run]
    obtain ⟨h1, h2⟩ := step u s t q hr
    rw [h1]
    exact ih _ _ _ _ h2

/-! ## the ideal hybrid oracle (key `k` independent of the KEM) -/

/-- Direct oracle for the hybrid game in which the challenge uses the key `k`. -/
def idealO (E : KEM) (D : DEM E.K) (qD : ℕ) (sk : E.SK) (c0s : E.C0) (k : E.K) (b : Bool) :
    Option (E.C0 × D.C1) × ℕ → HybQ E D → HybR E D × (Option (E.C0 × D.C1) × ℕ)
  | (none, v), .inl mm =>
    (.inl (some (c0s, D.enc k (if b then mm.2 else mm.1))),
      (some (c0s, D.enc k (if b then mm.2 else mm.1)), v))
  | (some c, v), .inl _ => (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then
      (.inr (if ch = some c then none
        else if c.1 = c0s then D.dec k c.2
        else (E.decap sk c.1).bind (fun k' => D.dec k' c.2)), (ch, v + 1))
    else (.inr none, (ch, v))

variable (E : KEM) (D : DEM E.K) (qD : ℕ)

/-- with the real encapsulated key and a correct KEM, the ideal oracle is the hybrid
CCA oracle. -/
lemma idealO_real (hE : E.Correct) (kc : E.KC) (rc : E.RC) (b : Bool) :
    idealO E D qD (E.keygen kc).2 (E.encap (E.keygen kc).1 rc).1
        (E.encap (E.keygen kc).1 rc).2 b =
      ccaO (hyb E D) qD (E.keygen kc).1 (E.keygen kc).2 rc b := by
  funext u q
  rcases u with ⟨ch, v⟩
  rcases q with mm | c
  · rcases ch with _ | c <;> rfl
  · simp only [idealO, ccaO]
    split_ifs with h1 h2 h3 <;> try rfl
    rw [h3, hE kc rc]; rfl

/-- the KEM reduction simulates the ideal oracle with key `k`. -/
lemma kemRed_run (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) (b : Bool) (ω : A.Ω)
    (pk : E.PK) (sk : E.SK) (c0s : E.C0) (k : E.K) :
    (((kemRed E D qD A b).comp ω (pk, c0s, k)).run (kemO E qD sk c0s) 0).1 =
      ((A.comp ω pk).run (idealO E D qD sk c0s k b) (none, 0)).1 := by
  simp only [kemRed, OComp.run_bind, OComp.run]
  refine OComp.run_sim _ _ _ (fun u s t => u = s ∧ t ≤ s.2) ?_ _ _ _ _ ⟨rfl, le_refl _⟩
  rintro u s t q ⟨rfl, ht⟩
  rcases u with ⟨ch, v⟩
  rcases q with mm | c
  · rcases ch with _ | c <;> exact ⟨rfl, rfl, ht⟩
  · simp only at ht
    by_cases hv : v < qD
    · by_cases h1 : ch = some c
      · simp [kemH, idealO, hv, h1, OComp.run]; omega
      · by_cases h2 : c.1 = c0s
        · simp [kemH, idealO, hv, h1, h2, OComp.run]; omega
        · have ht' : t < qD := lt_of_le_of_lt ht hv
          simp [kemH, idealO, hv, h1, h2, OComp.run, kemO, ht']
          omega
    · simp [kemH, idealO, hv, OComp.run]; exact ht

/-- the DEM reduction simulates the ideal oracle whose key is the DEM key. -/
lemma demRed_run (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) (b : Bool) (ω : A.Ω)
    (kc : E.KC) (rc : E.RC) (k : E.K) :
    (((demRed E D qD A).comp (ω, kc, rc) ()).run (demO D qD k b) (none, 0)).1 =
      ((A.comp ω (E.keygen kc).1).run
        (idealO E D qD (E.keygen kc).2 (E.encap (E.keygen kc).1 rc).1 k b) (none, 0)).1 := by
  simp only [demRed, OComp.run_bind, OComp.run]
  set c0s := (E.encap (E.keygen kc).1 rc).1
  refine OComp.run_sim _ _ _
    (fun u s t => u = s ∧ t.2 ≤ s.2 ∧
      (match s.1 with
        | none => t.1 = none
        | some c => c.1 = c0s ∧ t.1 = some c.2)) ?_ _ _ _ _ ⟨rfl, le_refl _, rfl⟩
  rintro u s t q ⟨rfl, ht, hm⟩
  rcases u with ⟨ch, v⟩
  rcases t with ⟨tc, tv⟩
  simp only at ht hm
  rcases q with mm | c
  · rcases ch with _ | c
    · subst hm
      simp [demH, OComp.run, demO, idealO, ht]
    · simp [demH, OComp.run, idealO, ht, hm]
  · by_cases hv : v < qD
    · by_cases h1 : ch = some c
      · subst h1
        simp only at hm
        simp [demH, idealO, hv, OComp.run, hm]; omega
      · by_cases h2 : c.1 = c0s
        · have ht' : tv < qD := lt_of_le_of_lt ht hv
          have hne : tc ≠ some c.2 := by
            intro htc
            rcases ch with _ | c'
            · simp only at hm; rw [hm] at htc; simp at htc
            · simp only at hm
              obtain ⟨hc1, hc2⟩ := hm
              rw [hc2] at htc
              apply h1
              have : c'.2 = c.2 := Option.some.inj htc
              rw [Prod.ext (hc1.trans h2.symm) this]
          rcases ch with _ | c' <;>
            simp_all [demH, idealO, OComp.run, demO] <;> omega
        · rcases ch with _ | c' <;>
            simp_all [demH, idealO, OComp.run] <;> omega
    · rcases ch with _ | c' <;> simp only [demH, idealO, hv, if_false, OComp.run] <;> simp_all

theorem hybrid_cca' (hE : E.Correct) (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) :
    advCCA (hyb E D) qD A ≤
      advKEM E qD (kemRed E D qD A false) + advKEM E qD (kemRed E D qD A true) +
        advDEM D qD (demRed E D qD A) := by
  rcases isEmpty_or_nonempty E.K with hK | hK
  · -- no keys: every game has no coins
    have h0 : ∀ kc rc, False := fun kc rc => hK.false (E.encap (E.keygen kc).1 rc).2
    have hKC : IsEmpty ((hyb E D).KC × (hyb E D).RC) := by
      constructor; rintro ⟨kc, rc⟩; exact h0 kc rc
    have : IsEmpty (A.Ω × (hyb E D).KC × (hyb E D).RC) := by
      constructor; rintro ⟨_, kc, rc⟩; exact h0 kc rc
    unfold advCCA
    simp only [prob_empty, sub_self, abs_zero]
    unfold advKEM advDEM
    positivity
  -- the four games
  set H : Bool → ℝ := fun b => prob (fun w => ccaOut (hyb E D) qD A b w = true)
  set R : Bool → ℝ := fun b => prob (fun w => kemOut E qD (kemRed E D qD A b) true w = true)
  have hH : ∀ b, prob (fun w => kemOut E qD (kemRed E D qD A b) false w = true) = H b := by
    intro b
    show _ = prob (fun w => ccaOut (hyb E D) qD A b w = true)
    rw [← prob_drop4 (δ := E.K) (fun w : A.Ω × E.KC × E.RC => ccaOut (hyb E D) qD A b w = true)]
    apply prob_congr
    rintro ⟨ω, kc, rc, k⟩
    have h := kemRed_run E D qD A b ω (E.keygen kc).1 (E.keygen kc).2
      (E.encap (E.keygen kc).1 rc).1 (E.encap (E.keygen kc).1 rc).2
    rw [idealO_real E D qD hE] at h
    simp only [kemOut, ccaOut, Bool.false_eq_true, if_false]
    rw [h]
  have hR : ∀ b, R b = prob (fun w => demOut D qD (demRed E D qD A) b w = true) := by
    intro b
    let e : (A.Ω × E.KC × E.RC) × E.K ≃ A.Ω × E.KC × E.RC × E.K :=
      { toFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
        invFun := fun q => ((q.1, q.2.1, q.2.2.1), q.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    show prob (fun w => kemOut E qD (kemRed E D qD A b) true w = true) = _
    refine (prob_equiv e (fun w => kemOut E qD (kemRed E D qD A b) true w = true)).symm.trans ?_
    apply prob_congr
    rintro ⟨⟨ω, kc, rc⟩, k⟩
    have h1 := kemRed_run E D qD A b ω (E.keygen kc).1 (E.keygen kc).2
      (E.encap (E.keygen kc).1 rc).1 k
    have h2 := demRed_run E D qD A b ω kc rc k
    simp only [kemOut, demOut, if_true, e, Equiv.coe_fn_mk]
    show (OComp.run _ ((kemRed E D qD A b).comp ω _) 0).1 = true ↔
      (OComp.run _ ((demRed E D qD A).comp (ω, kc, rc) ()) (none, 0)).1 = true
    rw [h1, h2]
  have hk : ∀ b, advKEM E qD (kemRed E D qD A b) = |H b - R b| := by
    intro b; unfold advKEM; rw [hH b]
  have hd : advDEM D qD (demRed E D qD A) = |R false - R true| := by
    unfold advDEM; rw [hR, hR]
  unfold advCCA
  rw [hk, hk, hd]
  show |H false - H true| ≤ _
  calc |H false - H true| = |(H false - R false) + (R false - R true) + (R true - H true)| := by
        ring_nf
    _ ≤ |H false - R false| + |R false - R true| + |R true - H true| := abs_add_three _ _ _
    _ = _ := by rw [abs_sub_comm (R true)]; ring

end CityElGamal

-- ===== Heg =====

namespace CityElGamal

open Finset

section Heg

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
variable (M : Type) [AddCommGroup M] [Fintype M] [DecidableEq M]

/-- logging oracle with a challenge pad function `f`. -/
def uO (h : G → M) (qH : ℕ) (Y : G) (f : M × M → M) :
    (Bool × ℕ) × List G → HQ G M → HR G M × ((Bool × ℕ) × List G)
  | ((false, v), L), .inl mm => (.inl (some (Y, f mm)), ((true, v), L))
  | ((true, v), L), .inl _ => (.inl none, ((true, v), L))
  | ((s, v), L), .inr X =>
    if v < qH then (.inr (h X), ((s, v + 1), L ++ [X])) else (.inr 0, ((s, v), L))

variable {M}

lemma simO_eq (h : G → M) (qH : ℕ) (Y : G) (c : M) :
    hegSimO M h qH Y c = uO M h qH Y (fun _ => c) := by
  funext s q
  rcases s with ⟨⟨_ | _, v⟩, L⟩ <;> rcases q with mm | X <;> rfl

lemma uO_after {α : Type} (h : G → M) (qH : ℕ) (Y : G) (f f' : M × M → M)
    (c : OComp (HQ G M) (HR G M) α) (v : ℕ) (L : List G) :
    c.run (uO M h qH Y f) ((true, v), L) = c.run (uO M h qH Y f') ((true, v), L) := by
  induction c generalizing v L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | X
    · exact ih _ _ _
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _
      · exact ih _ _ _

lemma uO_chal {α : Type} (h : G → M) (qH : ℕ) (Y : G) (m : M × M → M)
    (P : α × ((Bool × ℕ) × List G) → Prop)
    (c : OComp (HQ G M) (HR G M) α) (v : ℕ) (L : List G) :
    prob (fun ρ : M => P (c.run (uO M h qH Y (fun mm => ρ + m mm)) ((false, v), L))) =
      prob (fun c' : M => P (c.run (uO M h qH Y (fun _ => c')) ((false, v), L))) := by
  induction c generalizing v L with
  | ret a => rfl
  | query q k ih =>
    rcases q with mm | X
    · simp only [OComp.run, uO]
      simp_rw [uO_after h qH Y _ (fun _ => (0 : M))]
      exact prob_equiv (Equiv.addRight (m mm))
        (fun c' : M => P ((k (.inl (some (Y, c')))).run (uO M h qH Y (fun _ => (0 : M)))
          ((true, v), L)))
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _
      · exact ih _ _ _

lemma uO_mono {α : Type} (h : G → M) (qH : ℕ) (Y : G) (f : M × M → M)
    (c : OComp (HQ G M) (HR G M) α) (s : Bool × ℕ) (L : List G) (z : G) (hz : z ∈ L) :
    z ∈ (c.run (uO M h qH Y f) (s, L)).2.2 := by
  induction c generalizing s L with
  | ret a => exact hz
  | query q k ih =>
    rcases s with ⟨_ | _, v⟩ <;> rcases q with mm | X
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz
    · exact ih _ _ _ hz
    · simp only [OComp.run, uO]
      split_ifs
      · exact ih _ _ _ (List.mem_append_left _ hz)
      · exact ih _ _ _ hz

lemma uO_len {α : Type} (h : G → M) (qH : ℕ) (Y : G) (f : M × M → M)
    (c : OComp (HQ G M) (HR G M) α) (s : Bool) (v : ℕ) (L : List G)
    (h1 : L.length ≤ v) (h2 : v ≤ qH) :
    (c.run (uO M h qH Y f) ((s, v), L)).2.2.length ≤ qH := by
  induction c generalizing s v L with
  | ret a => exact h1.trans h2
  | query q k ih =>
    rcases s with _ | _ <;> rcases q with mm | X
    · exact ih _ _ _ _ h1 h2
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ _ (by simp; omega) (by omega)
      · exact ih _ _ _ _ h1 h2
    · exact ih _ _ _ _ h1 h2
    · simp only [OComp.run, uO]
      split_ifs with hv
      · exact ih _ _ _ _ (by simp; omega) (by omega)
      · exact ih _ _ _ _ h1 h2

/-- identical until the ideal run queries `Z`. -/
lemma heg_couple {α : Type} (g : G) (h : G → M) (qH : ℕ) (pk : G) (r : Zq G) (b : Bool)
    (ρ : M) (c : OComp (HQ G M) (HR G M) α) (s : Bool) (v : ℕ) (L : List G) :
    (c.run (hegO M g (Function.update h (pw pk r) ρ) qH pk r b) (s, v)).1 =
        (c.run (uO M h qH (pw g r) (fun mm => ρ + if b then mm.2 else mm.1)) ((s, v), L)).1 ∨
      pw pk r ∈
        (c.run (uO M h qH (pw g r) (fun mm => ρ + if b then mm.2 else mm.1)) ((s, v), L)).2.2 := by
  induction c generalizing s v L with
  | ret a => exact Or.inl rfl
  | query q k ih =>
    rcases q with mm | X
    · rcases s with _ | _
      · simp only [OComp.run, hegO, uO, Function.update_self]
        exact ih _ _ _ _
      · exact ih _ _ _ _
    · simp only [OComp.run, hegO, uO]
      by_cases hv : v < qH
      · simp only [hv, if_true]
        by_cases hX : X = pw pk r
        · subst hX
          exact Or.inr (uO_mono h qH _ _ _ _ _ _ (List.mem_append_right _ (List.mem_singleton_self _)))
        · rw [Function.update_of_ne hX]
          exact ih _ _ _ _
      · simp only [hv, if_false]
        exact ih _ _ _ _

/-- resampling `h` at one point. -/
lemma prob_update {Ω : Type} [Fintype Ω] (z : Ω → G) (Q : Ω × (G → M) → Prop) :
    prob (fun p : Ω × (G → M) × M => Q (p.1, Function.update p.2.1 (z p.1) p.2.2)) =
      prob Q := by
  let e : Ω × (G → M) × M ≃ Ω × (G → M) × M :=
    { toFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      invFun := fun p => (p.1, Function.update p.2.1 (z p.1) p.2.2, p.2.1 (z p.1))
      left_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp
      right_inv := fun p => by
        rcases p with ⟨o, h, a⟩
        simp }
  rw [← prob_drop_last (γ := M) Q]
  exact prob_equiv e (fun p => Q (p.1, p.2.1))

abbrev Pre (G : Type) [Fintype G] (A : OAdv G (HQ G M) (HR G M) Bool) :=
  A.Ω × Zq G × Zq G

/-- ideal run: hash answers by `h`, challenge pad `ρ + m_b`. -/
def idealRun (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) (b : Bool)
    (w : Pre G A × (G → M) × M) : Bool × ((Bool × ℕ) × List G) :=
  (A.comp w.1.1 (pw g w.1.2.1)).run
    (uO M w.2.1 qH (pw g w.1.2.2) (fun mm => w.2.2 + if b then mm.2 else mm.1)) ((false, 0), [])

/-- the reduction's run, with challenge `(g^r, c)`. -/
def simRun (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool)
    (w : Pre G A × (G → M) × M) : Bool × ((Bool × ℕ) × List G) :=
  (A.comp w.1.1 (pw g w.1.2.1)).run (uO M w.2.1 qH (pw g w.1.2.2) (fun _ => w.2.2))
    ((false, 0), [])

lemma ideal_sim (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) (b : Bool)
    (P : Pre G A × (G → M) → Bool × ((Bool × ℕ) × List G) → Prop) :
    prob (fun w : Pre G A × (G → M) × M => P (w.1, w.2.1) (idealRun g qH A b w)) =
      prob (fun w : Pre G A × (G → M) × M => P (w.1, w.2.1) (simRun g qH A w)) := by
  let e : (Pre G A × (G → M)) × M ≃ Pre G A × (G → M) × M :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun q => ((q.1, q.2.1), q.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← prob_equiv e, ← prob_equiv e (fun w => P (w.1, w.2.1) (simRun g qH A w)),
    prob_prod, prob_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact uO_chal a.2 qH (pw g a.1.2.2) (fun mm => if b then mm.2 else mm.1) (P a)
    (A.comp a.1.1 (pw g a.1.2.1)) 0 []

theorem heg_cpa' (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) :
    advHEG M g qH A ≤ 2 * qH * advCDH g (hegRed M qH A) := by
  let Z : Pre G A → G := fun p => pw (pw g p.2.1) p.2.2
  -- step 1: real games with resampled oracle
  have hreal : ∀ b, prob (fun w => hegOut M g qH A b w = true) =
      prob (fun w : Pre G A × (G → M) × M =>
        ((A.comp w.1.1 (pw g w.1.2.1)).run
          (hegO M g (Function.update w.2.1 (Z w.1) w.2.2) qH (pw g w.1.2.1) w.1.2.2 b)
          (false, 0)).1 = true) := by
    intro b
    let Q : Pre G A × (G → M) → Prop := fun q =>
      ((A.comp q.1.1 (pw g q.1.2.1)).run (hegO M g q.2 qH (pw g q.1.2.1) q.1.2.2 b)
        (false, 0)).1 = true
    let e : A.Ω × Zq G × Zq G × (G → M) ≃ Pre G A × (G → M) :=
      { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
        invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (prob_equiv e Q).trans (prob_update Z Q).symm
  -- step 2: identical until bad
  have hbad : ∀ b, |prob (fun w => hegOut M g qH A b w = true) -
      prob (fun w => (idealRun g qH A b w).1 = true)| ≤
      prob (fun w => Z w.1 ∈ (idealRun g qH A b w).2.2) := by
    intro b
    rw [hreal b]
    apply abs_prob_sub_le
    · intro w hw
      rcases heg_couple g w.2.1 qH (pw g w.1.2.1) w.1.2.2 b w.2.2 (A.comp w.1.1 (pw g w.1.2.1))
        false 0 [] with h | h
      · left; unfold idealRun; rw [← h]; exact hw
      · right; exact h
    · intro w hw
      rcases heg_couple g w.2.1 qH (pw g w.1.2.1) w.1.2.2 b w.2.2 (A.comp w.1.1 (pw g w.1.2.1))
        false 0 [] with h | h
      · left; rw [h]; exact hw
      · right; exact h
  -- step 3: ideal games coincide with the reduction's run
  have hout : ∀ b, prob (fun w => (idealRun g qH A b w).1 = true) =
      prob (fun w => (simRun g qH A w).1 = true) := fun b =>
    ideal_sim g qH A b (fun _ r => r.1 = true)
  have hb : ∀ b, prob (fun w => Z w.1 ∈ (idealRun g qH A b w).2.2) =
      prob (fun w => Z w.1 ∈ (simRun g qH A w).2.2) := fun b =>
    ideal_sim g qH A b (fun a r => Z a.1 ∈ r.2.2)
  -- step 4: guessing the query
  have hguess : prob (fun w => Z w.1 ∈ (simRun g qH A w).2.2) ≤
      qH * advCDH g (hegRed M qH A) := by
    unfold advCDH
    let e : (Pre G A × (G → M) × M) × Fin qH ≃ (hegRed M qH A).Ω × Zq G × Zq G :=
      { toFun := fun p => ((p.1.1.1, p.1.2.1, p.1.2.2, p.2), p.1.1.2.1, p.1.1.2.2)
        invFun := fun q => (((q.1.1, q.2.1, q.2.2), q.1.2.1, q.1.2.2.1), q.1.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply prob_guess qH e
    intro w hw
    have hlen := uO_len w.2.1 qH (pw g w.1.2.2) (fun _ => w.2.2) (A.comp w.1.1 (pw g w.1.2.1))
      false 0 [] (by simp) (Nat.zero_le _)
    obtain ⟨n, hn, hZ⟩ := List.getElem_of_mem hw
    refine ⟨⟨n, lt_of_lt_of_le hn hlen⟩, ?_⟩
    show (((A.comp w.1.1 (pw g w.1.2.1)).run (hegSimO M w.2.1 qH (pw g w.1.2.2) w.2.2)
      ((false, 0), [])).2.2[n]?).getD 1 = pw g (w.1.2.1 * w.1.2.2)
    rw [simO_eq]
    change ((simRun g qH A w).2.2[n]?).getD 1 = _
    rw [List.getElem?_eq_getElem hn, hZ, pw_mul]
    rfl
  -- step 5: combine
  unfold advHEG
  have h0 := hbad false
  have h1 := hbad true
  rw [hout, hb] at h0 h1
  set I := prob (fun w => (simRun g qH A w).1 = true)
  set B := prob (fun w => Z w.1 ∈ (simRun g qH A w).2.2)
  calc |prob (fun w => hegOut M g qH A false w = true) -
        prob (fun w => hegOut M g qH A true w = true)|
      ≤ |prob (fun w => hegOut M g qH A false w = true) - I| +
          |I - prob (fun w => hegOut M g qH A true w = true)| := abs_sub_le _ _ _
    _ ≤ B + B := by rw [abs_sub_comm I]; exact add_le_add h0 h1
    _ ≤ 2 * qH * advCDH g (hegRed M qH A) := by linarith

end Heg

end CityElGamal

-- ===== solution =====
open CityElGamal in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G)
    (hp : (Fintype.card G).Prime) (x y z : Zq G) (E : G × G × G → Prop) :
    prob (fun c : Zq G × Zq G × Zq G =>
        E (ddhRerand g (pw g x) (pw g y) (pw g z) c.1 c.2.1 c.2.2)) =
      if z = x * y then
        prob (fun a : Zq G × Zq G => E (pw g a.1, pw g a.2, pw g (a.1 * a.2)))
      else
        prob (fun a : Zq G × Zq G × Zq G => E (pw g a.1, pw g a.2.1, pw g a.2.2)) :=
  ddh_rsr' g hp x y z E
