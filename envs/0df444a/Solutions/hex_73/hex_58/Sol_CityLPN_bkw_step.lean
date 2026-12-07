-- Prove2me | solution 1 for CityLPN.bkw_step
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:39:21.323611+00:00
-- url     : https://prove2.me/submissions/0030d220-8ba0-4b6c-b164-83f6b497221a

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPNAux
open CityLPN

theorem prob_def {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_def, Finset.sum_boole]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_def]; positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_def]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact h ω hω)

theorem prob_or_le {Ω : Type*} [Fintype Ω] {E F G : Ω → Prop} (h : ∀ ω, E ω → F ω ∨ G ω) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_def, prob_def, prob_def, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter F ∪ Finset.univ.filter G).card :=
    Finset.card_le_card (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
      exact h ω hω)
  exact_mod_cast h1.trans (Finset.card_union_le _ _)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {E : Ω → Prop}
    {E' : Ω' → Prop} (h : ∀ ω, E ω ↔ E' (e ω)) : prob E = prob E' :=
  (prob_congr h).trans (prob_equiv e E')

theorem prob_and_indep {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun w : α × β => E w.1 ∧ F w.2) = prob E * prob F := by
  classical
  rw [prob_def, prob_def, prob_def]
  have : (Finset.univ.filter fun w : α × β => E w.1 ∧ F w.2) =
      (Finset.univ.filter E) ×ˢ (Finset.univ.filter F) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  classical
  rw [prob_def]
  simp

theorem prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  have := prob_and_indep E (fun _ : β => True)
  rw [prob_true, mul_one] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (F : β → Prop) :
    prob (fun w : α × β => F w.2) = prob F := by
  have := prob_and_indep (fun _ : α => True) F
  rw [prob_true, one_mul] at this
  rw [← this]; exact prob_congr (by simp)

theorem prob_snd_le {α β : Type*} [Fintype α] [Fintype β] (F : β → Prop) :
    prob (fun w : α × β => F w.2) ≤ prob F := by
  have := prob_and_indep (fun _ : α => True) F
  have h2 : prob (fun w : α × β => F w.2) = prob (fun _ : α => True) * prob F := by
    rw [← this]; exact prob_congr (by simp)
  rw [h2]
  exact mul_le_of_le_one_left (prob_nonneg _) (prob_le_one _)

/-- If every slice has probability at most `p`, so does the whole event. -/
theorem prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (p : ℝ)
    (hp : 0 ≤ p) (h : ∀ a, prob (fun b => E (a, b)) ≤ p) : prob E ≤ p := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card β) with hβ | hβ
  · simp [hβ, hp]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · simp [hα, hp]
  have hβ' : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  rw [div_le_iff₀ (by positivity)]
  have h' : ∀ a, (∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ p * Fintype.card β := by
    intro a
    have := h a
    rw [prob_eq_sum, div_le_iff₀ hβ'] at this
    exact this
  calc (∑ a, ∑ b, if E (a, b) then (1 : ℝ) else 0) ≤ ∑ _a : α, p * Fintype.card β :=
        Finset.sum_le_sum (fun a _ => h' a)
    _ = p * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### Characters of `ZMod 2` -/

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_ne_zero (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem zmod2_neg (x : ZMod 2) : -x = x := by revert x; decide

theorem zmod2_sub (x y : ZMod 2) : x - y = x + y := by revert x y; decide

noncomputable def chi (x : ZMod 2) : ℝ := if x = 1 then -1 else 1

theorem chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have h2 : ((1 : ZMod 2) + 1 = 1) = False := by simp
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [chi, h2]

theorem chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem ind_eq_chi (x : ZMod 2) : (if x = 1 then (1 : ℝ) else 0) = (1 - chi x) / 2 := by
  unfold chi; split_ifs <;> norm_num

/-- The bias `E[(-1)^X]` of a bit. -/
noncomputable def bias {Ω : Type*} [Fintype Ω] (X : Ω → ZMod 2) : ℝ :=
  (∑ ω, chi (X ω)) / (Fintype.card Ω : ℝ)

theorem prob_eq_bias {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    prob (fun ω => X ω = 1) = (1 - bias X) / 2 := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_sum, bias]
  simp_rw [ind_eq_chi]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem bias_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ZMod 2) :
    bias X = 1 - 2 * prob (fun ω => X ω = 1) := by
  rw [prob_eq_bias]; ring

theorem bias_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    (X : ∀ i, Ω i → ZMod 2) :
    bias (fun ω : ∀ i, Ω i => ∑ i, X i (ω i)) = ∏ i, bias (X i) := by
  unfold bias
  have hχ : ∀ ω : ∀ i, Ω i, chi (∑ i, X i (ω i)) = ∏ i, chi (X i (ω i)) :=
    fun ω => chi_sum _ _
  simp_rw [hχ]
  rw [Finset.prod_div_distrib, Fintype.card_pi, Nat.cast_prod, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem bias_prod_add {α β : Type*} [Fintype α] [Fintype β] (X : α → ZMod 2) (Y : β → ZMod 2) :
    bias (fun w : α × β => X w.1 + Y w.2) = bias X * bias Y := by
  unfold bias
  simp_rw [chi_add]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm,
    Finset.sum_mul_sum]

theorem bias_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (X : Ω' → ZMod 2) :
    bias (fun ω => X (e ω)) = bias X := by
  unfold bias
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun ω' => chi (X ω'))]

theorem bias_of_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') {X : Ω → ZMod 2}
    {X' : Ω' → ZMod 2} (h : ∀ ω, X ω = X' (e ω)) : bias X = bias X' := by
  have : X = fun ω => X' (e ω) := funext h
  rw [this, bias_equiv]

theorem bias_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (Y : β → ZMod 2) :
    bias (fun w : α × β => Y w.2) = bias Y := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold bias
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_mul_left _ _ hc]

/-! ### Noise -/

theorem bias_bit (N : Noise) : bias N.bit = 1 - 2 * N.rate := by
  rw [bias_eq]; rfl

theorem bias_bit_mul (N : Noise) :
    bias (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2) = 1 - 2 * N.rate ^ 2 := by
  rw [bias_eq]
  have : prob (fun c : N.NC × N.NC => N.bit c.1 * N.bit c.2 = 1) = N.rate * N.rate := by
    unfold Noise.rate
    rw [← prob_and_indep]
    apply prob_congr
    intro c
    generalize N.bit c.1 = x
    generalize N.bit c.2 = y
    revert x y; decide
  rw [this]; ring

end CityLPNAux

namespace CityLPNAux
open CityLPN

theorem prob_diag {α : Type*} [Fintype α] [DecidableEq α] :
    prob (fun p : α × α => p.1 = p.2) = 1 / (Fintype.card α : ℝ) := by
  rw [prob_eq_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · have : (Fintype.card α : ℝ) ≠ 0 := by positivity
    field_simp

/-- The shear `((u,x,c),(u',x',c')) ↦ ((u,u'),((x+x',(c,c')),x'))`. -/
def bkwEquiv (U X C : Type) [Add X] (hX : ∀ x y : X, x + y + y = x) :
    ((U × X × C) × (U × X × C)) ≃ ((U × U) × ((X × (C × C)) × X)) where
  toFun w := ((w.1.1, w.2.1), ((w.1.2.1 + w.2.2.1, (w.1.2.2, w.2.2.2)), w.2.2.1))
  invFun p := ((p.1.1, p.2.1.1 + p.2.2, p.2.1.2.1), (p.1.2, p.2.2, p.2.1.2.2))
  left_inv w := by
    obtain ⟨⟨u, x, c⟩, ⟨u', x', c'⟩⟩ := w
    simp [hX]
  right_inv p := by
    obtain ⟨⟨u, u'⟩, ⟨⟨v, c, c'⟩, x'⟩⟩ := p
    simp [hX]

end CityLPNAux

open CityLPN CityLPNAux in
theorem solution (N : Noise) {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁]
    [DecidableEq κ₂] (s₁ : κ₁ → ZMod 2) (s₂ : κ₂ → ZMod 2)
    (T : (κ₂ → ZMod 2) → ZMod 2 → Prop) :
    (N.xor N).rate = 2 * N.rate * (1 - N.rate) ∧
    prob (fun w : ((κ₁ → ZMod 2) × (κ₂ → ZMod 2) × N.NC) ×
        ((κ₁ → ZMod 2) × (κ₂ → ZMod 2) × N.NC) =>
        w.1.1 = w.2.1 ∧
          T (w.1.2.1 + w.2.2.1) (bkwLabel N s₁ s₂ w.1 + bkwLabel N s₁ s₂ w.2)) =
      (1 / 2 : ℝ) ^ Fintype.card κ₁ *
        prob (fun v : (κ₂ → ZMod 2) × (N.xor N).NC =>
          T v.1 (v.1 ⬝ᵥ s₂ + (N.xor N).bit v.2)) := by
  constructor
  · have h : (N.xor N).rate = prob (fun c : N.NC × N.NC => N.bit c.1 + N.bit c.2 = 1) := rfl
    rw [h, prob_eq_bias, bias_prod_add, bias_bit]
    ring
  · have hX : ∀ x y : κ₂ → ZMod 2, x + y + y = x := by
      intro x y; ext i; simp [add_assoc, zmod2_add_self]
    rw [prob_of_equiv (bkwEquiv (κ₁ → ZMod 2) (κ₂ → ZMod 2) N.NC hX)
      (E' := fun p => p.1.1 = p.1.2 ∧
        T p.2.1.1 (p.2.1.1 ⬝ᵥ s₂ + (N.bit p.2.1.2.1 + N.bit p.2.1.2.2)))]
    · rw [prob_and_indep (fun p : (κ₁ → ZMod 2) × (κ₁ → ZMod 2) => p.1 = p.2)
        (fun q : ((κ₂ → ZMod 2) × (N.NC × N.NC)) × (κ₂ → ZMod 2) =>
          T q.1.1 (q.1.1 ⬝ᵥ s₂ + (N.bit q.1.2.1 + N.bit q.1.2.2))),
        prob_diag,
        prob_fst (fun q : (κ₂ → ZMod 2) × (N.NC × N.NC) =>
          T q.1 (q.1 ⬝ᵥ s₂ + (N.bit q.2.1 + N.bit q.2.2)))]
      congr 1
      simp [ZMod.card]
    · rintro ⟨⟨u, x, c⟩, ⟨u', x', c'⟩⟩
      simp only [bkwEquiv, Equiv.coe_fn_mk]
      apply and_congr_right
      intro h
      subst h
      have e : bkwLabel N s₁ s₂ (u, x, c) + bkwLabel N s₁ s₂ (u, x', c') =
          (x + x') ⬝ᵥ s₂ + (N.bit c + N.bit c') := by
        simp only [bkwLabel, add_dotProduct]
        have := zmod2_add_self (u ⬝ᵥ s₁)
        linear_combination this
      rw [e]
