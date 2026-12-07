-- Prove2me | solution 1 for CityROM.merkle_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:34.297022+00:00
-- url     : https://prove2.me/submissions/6f4b51fd-103b-4735-9d28-2ad43221e71a

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

open Classical

/-- Real indicator. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_sub_le (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  unfold ind; split_ifs <;> simp_all
lemma ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then (1:ℝ) else 0 := by
  by_cases h : p <;> simp [ind, h]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  rw [prob_eq_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc (∑ ω, ind (E ω)) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
      _ = Fintype.card Ω := by simp

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  rw [prob_eq_sum, prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_mono (h ω))
    (Nat.cast_nonneg _)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_or_le _ _)
    (Nat.cast_nonneg _)

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E - prob F ≤ prob (fun ω => E ω ∧ ¬ F ω) := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_sub_le _ _)
    (Nat.cast_nonneg _)

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Prop) :
    prob (fun _ : Ω => p) = ind p := by
  rw [prob_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

/-- Average of values bounded by `c` is bounded by `c`. -/
lemma avg_le {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) :
    (∑ a, f a) / Fintype.card α ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc (∑ a, f a) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by simp [mul_comm]

lemma prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => E (a, b)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]; exact avg_le _ c hc h

/-- Splitting a uniform function at one coordinate. -/
lemma sum_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (g : (I → R) → ℝ) (hg : ∀ f w, g (Function.update f i w) = g f) (v : R) :
    ∑ f : I → R, ind (f i = v) * g f = (∑ f : I → R, g f) / Fintype.card R := by
  have key : ∀ v', ∑ f : I → R, ind (f i = v') * g f = ∑ f : I → R, ind (f i = v) * g f := by
    intro v'
    let φ : (I → R) ≃ (I → R) :=
      { toFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        invFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← Equiv.sum_comp φ]
    apply Finset.sum_congr rfl
    intro f _
    simp only [φ, Equiv.coe_fn_mk, Function.update_self, hg]
    congr 1
    apply ind_congr
    constructor
    · intro h
      have := congrArg (Equiv.swap v v') h
      simpa using this
    · intro h; rw [h]; simp
  have hsum : ∑ f : I → R, g f = ∑ v' : R, ∑ f : I → R, ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : R, ind (f i = v') = 1 := by
      unfold ind
      rw [Finset.sum_ite_eq]; simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card R : ℝ) ≠ 0 := by
    haveI : Nonempty R := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := R))
  field_simp

lemma prob_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (G : (I → R) → R → Prop) (hG : ∀ f w v, G (Function.update f i w) v ↔ G f v) :
    prob (fun f => G f (f i)) = (∑ v, prob (fun f => G f v)) / Fintype.card R := by
  simp only [prob_eq_sum]
  have h1 : ∀ f : I → R, ind (G f (f i)) = ∑ v : R, ind (f i = v) * ind (G f v) := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [fun v => sum_split i (fun f => ind (G f v)) (fun f w => ind_congr (hG f w v)) v]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

lemma sum_ind_le_card {R : Type} [Fintype R] [DecidableEq R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : (∑ v : R, ind (P v)) ≤ s.card := by
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        simp only [ind_eq_ite]; simp

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section MCor

lemma prob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (A : ι → Ω → Prop) :
    prob (fun w => ∃ p, A p w) ≤ ∑ p, prob (A p) := by
  simp only [prob_eq_sum, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : ∃ p, A p w
  · obtain ⟨p, hp⟩ := h
    rw [ind_of ⟨p, hp⟩]
    calc (1 : ℝ) = ind (A p w) := (ind_of hp).symm
      _ ≤ ∑ p, ind (A p w) :=
        Finset.single_le_sum (f := fun p => ind (A p w)) (fun _ _ => ind_nonneg _) (Finset.mem_univ p)
  · rw [ind_of_not h]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _

lemma bonf_point {ι : Type*} [Fintype ι] (a : ι → Prop) :
    ∑ p, ind (a p) - (1 / 2) * ∑ p, ∑ p', ind (p ≠ p' ∧ a p ∧ a p') ≤ ind (∃ p, a p) := by
  have hK : ∑ p, ind (a p) = ((Finset.univ.filter a).card : ℝ) := by
    simp only [ind_eq_ite]; rw [Finset.sum_boole]
  have hpair : ∀ p p', ind (p ≠ p' ∧ a p ∧ a p') = ind (a p) * ind (a p') - ind (p = p') * ind (a p) := by
    intro p p'
    by_cases e : p = p'
    · subst e; by_cases hp : a p <;> simp [ind, hp]
    · by_cases hp : a p <;> by_cases hp' : a p' <;> simp [ind, hp, hp', e]
  have hdouble : ∑ p, ∑ p', ind (p ≠ p' ∧ a p ∧ a p') =
      (∑ p, ind (a p)) * (∑ p, ind (a p)) - ∑ p, ind (a p) := by
    simp only [hpair, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_eq_single p]
    · simp [ind]
    · intro b _ hb; simp [ind_of_not (Ne.symm hb)]
    · simp
  rw [hdouble, hK]
  set m := (Finset.univ.filter a).card
  by_cases h : ∃ p, a p
  · rw [ind_of h]
    have hm : 1 ≤ m := by
      obtain ⟨p, hp⟩ := h
      exact Finset.card_pos.mpr ⟨p, by simp [hp]⟩
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · have : m = 1 := by omega
      rw [this]; norm_num
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h2
      nlinarith
  · have : m = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp; exact h ⟨p, hp⟩
    rw [this, ind_of_not h]; norm_num

lemma bonf {Ω ι : Type*} [Fintype Ω] [Fintype ι] (A : ι → Ω → Prop) :
    ∑ p, prob (A p) - (1 / 2) * ∑ p, ∑ p', prob (fun w => p ≠ p' ∧ A p w ∧ A p' w) ≤
      prob (fun w => ∃ p, A p w) := by
  simp only [prob_eq_sum, ← Finset.sum_div]
  have e1 : ∑ p, ∑ w, ind (A p w) = ∑ w, ∑ p, ind (A p w) := Finset.sum_comm
  have e2 : ∑ p, ∑ p', ∑ w, ind (p ≠ p' ∧ A p w ∧ A p' w) =
      ∑ w, ∑ p, ∑ p', ind (p ≠ p' ∧ A p w ∧ A p' w) := by
    calc _ = ∑ p, ∑ w, ∑ p', ind (p ≠ p' ∧ A p w ∧ A p' w) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [e1, e2, mul_div_assoc', ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun w _ => bonf_point (fun p => A p w)

variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

lemma one_point {n : ℕ} [Nonempty D] (a : Fin n) (u : D) :
    prob (fun f : Fin n → D => f a = u) = 1 / Fintype.card D := by
  rw [prob_split (I := Fin n) (R := D) a (fun _ v => v = u) (fun _ _ _ => Iff.rfl)]
  simp only [prob_const]
  congr 1
  simp [ind_eq_ite]

lemma two_point {n : ℕ} [Nonempty D] (a a' : Fin n) (h : a ≠ a') (u u' : D) :
    prob (fun f : Fin n → D => f a = u ∧ f a' = u') = 1 / (Fintype.card D : ℝ) ^ 2 := by
  rw [prob_split (I := Fin n) (R := D) a (fun f v => v = u ∧ f a' = u')
    (fun f w v => by simp [Function.update_of_ne (Ne.symm h)])]
  rw [Finset.sum_eq_single u]
  · simp only [true_and]
    rw [one_point a' u']; ring
  · intro v _ hv
    rw [prob_eq_sum]; simp [hv, ind_of_not]
  · simp

lemma prob_drop {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty γ]
    (E : α → β → Prop) :
    prob (fun w : α × β × γ => E w.1 w.2.1) = prob (fun w : α × β => E w.1 w.2) := by
  rw [← prob_equiv (Equiv.prodAssoc α β γ), prob_prod]
  simp only [Equiv.prodAssoc_apply, prob_const]
  rw [prob_eq_sum]

theorem merkle_correct_proof (D R : Type) [Fintype D] [Fintype R] [DecidableEq D]
    [DecidableEq R] [Nonempty R] (n : ℕ) :
    (n : ℝ) ^ 2 / Fintype.card D - (n : ℝ) ^ 4 / (2 * (Fintype.card D : ℝ) ^ 2) -
        (n : ℝ) ^ 2 / Fintype.card R ≤ mpCorrect D R n := by
  unfold mpCorrect
  rcases isEmpty_or_nonempty D with hD | hD
  · have : Fintype.card D = 0 := Fintype.card_eq_zero
    simp only [this, Nat.cast_zero, div_zero, zero_sub]
    have := prob_nonneg (fun w : (Fin n → D) × (Fin n → D) × (D → R) => mpAgree w.2.2 w.1 w.2.1)
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 / Fintype.card R := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero]
    linarith
  set N := Fintype.card D
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  let Ω := (Fin n → D) × (Fin n → D) × (D → R)
  let A : Fin n × Fin n → Ω → Prop := fun p w => w.1 p.1 = w.2.1 p.2
  let FM : Ω → Prop := fun w => ∃ p : Fin n × Fin n,
    w.1 p.1 ≠ w.2.1 p.2 ∧ w.2.2 (w.1 p.1) = w.2.2 (w.2.1 p.2)
  -- agreement
  have hagree : ∀ w : Ω, (∃ p, A p w) ∧ ¬ FM w → mpAgree w.2.2 w.1 w.2.1 := by
    rintro ⟨x, y, H⟩ ⟨⟨⟨i0, j0⟩, h0⟩, hF⟩
    simp only [A] at h0
    simp only [FM, not_exists, not_and] at hF
    unfold mpAgree mpMatch
    cases hj : (List.finRange n).find?
        (fun j => (List.finRange n).any (fun i => decide (mpMsg H x i = H (y j)))) with
    | none =>
      exfalso
      rw [List.find?_eq_none] at hj
      apply hj j0 (List.mem_finRange _)
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨i0, List.mem_finRange _, by simp [mpMsg, h0]⟩
    | some j =>
      have hjp := List.find?_some hj
      simp only [List.any_eq_true, decide_eq_true_eq] at hjp
      obtain ⟨i1, _, hi1⟩ := hjp
      cases hi : (List.finRange n).find? (fun i => decide (mpMsg H x i = H (y j))) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at hi
        exact hi i1 (List.mem_finRange _) (by simpa using hi1)
      | some i =>
        have hip := List.find?_some hi
        simp only [mpMsg] at hip
        refine ⟨(i, j), by simp [hi], ?_⟩
        by_contra hne
        exact hF (i, j) hne (of_decide_eq_true hip)
  -- false matches
  have hFM : prob FM ≤ (n : ℝ) ^ 2 / Fintype.card R := by
    refine le_trans (prob_exists_le _) ?_
    have each : ∀ p : Fin n × Fin n, prob (fun w : Ω =>
        w.1 p.1 ≠ w.2.1 p.2 ∧ w.2.2 (w.1 p.1) = w.2.2 (w.2.1 p.2)) ≤ 1 / Fintype.card R := by
      intro p
      apply prob_prod_le _ _ (by positivity); intro x
      apply prob_prod_le _ _ (by positivity); intro y
      simp only
      rw [prob_split (I := D) (R := R) (x p.1) (fun H v => x p.1 ≠ y p.2 ∧ v = H (y p.2))
        (fun H w v => by
          by_cases e : x p.1 = y p.2
          · simp [e]
          · simp [Function.update_of_ne (Ne.symm e), e])]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc ∑ v, prob (fun H : D → R => x p.1 ≠ y p.2 ∧ v = H (y p.2))
          ≤ ∑ v, prob (fun H : D → R => H (y p.2) = v) :=
            Finset.sum_le_sum fun v _ => prob_mono fun H h => h.2.symm
        _ = 1 := by
            simp only [prob_eq_sum, ← Finset.sum_div]
            rw [Finset.sum_comm]
            have : ∀ H : D → R, ∑ v : R, ind (H (y p.2) = v) = 1 := by
              intro H; simp [ind_eq_ite]
            simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            have : (Fintype.card (D → R) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
            field_simp
    refine le_trans (Finset.sum_le_sum fun p _ => each p) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [mul_one_div, sq]
  -- true matches: singles
  have hS : ∀ p : Fin n × Fin n, prob (A p) = 1 / N := by
    intro p
    simp only [A]
    have hd := prob_drop (γ := D → R) (fun (x y : Fin n → D) => x p.1 = y p.2)
    rw [hd, prob_prod]
    have hx : ∀ x : Fin n → D, prob (fun y : Fin n → D => x p.1 = y p.2) = 1 / N := by
      intro x; rw [prob_congr (fun y => eq_comm), one_point]
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (Fin n → D) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  -- pairs
  have hP : ∀ p p' : Fin n × Fin n,
      prob (fun w : Ω => p ≠ p' ∧ A p w ∧ A p' w) ≤ 1 / (N : ℝ) ^ 2 := by
    intro p p'
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
    by_cases e : p = p'
    · rw [prob_eq_sum]; simp [e, ind_of_not]
    · refine le_trans (prob_mono (F := fun w : Ω => A p w ∧ A p' w) (fun w h => h.2)) ?_
      simp only [A]
      have hd := prob_drop (γ := D → R)
        (fun (x y : Fin n → D) => x p.1 = y p.2 ∧ x p'.1 = y p'.2)
      rw [hd]
      by_cases hj : p.2 = p'.2
      · have hi : p.1 ≠ p'.1 := fun hi => e (Prod.ext hi hj)
        rw [← prob_equiv (Equiv.prodComm (Fin n → D) (Fin n → D))]
        apply prob_prod_le _ _ hpos; intro y
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        rw [hj, two_point p.1 p'.1 hi]
      · apply prob_prod_le _ _ hpos; intro x
        simp only
        rw [prob_congr (fun (y : Fin n → D) => show (x p.1 = y p.2 ∧ x p'.1 = y p'.2) ↔
          (y p.2 = x p.1 ∧ y p'.2 = x p'.1) by constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a.symm, b.symm⟩)]
        rw [two_point p.2 p'.2 hj]
  have hTM := bonf A
  have hsum1 : ∑ p, prob (A p) = (n : ℝ) ^ 2 / N := by
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hsum2 : ∑ p, ∑ p', prob (fun w : Ω => p ≠ p' ∧ A p w ∧ A p' w) ≤ (n : ℝ) ^ 4 / (N : ℝ) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hP p p') ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    apply le_of_eq; ring
  have hmain : prob (fun w : Ω => ∃ p, A p w) - prob FM ≤
      prob (fun w : Ω => mpAgree w.2.2 w.1 w.2.1) :=
    le_trans (prob_sub_le _ _) (prob_mono hagree)
  have e4 : (n : ℝ) ^ 4 / (2 * (N : ℝ) ^ 2) = (1 / 2) * ((n : ℝ) ^ 4 / (N : ℝ) ^ 2) := by ring
  rw [e4]
  nlinarith [hTM, hsum1, hsum2, hmain, hFM]

end MCor

end CityROM

open CityROM in
theorem solution (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    [Nonempty R] (n : ℕ) :
    (n : ℝ) ^ 2 / Fintype.card D - (n : ℝ) ^ 4 / (2 * (Fintype.card D : ℝ) ^ 2) -
        (n : ℝ) ^ 2 / Fintype.card R ≤ mpCorrect D R n :=
  merkle_correct_proof D R n
