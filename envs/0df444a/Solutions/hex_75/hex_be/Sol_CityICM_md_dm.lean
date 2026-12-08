-- Prove2me | solution 1 for CityICM.md_dm
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:44:21.245896+00:00
-- url     : https://prove2.me/submissions/8cd66dff-5105-4015-b473-61ac09c07d8c

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

-- ===== Easy =====
namespace CityICM

theorem dm_fixed_point_proof {K B : Type} [AddCommGroup B] :
    ∃ A : K → OComp (Query K B) B B, (∀ m, (A m).Bounded 1) ∧
      ∀ (E : Cipher K B) (m : K),
        dm E ((A m).eval (icO E), m) = (A m).eval (icO E) := by
  refine ⟨fun m => .query (.inr (m, 0)) (fun h => .ret h), fun m => ?_, fun E m => ?_⟩
  · simp [OComp.Bounded]
  · simp [OComp.eval, icO, dm]

theorem no_feedforward_attack_proof {K B : Type} [AddCommGroup B] (ψ : K → B) :
    (∀ k k' : K, k ≠ k' →
      ∃ A : OComp (Query K B) B ((K × B) × (K × B)), A.Bounded 2 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
          noFF ψ E (A.eval (icO E)).1 = noFF ψ E (A.eval (icO E)).2) ∧
    (∀ (k : K) (σ : B),
      ∃ A : OComp (Query K B) B (K × B), A.Bounded 1 ∧
        ∀ E : Cipher K B, (A.eval (icO E)).1 = k ∧ noFF ψ E (A.eval (icO E)) = σ) := by
  refine ⟨fun k k' hk => ?_, fun k σ => ?_⟩
  · refine ⟨.query (.inr (k, -ψ k)) (fun x => .query (.inr (k', -ψ k')) (fun x' =>
      .ret ((k, x), (k', x')))), ?_, fun E => ?_⟩
    · simp [OComp.Bounded]
    · refine ⟨?_, ?_⟩
      · simp only [OComp.eval, ne_eq, Prod.mk.injEq, not_and]
        intro h; exact absurd h hk
      · simp [OComp.eval, icO, noFF]
  · refine ⟨.query (.inr (k, σ - ψ k)) (fun x => .ret (k, x)), ?_, fun E => ?_⟩
    · simp [OComp.Bounded]
    · simp [OComp.eval, icO, noFF]

/-! ## Merkle–Damgård extraction -/

section MD

variable {S M : Type}

lemma mdInputs_append (f : S × M → S) (h : S) (as bs : List M) :
    mdInputs f h (as ++ bs) = mdInputs f h as ++ mdInputs f (mdHash f h as) bs := by
  induction as generalizing h with
  | nil => simp [mdInputs, mdHash]
  | cons a as ih => simp [mdInputs, mdHash, ih]

lemma mdInputs_snd (f : S × M → S) (h : S) (bs : List M) :
    (mdInputs f h bs).map Prod.snd = bs := by
  induction bs generalizing h with
  | nil => simp [mdInputs]
  | cons a as ih => simp [mdInputs, ih]

/-- Reversed chain of compression calls ending in the value `h`. -/
def RevChain (f : S × M → S) (iv : S) : List (S × M) → S → Prop
  | [], h => h = iv
  | p :: r, h => f p = h ∧ RevChain f iv r p.1

lemma revChain_mdInputs (f : S × M → S) (iv : S) (bs : List M) :
    RevChain f iv (mdInputs f iv bs).reverse (mdHash f iv bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [mdInputs, mdHash, RevChain]
  | append_singleton bs m ih =>
    rw [mdInputs_append]
    simp [mdInputs, mdHash, RevChain] at ih ⊢
    exact ih

lemma extractRev_spec [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S) :
    ∀ (r r' : List (S × M)) (h : S), RevChain f iv r h → RevChain f iv r' h →
      r = r' ∨ ∃ p p', extractRev r r' = some (p, p') ∧ p ∈ r ++ r' ∧ p' ∈ r ++ r' ∧
        CompWin f iv p p' := by
  intro r
  induction r with
  | nil =>
    intro r' h h1 h2
    cases r' with
    | nil => exact Or.inl rfl
    | cons p' s' =>
      right
      simp only [RevChain] at h1 h2
      refine ⟨p', p', by simp [extractRev], by simp, by simp, Or.inr ?_⟩
      rw [h2.1, h1]
  | cons p s ih =>
    intro r' h h1 h2
    cases r' with
    | nil =>
      right
      simp only [RevChain] at h1 h2
      refine ⟨p, p, by simp [extractRev], by simp, by simp, Or.inr ?_⟩
      rw [h1.1, h2]
    | cons p' s' =>
      simp only [RevChain] at h1 h2
      by_cases hp : p = p'
      · subst hp
        rcases ih s' p.1 h1.2 h2.2 with h | ⟨a, a', h3, h4, h5, h6⟩
        · left; rw [h]
        · right
          refine ⟨a, a', by simp [extractRev, h3], ?_, ?_, h6⟩
          · simp only [List.mem_append, List.mem_cons] at h4 ⊢; tauto
          · simp only [List.mem_append, List.mem_cons] at h5 ⊢; tauto
      · right
        refine ⟨p, p', by simp [extractRev, hp], by simp, by simp, Or.inl ⟨hp, ?_⟩⟩
        rw [h1.1, h2.1]

theorem md_extract_proof [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S)
    (bs bs' : List M) (hne : bs ≠ bs') (heq : mdHash f iv bs = mdHash f iv bs') :
    ∃ p p', mdExtract f iv bs bs' = some (p, p') ∧
      p ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      p' ∈ mdInputs f iv bs ++ mdInputs f iv bs' ∧
      CompWin f iv p p' := by
  have h1 := revChain_mdInputs f iv bs
  have h2 := revChain_mdInputs f iv bs'
  rw [← heq] at h2
  rcases extractRev_spec f iv _ _ _ h1 h2 with h | ⟨p, p', h3, h4, h5, h6⟩
  · exfalso; apply hne
    have := congrArg (fun l => l.reverse.map Prod.snd) h
    simpa [mdInputs_snd] using this
  · refine ⟨p, p', h3, ?_, ?_, h6⟩
    · simpa [List.mem_append] using h4
    · simpa [List.mem_append] using h5

end MD

end CityICM

-- ===== Lazy =====
namespace CityICM

open Classical

set_option linter.unusedSectionVars false

/-- Averaging over the fibres of `g`, all of the same size. -/
lemma fiber_avg {Ω β : Type} (S : Finset Ω) (g : Ω → β) (F : Finset β)
    (ψ : Ω → ℝ) (v : β → ℝ) (hS : S.Nonempty) (hg : ∀ E ∈ S, g E ∈ F)
    (hcard : ∀ y ∈ F, ∀ y' ∈ F,
      (S.filter (fun E => g E = y)).card ≤ (S.filter (fun E => g E = y')).card)
    (hv : ∀ y ∈ F, (S.filter (fun E => g E = y)).Nonempty →
      (∑ E ∈ S.filter (fun E => g E = y), ψ E) / ((S.filter (fun E => g E = y)).card : ℝ)
        = v y) :
    (∑ E ∈ S, ψ E) / (S.card : ℝ) = (∑ y ∈ F, v y) / (F.card : ℝ) := by
  obtain ⟨E0, hE0⟩ := hS
  set m := (S.filter (fun E => g E = g E0)).card with hm
  have hmpos : 0 < m := Finset.card_pos.mpr ⟨E0, by simp [hE0]⟩
  have hall : ∀ y ∈ F, (S.filter (fun E => g E = y)).card = m := fun y hy =>
    le_antisymm (hcard y hy _ (hg E0 hE0)) (hcard _ (hg E0 hE0) y hy)
  have h1 : ∑ E ∈ S, ψ E = ∑ y ∈ F, ∑ E ∈ S.filter (fun E => g E = y), ψ E :=
    (Finset.sum_fiberwise_of_maps_to hg ψ).symm
  have h2 : S.card = F.card * m := by
    rw [Finset.card_eq_sum_card_fiberwise hg, Finset.sum_congr rfl hall]
    simp
  have h3 : ∀ y ∈ F, ∑ E ∈ S.filter (fun E => g E = y), ψ E = (m : ℝ) * v y := by
    intro y hy
    have hne : (S.filter (fun E => g E = y)).Nonempty := by
      rw [← Finset.card_pos, hall y hy]; exact hmpos
    have := hv y hy hne
    rw [hall y hy] at this
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp at this
    linarith
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨_, hg E0 hE0⟩
  rw [h1, Finset.sum_congr rfl h3, ← Finset.mul_sum, h2]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hF0 : (F.card : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

section

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]

/-- Ciphers consistent with the table `T`. -/
noncomputable def cons (T : List (K × B × B)) : Finset (Cipher K B) :=
  Finset.univ.filter (fun E => ∀ t ∈ T, E t.1 t.2.1 = t.2.2)

lemma mem_cons {T : List (K × B × B)} {E : Cipher K B} :
    E ∈ cons T ↔ ∀ t ∈ T, E t.1 t.2.1 = t.2.2 := by simp [cons]

lemma cons_filter_fwd (T : List (K × B × B)) (k : K) (x y : B)
    [DecidablePred fun E : Cipher K B => E k x = y] :
    (cons T).filter (fun E : Cipher K B => E k x = y) = cons ((k, x, y) :: T) := by
  ext E; simp [mem_cons, and_comm]

lemma cons_filter_inv (T : List (K × B × B)) (k : K) (x y : B)
    [DecidablePred fun E : Cipher K B => (E k).symm y = x] :
    (cons T).filter (fun E : Cipher K B => (E k).symm y = x) = cons ((k, x, y) :: T) := by
  ext E; simp only [Finset.mem_filter, mem_cons, List.mem_cons, forall_eq_or_imp]
  rw [Equiv.symm_apply_eq]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩

lemma card_cons_fwd (T : List (K × B × B)) (k : K) (x y y' : B)
    (hy : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y)) (hy' : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y')) :
    (cons ((k, x, y) :: T)).card ≤ (cons ((k, x, y') :: T)).card := by
  apply Finset.card_le_card_of_injOn
    (fun E : Cipher K B => Function.update E k (Equiv.swap y y' * E k))
  · intro E hE
    have hE := mem_cons.mp (Finset.mem_coe.mp hE)
    refine Finset.mem_coe.mpr (mem_cons.mpr ?_)
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := hE (k, x, y) (by simp)
      simp only at this
      simp [this]
    · by_cases hk : t.1 = k
      · have h1 : t.2.2 ≠ y := fun h => hy t ht ⟨hk, h⟩
        have h2 : t.2.2 ≠ y' := fun h => hy' t ht ⟨hk, h⟩
        have := hE t (by simp [ht])
        rw [hk] at this ⊢
        simp [this, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · have := hE t (by simp [ht])
        simp [Function.update_of_ne hk, this]
  · intro E _ E' _ h
    simp only at h
    funext j
    by_cases hj : j = k
    · subst hj
      have := congrFun h j
      simp only [Function.update_self] at this
      exact mul_left_cancel this
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this

lemma card_cons_inv (T : List (K × B × B)) (k : K) (x x' y : B)
    (hx : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x)) (hx' : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x')) :
    (cons ((k, x, y) :: T)).card ≤ (cons ((k, x', y) :: T)).card := by
  apply Finset.card_le_card_of_injOn
    (fun E : Cipher K B => Function.update E k (E k * Equiv.swap x x'))
  · intro E hE
    have hE := mem_cons.mp (Finset.mem_coe.mp hE)
    refine Finset.mem_coe.mpr (mem_cons.mpr ?_)
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := hE (k, x, y) (by simp)
      simp only at this
      simp [this]
    · by_cases hk : t.1 = k
      · have h1 : t.2.1 ≠ x := fun h => hx t ht ⟨hk, h⟩
        have h2 : t.2.1 ≠ x' := fun h => hx' t ht ⟨hk, h⟩
        have := hE t (by simp [ht])
        rw [hk] at this ⊢
        simp [this, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · have := hE t (by simp [ht])
        simp [Function.update_of_ne hk, this]
  · intro E _ E' _ h
    simp only at h
    funext j
    by_cases hj : j = k
    · subst hj
      have := congrFun h j
      simp only [Function.update_self] at this
      exact mul_right_cancel this
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this

lemma lazyExp_ret {α : Type} (φ : α → ℝ) (a : α) (T : List (K × B × B)) :
    lazyExp φ (.ret a : OComp (Query K B) B α) T = φ a := by
  rw [lazyExp]

lemma lazyExp_fwd_some {α : Type} (φ : α → ℝ) (k : K) (x : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B)) (t : K × B × B)
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) = some t) :
    lazyExp φ (.query (.inl (k, x)) cont) T = lazyExp φ (cont t.2.2) T := by
  rw [lazyExp, h]

lemma lazyExp_fwd_none {α : Type} (φ : α → ℝ) (k : K) (x : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B))
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) = none) :
    lazyExp φ (.query (.inl (k, x)) cont) T =
      (∑ y ∈ Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y)),
        lazyExp φ (cont y) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y))).card : ℝ) := by
  rw [lazyExp, h]
  congr! 

lemma lazyExp_inv_some {α : Type} (φ : α → ℝ) (k : K) (y : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B)) (t : K × B × B)
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) = some t) :
    lazyExp φ (.query (.inr (k, y)) cont) T = lazyExp φ (cont t.2.1) T := by
  rw [lazyExp, h]

lemma lazyExp_inv_none {α : Type} (φ : α → ℝ) (k : K) (y : B)
    (cont : B → OComp (Query K B) B α) (T : List (K × B × B))
    (h : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) = none) :
    lazyExp φ (.query (.inr (k, y)) cont) T =
      (∑ x ∈ Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x)),
        lazyExp φ (cont x) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x))).card : ℝ) := by
  rw [lazyExp, h]
  congr!

lemma lazy_gen {α : Type} (φ : α → ℝ) (c : OComp (Query K B) B α) :
    ∀ T : List (K × B × B), (cons T).Nonempty →
      (∑ E ∈ cons T, φ (c.eval (icO E))) / ((cons T).card : ℝ) = lazyExp φ c T := by
  induction c with
  | ret a =>
    intro T hT
    have : ((cons T).card : ℝ) ≠ 0 := by
      have := Finset.card_pos.mpr hT; positivity
    simp only [OComp.eval, lazyExp_ret, Finset.sum_const, nsmul_eq_mul]
    field_simp
  | query qu cont ih =>
    intro T hT
    rcases qu with ⟨k, x⟩ | ⟨k, y⟩
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) with
      | some t =>
        rw [lazyExp_fwd_some φ k x cont T t hf, ← ih t.2.2 T hT]
        have hp := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at hp
        congr 1
        apply Finset.sum_congr rfl
        intro E hE
        have := mem_cons.mp hE t hm
        rw [hp.1, hp.2] at this
        simp [OComp.eval, icO, this]
      | none =>
        rw [lazyExp_fwd_none φ k x cont T hf]
        have hnone : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x) := by
          have := List.find?_eq_none.mp hf
          simpa using this
        apply fiber_avg (cons T) (fun E => E k x) _ _ _ hT
        · intro E hE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t ht ⟨h1, h2⟩
          have := mem_cons.mp hE t ht
          rw [h1, h2] at this
          exact hnone t ht ⟨h1, (E k).injective this⟩
        · intro y hy y' hy'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
          rw [cons_filter_fwd, cons_filter_fwd]
          exact card_cons_fwd T k x y y' hy hy'
        · intro y hy hne
          rw [cons_filter_fwd] at hne ⊢
          rw [← ih y _ hne]
          congr 1
          apply Finset.sum_congr rfl
          intro E hE
          have := mem_cons.mp hE (k, x, y) (by simp)
          simp only at this
          simp [OComp.eval, icO, this]
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) with
      | some t =>
        rw [lazyExp_inv_some φ k y cont T t hf, ← ih t.2.1 T hT]
        have hp := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        simp only [decide_eq_true_eq] at hp
        congr 1
        apply Finset.sum_congr rfl
        intro E hE
        have := mem_cons.mp hE t hm
        rw [hp.1, hp.2] at this
        simp [OComp.eval, icO, ← this]
      | none =>
        rw [lazyExp_inv_none φ k y cont T hf]
        have hnone : ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y) := by
          have := List.find?_eq_none.mp hf
          simpa using this
        apply fiber_avg (cons T) (fun E => (E k).symm y) _ _ _ hT
        · intro E hE
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro t ht ⟨h1, h2⟩
          have := mem_cons.mp hE t ht
          rw [h1, h2] at this
          simp only [Equiv.apply_symm_apply] at this
          exact hnone t ht ⟨h1, this.symm⟩
        · intro x hx x' hx'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
          rw [cons_filter_inv, cons_filter_inv]
          exact card_cons_inv T k x x' y hx hx'
        · intro x hx hne
          rw [cons_filter_inv] at hne ⊢
          rw [← ih x _ hne]
          congr 1
          apply Finset.sum_congr rfl
          intro E hE
          have := mem_cons.mp hE (k, x, y) (by simp)
          simp only at this
          simp [OComp.eval, icO, ← this]

theorem ic_lazy_proof {α : Type} (c : OComp (Query K B) B α) (φ : α → ℝ) :
    (∑ E : Cipher K B, φ (c.eval (icO E))) / (Fintype.card (Cipher K B) : ℝ) =
      lazyExp φ c [] := by
  have h : (cons ([] : List (K × B × B))) = (Finset.univ : Finset (Cipher K B)) := by
    ext E; simp [mem_cons]
  have := lazy_gen φ c [] (by rw [h]; exact ⟨fun _ => 1, Finset.mem_univ _⟩)
  rw [h] at this
  rw [← this, Finset.card_univ]

end

end CityICM

-- ===== Bound =====
namespace CityICM

open Classical

set_option linter.unusedSectionVars false

lemma prob_eq_sum {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    prob P = (∑ ω : Ω, (if P ω then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.sum_boole]

lemma prob_mono {Ω : Type} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    prob P ≤ prob Q := by
  rw [prob_eq_sum, prob_eq_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  by_cases hp : P ω
  · rw [if_pos hp, if_pos (h ω hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

lemma prob_le_one {Ω : Type} [Fintype Ω] (P : Ω → Prop) : prob P ≤ 1 := by
  rw [prob_eq_sum]
  apply div_le_one_of_le₀ _ (by positivity)
  calc (∑ ω : Ω, (if P ω then (1 : ℝ) else 0)) ≤ ∑ _ω : Ω, (1 : ℝ) :=
        Finset.sum_le_sum (fun ω _ => by split_ifs <;> norm_num)
    _ = Fintype.card Ω := by simp

section

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]

/-- `c`, returning its table of answered queries (most recent first) prepended to `acc`. -/
def trAux {α : Type} :
    List (K × B × B) → OComp (Query K B) B α → OComp (Query K B) B (List (K × B × B))
  | acc, .ret _ => .ret acc
  | acc, .query (.inl (k, x)) cont =>
    .query (.inl (k, x)) (fun y => trAux ((k, x, y) :: acc) (cont y))
  | acc, .query (.inr (k, y)) cont =>
    .query (.inr (k, y)) (fun x => trAux ((k, x, y) :: acc) (cont x))

lemma trAux_eval {α : Type} (E : Cipher K B) (c : OComp (Query K B) B α) :
    ∀ acc : List (K × B × B), (trAux acc c).eval (icO E) =
      ((points E c).map (fun p => (p.1, p.2, E p.1 p.2))).reverse ++ acc := by
  induction c with
  | ret a => intro acc; simp [trAux, OComp.eval, points, OComp.trace]
  | query qu cont ih =>
    intro acc
    rcases qu with ⟨k, x⟩ | ⟨k, y⟩
    · simp only [trAux, OComp.eval, ih]
      simp [points, OComp.trace, icO, point]
    · simp only [trAux, OComp.eval, ih]
      simp [points, OComp.trace, icO, point]

lemma lazyExp_mem {α : Type} (φ : α → ℝ) (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1)
    (c : OComp (Query K B) B α) :
    ∀ T : List (K × B × B), 0 ≤ lazyExp φ c T ∧ lazyExp φ c T ≤ 1 := by
  induction c with
  | ret a => intro T; rw [lazyExp_ret]; exact ⟨h0 a, h1 a⟩
  | query qu cont ih =>
    intro T
    rcases qu with ⟨k, x⟩ | ⟨k, y⟩
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) with
      | some t => rw [lazyExp_fwd_some φ k x cont T t hf]; exact ih _ T
      | none =>
        rw [lazyExp_fwd_none φ k x cont T hf]
        refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => (ih y _).1) (Nat.cast_nonneg _), ?_⟩
        apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
        exact (Finset.sum_le_card_nsmul _ _ 1 (fun y _ => (ih y _).2)).trans (by simp)
    · cases hf : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) with
      | some t => rw [lazyExp_inv_some φ k y cont T t hf]; exact ih _ T
      | none =>
        rw [lazyExp_inv_none φ k y cont T hf]
        refine ⟨div_nonneg (Finset.sum_nonneg fun y _ => (ih y _).1) (Nat.cast_nonneg _), ?_⟩
        apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
        exact (Finset.sum_le_card_nsmul _ _ 1 (fun y _ => (ih y _).2)).trans (by simp)

lemma card_free (T : List (K × B × B)) (P : K × B × B → B → Prop)
    (F : Finset B) (hF : ∀ y, (∀ t ∈ T, ¬ P t y) → y ∈ F)
    (g : K × B × B → B) (hg : ∀ t y, P t y → g t = y) :
    Fintype.card B ≤ F.card + T.length := by
  have : (Finset.univ : Finset B) ⊆ F ∪ (T.map g).toFinset := by
    intro y _
    by_cases h : ∀ t ∈ T, ¬ P t y
    · exact Finset.mem_union_left _ (hF y h)
    · simp only [not_forall, not_not] at h
      obtain ⟨t, ht, h2⟩ := h
      have h2 : P t y := h2
      apply Finset.mem_union_right
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨t, ht, hg t y h2⟩
  calc Fintype.card B = (Finset.univ : Finset B).card := rfl
    _ ≤ (F ∪ (T.map g).toFinset).card := Finset.card_le_card this
    _ ≤ F.card + (T.map g).toFinset.card := Finset.card_union_le _ _
    _ ≤ F.card + T.length := by
      have := List.toFinset_card_le (T.map g)
      simp only [List.length_map] at this
      omega

/-- One step of the union bound over a fresh lazy answer. -/
lemma step_bound (F : Finset B) (n N : ℕ) (hN : N ≤ F.card + n) (h2 : 2 * n + 2 ≤ N)
    (v : B → ℝ) (Wn : B → Prop) (bn G' : ℝ) (hbn : 0 ≤ bn) (hG : 0 ≤ G')
    (hW : ((Finset.univ.filter Wn).card : ℝ) ≤ bn)
    (hv : ∀ y ∈ F, v y ≤ (if Wn y then (1 : ℝ) else 0) + G') :
    (∑ y ∈ F, v y) / (F.card : ℝ) ≤ G' + 2 * bn / (N : ℝ) := by
  have hFpos : 0 < F.card := by omega
  have hFpos' : (0 : ℝ) < F.card := by exact_mod_cast hFpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hFpos']
  have h1 : ∑ y ∈ F, v y ≤ ∑ y ∈ F, ((if Wn y then (1 : ℝ) else 0) + G') :=
    Finset.sum_le_sum hv
  have h3 : ∑ y ∈ F, ((if Wn y then (1 : ℝ) else 0) + G') ≤ bn + F.card * G' := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    have : ((F.filter Wn).card : ℝ) ≤ ((Finset.univ.filter Wn).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    linarith
  have h4 : (1 : ℝ) ≤ 2 * F.card / N := by
    rw [le_div_iff₀ hNpos]
    have : N ≤ 2 * F.card := by omega
    exact_mod_cast (by omega : 1 * N ≤ 2 * F.card)
  have h5 : bn ≤ 2 * bn / N * F.card := by
    have := mul_le_mul_of_nonneg_left h4 hbn
    calc bn = bn * 1 := by ring
      _ ≤ bn * (2 * F.card / N) := this
      _ = 2 * bn / N * F.card := by ring
  nlinarith

/-- Generic union bound over the lazily sampled transcript. -/
lemma lazy_bound (W : List (K × B × B) → Prop)
    (mono : ∀ L T : List (K × B × B), (∀ t ∈ L, t ∈ T) → W L → W T)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hf : ∀ (T : List (K × B × B)) (k : K) (x : B), ¬ W T →
      ((Finset.univ.filter (fun y : B => W ((k, x, y) :: T))).card : ℝ) ≤ b T.length)
    (hi : ∀ (T : List (K × B × B)) (k : K) (y : B), ¬ W T →
      ((Finset.univ.filter (fun x : B => W ((k, x, y) :: T))).card : ℝ) ≤ b T.length)
    {α : Type} (c : OComp (Query K B) B α) :
    ∀ (q : ℕ) (acc T : List (K × B × B)), c.Bounded q → (∀ t ∈ acc, t ∈ T) → ¬ W T →
      2 * (T.length + q) ≤ Fintype.card B →
      lazyExp (fun L => if W L then (1 : ℝ) else 0) (trAux acc c) T ≤
        ∑ i ∈ Finset.range q, 2 * b (T.length + i) / (Fintype.card B : ℝ) := by
  have hpos : ∀ n : ℕ, 0 ≤ 2 * b n / (Fintype.card B : ℝ) := fun n => by
    have := hb n; positivity
  have h01 : ∀ L : List (K × B × B), (0 : ℝ) ≤ (if W L then (1 : ℝ) else 0) ∧
      (if W L then (1 : ℝ) else 0) ≤ 1 := fun L => by split_ifs <;> norm_num
  induction c with
  | ret a =>
    intro q acc T _ hacc hW _
    simp only [trAux, lazyExp_ret]
    rw [if_neg (fun h => hW (mono _ _ hacc h))]
    exact Finset.sum_nonneg (fun i _ => hpos _)
  | query qu cont ih =>
    intro q acc T hB hacc hW hN
    have hB' : 0 < q ∧ ∀ r, (cont r).Bounded (q - 1) := hB
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hB'
    have hstep : (∑ i ∈ Finset.range q', 2 * b (T.length + i) / (Fintype.card B : ℝ)) ≤
        ∑ i ∈ Finset.range (q' + 1), 2 * b (T.length + i) / (Fintype.card B : ℝ) := by
      rw [Finset.sum_range_succ]; have := hpos (T.length + q'); linarith
    have hsucc : (∑ i ∈ Finset.range (q' + 1), 2 * b (T.length + i) / (Fintype.card B : ℝ)) =
        (∑ i ∈ Finset.range q', 2 * b (T.length + (i + 1)) / (Fintype.card B : ℝ)) +
          2 * b T.length / (Fintype.card B : ℝ) := by
      rw [Finset.sum_range_succ']; simp
    have hG : 0 ≤ ∑ i ∈ Finset.range q', 2 * b (T.length + (i + 1)) / (Fintype.card B : ℝ) :=
      Finset.sum_nonneg (fun i _ => hpos _)
    have e : ∀ i, T.length + 1 + i = T.length + (i + 1) := fun i => by omega
    rcases qu with ⟨k, x⟩ | ⟨k, y⟩
    · simp only [trAux]
      cases hfnd : T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) with
      | some t =>
        rw [lazyExp_fwd_some _ k x _ T t hfnd]
        have hp := List.find?_some hfnd
        have hm := List.mem_of_find?_eq_some hfnd
        simp only [decide_eq_true_eq] at hp
        refine le_trans (ih t.2.2 q' ((k, x, t.2.2) :: acc) T (hB'.2 _) ?_ hW (by omega)) hstep
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [← hp.1, ← hp.2]; exact hm
        · exact hacc s hs
      | none =>
        rw [lazyExp_fwd_none _ k x _ T hfnd, hsucc]
        apply step_bound _ T.length _ _ (by omega) _ (fun y => W ((k, x, y) :: T)) _ _
          (hb _) hG (hf T k x hW)
        · intro y _
          by_cases hWy : W ((k, x, y) :: T)
          · rw [if_pos hWy]
            have := (lazyExp_mem _ (fun L => (h01 L).1) (fun L => (h01 L).2)
              (trAux ((k, x, y) :: acc) (cont y)) ((k, x, y) :: T)).2
            linarith
          · rw [if_neg hWy, zero_add]
            have := ih y q' ((k, x, y) :: acc) ((k, x, y) :: T) (hB'.2 y)
              (fun s hs => by
                simp only [List.mem_cons] at hs ⊢
                exact hs.imp id (hacc s)) hWy
              (by simp only [List.length_cons]; omega)
            simpa only [List.length_cons, e] using this
        · exact card_free T (fun t y => t.1 = k ∧ t.2.2 = y) _
            (fun y hy => by simpa using hy) (fun t => t.2.2) (fun t y h => h.2)
    · simp only [trAux]
      cases hfnd : T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) with
      | some t =>
        rw [lazyExp_inv_some _ k y _ T t hfnd]
        have hp := List.find?_some hfnd
        have hm := List.mem_of_find?_eq_some hfnd
        simp only [decide_eq_true_eq] at hp
        refine le_trans (ih t.2.1 q' ((k, t.2.1, y) :: acc) T (hB'.2 _) ?_ hW (by omega)) hstep
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rw [← hp.1, ← hp.2]; exact hm
        · exact hacc s hs
      | none =>
        rw [lazyExp_inv_none _ k y _ T hfnd, hsucc]
        apply step_bound _ T.length _ _ (by omega) _ (fun x => W ((k, x, y) :: T)) _ _
          (hb _) hG (hi T k y hW)
        · intro x _
          by_cases hWy : W ((k, x, y) :: T)
          · rw [if_pos hWy]
            have := (lazyExp_mem _ (fun L => (h01 L).1) (fun L => (h01 L).2)
              (trAux ((k, x, y) :: acc) (cont x)) ((k, x, y) :: T)).2
            linarith
          · rw [if_neg hWy, zero_add]
            have := ih x q' ((k, x, y) :: acc) ((k, x, y) :: T) (hB'.2 x)
              (fun s hs => by
                simp only [List.mem_cons] at hs ⊢
                exact hs.imp id (hacc s)) hWy
              (by simp only [List.length_cons]; omega)
            simpa only [List.length_cons, e] using this
        · exact card_free T (fun t x => t.1 = k ∧ t.2.1 = x) _
            (fun x hx => by simpa using hx) (fun t => t.2.1) (fun t x h => h.2)

end

end CityICM

-- ===== Main =====
namespace CityICM

open Classical

set_option linter.unusedSectionVars false

namespace OComp

variable {Q R α β : Type}

/-- Sequential composition. -/
def bind : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query x k, f => .query x (fun r => bind (k r) f)

lemma eval_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query x k ih => simp [bind, eval, ih]

lemma trace_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).trace O = c.trace O ++ (f (c.eval O)).trace O := by
  induction c with
  | ret a => rfl
  | query x k ih => simp [bind, eval, trace, ih]

lemma Bounded.mono {c : OComp Q R α} : ∀ {n m : ℕ}, c.Bounded n → n ≤ m → c.Bounded m := by
  induction c with
  | ret a => intro n m _ _; trivial
  | query x k ih =>
    intro n m h hnm
    have h' : 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := h
    show 0 < m ∧ ∀ r, (k r).Bounded (m - 1)
    exact ⟨lt_of_lt_of_le h'.1 hnm, fun r => ih r (h'.2 r) (by omega)⟩

lemma bounded_bind {c : OComp Q R α} {f : α → OComp Q R β} {m : ℕ}
    (hf : ∀ a, (f a).Bounded m) : ∀ {n : ℕ}, c.Bounded n → (c.bind f).Bounded (n + m) := by
  induction c with
  | ret a => intro n _; exact (hf a).mono (by omega)
  | query x k ih =>
    intro n h
    have h' : 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := h
    show 0 < n + m ∧ ∀ r, ((k r).bind f).Bounded (n + m - 1)
    refine ⟨by omega, fun r => ?_⟩
    have : n + m - 1 = n - 1 + m := by omega
    rw [this]
    exact ih r (h'.2 r)

end OComp

section

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B] [AddCommGroup B]

lemma points_bind {α β : Type} (E : Cipher K B) (c : OComp (Query K B) B α)
    (f : α → OComp (Query K B) B β) :
    points E (c.bind f) = points E c ++ points E (f (c.eval (icO E))) := by
  simp [points, OComp.trace_bind]

/-- Value of a table entry under `E_k(x) + φ_k(x)`. -/
def tval (φ : K → B → B) (t : K × B × B) : B := t.2.2 + φ t.1 t.2.1

/-- The winning condition on a table. -/
def TW (φ : K → B → B) (h₀ : B) (L : List (K × B × B)) : Prop :=
  ∃ t ∈ L, tval φ t = h₀ ∨
    ∃ t' ∈ L, (t.1, t.2.1) ≠ (t'.1, t'.2.1) ∧ tval φ t = tval φ t'

lemma TW_mono (φ : K → B → B) (h₀ : B) (L T : List (K × B × B)) (h : ∀ t ∈ L, t ∈ T) :
    TW φ h₀ L → TW φ h₀ T := by
  rintro ⟨t, ht, h1 | ⟨t', ht', h2⟩⟩
  · exact ⟨t, h t ht, Or.inl h1⟩
  · exact ⟨t, h t ht, Or.inr ⟨t', h t' ht', h2⟩⟩

lemma TW_cons (φ : K → B → B) (h₀ : B) (t : K × B × B) (T : List (K × B × B))
    (hT : ¬ TW φ h₀ T) (h : TW φ h₀ (t :: T)) :
    tval φ t ∈ insert h₀ (T.map (tval φ)).toFinset := by
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map]
  obtain ⟨s, hs, h1 | ⟨s', hs', hne, h2⟩⟩ := h
  · rcases List.mem_cons.mp hs with e1 | hsT
    · rw [← e1]; exact Or.inl h1
    · exact absurd ⟨s, hsT, Or.inl h1⟩ hT
  · rcases List.mem_cons.mp hs with e1 | hsT
    · rcases List.mem_cons.mp hs' with e2 | hsT'
      · rw [e1, e2] at hne; exact absurd rfl hne
      · rw [← e1]; exact Or.inr ⟨s', hsT', h2.symm⟩
    · rcases List.mem_cons.mp hs' with e2 | hsT'
      · rw [← e2]; exact Or.inr ⟨s, hsT, h2⟩
      · exact absurd ⟨s, hsT, Or.inr ⟨s', hsT', hne, h2⟩⟩ hT

lemma card_vals (φ : K → B → B) (h₀ : B) (T : List (K × B × B)) :
    ((insert h₀ (T.map (tval φ)).toFinset).card : ℝ) ≤ (T.length : ℝ) + 1 := by
  have h1 := Finset.card_insert_le h₀ (T.map (tval φ)).toFinset
  have h2 := List.toFinset_card_le (T.map (tval φ))
  simp only [List.length_map] at h2
  exact_mod_cast (by omega : (insert h₀ (T.map (tval φ)).toFinset).card ≤ T.length + 1)

lemma card_inj_pre (g : B → B) (hg : Function.Injective g) (V : Finset B) (P : B → Prop)
    (hP : ∀ x, P x → g x ∈ V) : (Finset.univ.filter P).card ≤ V.card :=
  Finset.card_le_card_of_injOn g
    (fun x hx => Finset.mem_coe.mpr (hP x (by simpa using hx))) hg.injOn

lemma gauss (q : ℕ) (N : ℝ) :
    ∑ i ∈ Finset.range q, 2 * (((0 + i : ℕ) : ℝ) + 1) / N = (q * (q + 1)) / N := by
  induction q with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma type1_lazy (φ : K → B → B) (hφ : ∀ k, Function.Injective (φ k)) (h₀ : B) {α : Type}
    (c : OComp (Query K B) B α) (q : ℕ) (hc : c.Bounded q) (hq : 2 * q ≤ Fintype.card B) :
    prob (fun E : Cipher K B => ListWin (type1 φ E) h₀ (points E c)) ≤
      (q * (q + 1) : ℝ) / Fintype.card B := by
  have h1 : prob (fun E : Cipher K B => ListWin (type1 φ E) h₀ (points E c)) ≤
      prob (fun E : Cipher K B => TW φ h₀ ((trAux [] c).eval (icO E))) := by
    apply prob_mono
    rintro E ⟨p, hp, h⟩
    rw [trAux_eval]
    have hmem : ∀ p ∈ points E c, (p.1, p.2, E p.1 p.2) ∈
        ((points E c).map (fun p => (p.1, p.2, E p.1 p.2))).reverse ++ [] := by
      intro p hp
      simp only [List.append_nil, List.mem_reverse, List.mem_map]
      exact ⟨p, hp, rfl⟩
    refine ⟨(p.1, p.2, E p.1 p.2), hmem p hp, ?_⟩
    rcases h with h | ⟨p', hp', hne, heq⟩
    · exact Or.inl h
    · refine Or.inr ⟨(p'.1, p'.2, E p'.1 p'.2), hmem p' hp', ?_, heq⟩
      intro h
      exact hne (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h2 : prob (fun E : Cipher K B => TW φ h₀ ((trAux [] c).eval (icO E))) =
      lazyExp (fun L => if TW φ h₀ L then (1 : ℝ) else 0) (trAux [] c) [] := by
    rw [prob_eq_sum]
    exact ic_lazy_proof (trAux [] c) (fun L => if TW φ h₀ L then (1 : ℝ) else 0)
  have h3 := lazy_bound (TW φ h₀) (TW_mono φ h₀) (fun n => (n : ℝ) + 1)
    (fun n => by positivity)
    (fun T k x hT => le_trans (by
      exact_mod_cast card_inj_pre (fun y => y + φ k x) (add_left_injective _) _ _
        (fun y hy => TW_cons φ h₀ (k, x, y) T hT hy)) (card_vals φ h₀ T))
    (fun T k y hT => le_trans (by
      exact_mod_cast card_inj_pre (fun x => y + φ k x)
        ((add_right_injective y).comp (hφ k)) _ _
        (fun x hx => TW_cons φ h₀ (k, x, y) T hT hx)) (card_vals φ h₀ T))
    c q [] [] hc (by simp) (by rintro ⟨t, ht, _⟩; simp at ht) (by simpa using hq)
  simp only [List.length_nil] at h3
  rw [gauss] at h3
  rw [h2] at h1
  exact le_trans h1 h3

theorem type1_cr_proof {α : Type} (φ : K → B → B) (hφ : ∀ k, Function.Injective (φ k))
    (h₀ : B) (q : ℕ) (A : OComp (Query K B) B α) (hA : A.Bounded q) :
    prob (fun E : Cipher K B => ListWin (type1 φ E) h₀ (points E A)) ≤
      (q * (q + 1) : ℝ) / Fintype.card B := by
  by_cases hq : 2 * q ≤ Fintype.card B
  · exact type1_lazy φ hφ h₀ A q hA hq
  · refine le_trans (prob_le_one _) ?_
    have hN : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨h₀⟩
    rw [le_div_iff₀ (by exact_mod_cast hN), one_mul]
    have hq1 : 1 ≤ q := by omega
    have := Nat.mul_le_mul_left q hq1
    have : Fintype.card B ≤ q * (q + 1) := by nlinarith
    exact_mod_cast this

/-! ### Inversion -/

/-- Some table entry has Davies–Meyer value `σ`. -/
def IW (σ : B) (L : List (K × B × B)) : Prop := ∃ t ∈ L, t.2.2 + t.2.1 = σ

lemma inv_core (σ : B) {α : Type} (c : OComp (Query K B) B α) (q : ℕ) (hc : c.Bounded q) :
    prob (fun E : Cipher K B => ∃ p ∈ points E c, E p.1 p.2 + p.2 = σ) ≤
      (2 * q : ℝ) / Fintype.card B := by
  have hN : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨σ⟩
  have hN' : (0 : ℝ) < Fintype.card B := by exact_mod_cast hN
  by_cases hq : 2 * q ≤ Fintype.card B
  · have h1 : prob (fun E : Cipher K B => ∃ p ∈ points E c, E p.1 p.2 + p.2 = σ) ≤
        prob (fun E : Cipher K B => IW σ ((trAux [] c).eval (icO E))) := by
      apply prob_mono
      rintro E ⟨p, hp, h⟩
      rw [trAux_eval]
      refine ⟨(p.1, p.2, E p.1 p.2), ?_, h⟩
      simp only [List.append_nil, List.mem_reverse, List.mem_map]
      exact ⟨p, hp, rfl⟩
    have h2 : prob (fun E : Cipher K B => IW σ ((trAux [] c).eval (icO E))) =
        lazyExp (fun L => if IW σ L then (1 : ℝ) else 0) (trAux [] c) [] := by
      rw [prob_eq_sum]
      exact ic_lazy_proof (trAux [] c) (fun L => if IW σ L then (1 : ℝ) else 0)
    have hstep : ∀ (T : List (K × B × B)) (t : K × B × B), ¬ IW σ T → IW σ (t :: T) →
        t.2.2 + t.2.1 ∈ ({σ} : Finset B) := by
      rintro T t hT ⟨s, hs, h⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · simpa using h
      · exact absurd ⟨s, hs, h⟩ hT
    have h3 := lazy_bound (IW (K := K) σ)
      (fun L T h ⟨t, ht, h1⟩ => ⟨t, h t ht, h1⟩) (fun _ => (1 : ℝ))
      (fun n => by positivity)
      (fun T k x hT => by
        have := card_inj_pre (fun y => y + x) (add_left_injective _) {σ} _
          (fun y hy => hstep T (k, x, y) hT hy)
        simp only [Finset.card_singleton] at this
        exact_mod_cast this)
      (fun T k y hT => by
        have := card_inj_pre (fun x => y + x) (add_right_injective y) {σ} _
          (fun x hx => hstep T (k, x, y) hT hx)
        simp only [Finset.card_singleton] at this
        exact_mod_cast this)
      c q [] [] hc (by simp) (by rintro ⟨t, ht, _⟩; simp at ht) (by simpa using hq)
    rw [h2] at h1
    refine le_trans h1 (le_trans h3 (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · refine le_trans (prob_le_one _) ?_
    rw [le_div_iff₀ hN', one_mul]
    exact_mod_cast (by omega : Fintype.card B ≤ 2 * q)

theorem dm_inv_proof (σ : B) (q : ℕ) (A : OComp (Query K B) B (B × K)) (hA : A.Bounded q) :
    advInv dm σ A ≤ (2 * (q + 1) : ℝ) / Fintype.card B := by
  set A' : OComp (Query K B) B Unit :=
    A.bind (fun p => .query (.inl (p.2, p.1)) (fun _ => .ret ())) with hA'def
  have hA' : A'.Bounded (q + 1) :=
    OComp.bounded_bind (fun a => by simp [OComp.Bounded]) hA
  have := inv_core σ A' (q + 1) hA'
  unfold advInv
  refine le_trans (prob_mono ?_) (le_trans this (le_of_eq (by push_cast; ring)))
  intro E hw
  refine ⟨((A.eval (icO E)).2, (A.eval (icO E)).1), ?_, hw⟩
  rw [hA'def, points_bind]
  simp [points, OComp.trace, point]

/-! ### Compression functions -/

lemma comp_of_type1 {X : Type} (φ : K → B → B) (hφ : ∀ k, Function.Injective (φ k))
    (f : Cipher K B → X → B) (e : X → K × B) (he : Function.Injective e)
    (hf : ∀ E p, f E p = type1 φ E (e p)) (h₀ : B) (q : ℕ)
    (A : OComp (Query K B) B (X × X)) (hA : A.Bounded q) :
    advComp f h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B := by
  set A' : OComp (Query K B) B Unit :=
    A.bind (fun pp => .query (.inl (e pp.1)) (fun _ => .query (.inl (e pp.2))
      (fun _ => .ret ()))) with hA'def
  have hA' : A'.Bounded (q + 2) :=
    OComp.bounded_bind (fun a => by simp [OComp.Bounded]) hA
  have := type1_cr_proof φ hφ h₀ (q + 2) A' hA'
  unfold advComp
  refine le_trans (prob_mono ?_) (le_trans this (le_of_eq (by push_cast; ring)))
  intro E hw
  have hpts : points E A' =
      points E A ++ [e (A.eval (icO E)).1, e (A.eval (icO E)).2] := by
    rw [hA'def, points_bind]
    simp [points, OComp.trace, point]
  rw [hpts]
  rcases hw with ⟨hne, heq⟩ | h
  · exact ⟨e (A.eval (icO E)).1, by simp, Or.inr ⟨e (A.eval (icO E)).2, by simp,
      fun h => hne (he h), by rw [← hf, ← hf]; exact heq⟩⟩
  · exact ⟨e (A.eval (icO E)).1, by simp, Or.inl (by rw [← hf]; exact h)⟩

theorem dm_cr_proof (h₀ : B) (q : ℕ) (A : OComp (Query K B) B ((B × K) × (B × K)))
    (hA : A.Bounded q) :
    advComp dm h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B ∧
    advColl dm A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B := by
  have h := comp_of_type1 (fun _ x => x) (fun _ => Function.injective_id) dm Prod.swap
    Prod.swap_injective (fun E p => rfl) h₀ q A hA
  refine ⟨h, le_trans ?_ h⟩
  unfold advColl advComp
  exact prob_mono (fun E hE => Or.inl hE)

end

theorem mmo_mp_cr_proof {B : Type} [Fintype B] [DecidableEq B] [AddCommGroup B] (h₀ : B)
    (q : ℕ) (A : OComp (Query B B) B ((B × B) × (B × B))) (hA : A.Bounded q) :
    advComp mmo h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B ∧
    advComp mp h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B := by
  refine ⟨?_, ?_⟩
  · exact comp_of_type1 (fun _ x => x) (fun _ => Function.injective_id) mmo id
      Function.injective_id (fun E p => rfl) h₀ q A hA
  · exact comp_of_type1 (fun k x => x + k) (fun k => add_left_injective k) mp id
      Function.injective_id (fun E p => by simp [mp, type1, add_assoc]) h₀ q A hA

/-! ### Merkle–Damgård over Davies–Meyer -/

section

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B] [AddCommGroup B]

/-- Hash a list of blocks with forward queries. -/
def hashq (h : B) : List K → OComp (Query K B) B B
  | [] => .ret h
  | m :: ms => .query (.inl (m, h)) (fun y => hashq (y + h) ms)

lemma hashq_bounded (ms : List K) : ∀ h : B, (hashq h ms).Bounded ms.length := by
  induction ms with
  | nil => intro h; trivial
  | cons m ms ih =>
    intro h
    show 0 < ms.length + 1 ∧ ∀ r, (hashq (r + h) ms).Bounded (ms.length + 1 - 1)
    exact ⟨by omega, fun r => by simpa using ih (r + h)⟩

lemma hashq_points (E : Cipher K B) (ms : List K) : ∀ h : B,
    points E (hashq h ms) = (mdInputs (dm E) h ms).map Prod.swap := by
  induction ms with
  | nil => intro h; simp [hashq, points, OComp.trace, mdInputs]
  | cons m ms ih =>
    intro h
    have := ih (E m h + h)
    simp only [points] at this
    simp [hashq, points, OComp.trace, mdInputs, point, icO, dm, this]

theorem md_dm_proof (h₀ : B) (q L : ℕ) (A : OComp (Query K B) B (List K × List K))
    (hA : A.Bounded q)
    (hL : ∀ O : Query K B → B, (A.eval O).1.length ≤ L ∧ (A.eval O).2.length ≤ L) :
    prob (fun E : Cipher K B =>
      (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
        mdHash (dm E) h₀ (A.eval (icO E)).1 = mdHash (dm E) h₀ (A.eval (icO E)).2) ≤
      ((q + 2 * L) * (q + 2 * L + 1) : ℝ) / Fintype.card B := by
  set A' : OComp (Query K B) B B :=
    A.bind (fun MM => (hashq h₀ (MM.1.take L)).bind (fun _ => hashq h₀ (MM.2.take L)))
    with hA'def
  have hb : ∀ M : List K, (hashq h₀ (M.take L)).Bounded L := fun M =>
    (hashq_bounded _ h₀).mono (by simp)
  have hA' : A'.Bounded (q + (L + L)) :=
    OComp.bounded_bind (fun a => OComp.bounded_bind (fun _ => hb _) (hb _)) hA
  have := type1_cr_proof (fun _ x => x) (fun _ => Function.injective_id) h₀ (q + (L + L)) A' hA'
  refine le_trans (prob_mono ?_) (le_trans this (le_of_eq (by push_cast; ring)))
  rintro E ⟨hne, heq⟩
  obtain ⟨h1, h2⟩ := hL (icO E)
  have hpts : points E A' = points E A ++
      ((mdInputs (dm E) h₀ (A.eval (icO E)).1).map Prod.swap ++
        (mdInputs (dm E) h₀ (A.eval (icO E)).2).map Prod.swap) := by
    rw [hA'def, points_bind, points_bind, hashq_points, hashq_points,
      List.take_of_length_le h1, List.take_of_length_le h2]
  obtain ⟨p, p', -, hp, hp', hw⟩ := md_extract_proof (dm E) h₀ _ _ hne heq
  have hmem : ∀ p ∈ mdInputs (dm E) h₀ (A.eval (icO E)).1 ++
      mdInputs (dm E) h₀ (A.eval (icO E)).2, p.swap ∈ points E A' := by
    intro p hp
    rw [hpts, ← List.map_append]
    exact List.mem_append_right _ (List.mem_map_of_mem hp)
  rcases hw with ⟨hne', heq'⟩ | h
  · exact ⟨p.swap, hmem p hp, Or.inr ⟨p'.swap, hmem p' hp',
      fun h => hne' (Prod.swap_injective h), heq'⟩⟩
  · exact ⟨p.swap, hmem p hp, Or.inl h⟩

end

end CityICM

open CityICM in
theorem solution {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [AddCommGroup B] (h₀ : B) (q L : ℕ) (A : OComp (Query K B) B (List K × List K))
    (hA : A.Bounded q)
    (hL : ∀ O : Query K B → B, (A.eval O).1.length ≤ L ∧ (A.eval O).2.length ≤ L) :
    prob (fun E : Cipher K B =>
      (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
        mdHash (dm E) h₀ (A.eval (icO E)).1 = mdHash (dm E) h₀ (A.eval (icO E)).2) ≤
      ((q + 2 * L) * (q + 2 * L + 1) : ℝ) / Fintype.card B :=
  CityICM.md_dm_proof h₀ q L A hA hL
