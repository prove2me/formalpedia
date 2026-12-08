-- Prove2me | solution 1 for CityBCS.merkle_extract
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:40:56.750741+00:00
-- url     : https://prove2.me/submissions/b76d1ac4-31d1-4d92-b32f-02a1f4938bfe

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

-- ===== Core =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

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
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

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

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_false {Ω : Type*} [Fintype Ω] : prob (fun _ : Ω => False) = 0 := by
  rw [prob_eq_sum]; simp [ind]

lemma prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  rw [prob_eq_sum]; simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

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

lemma prob_le_card {R : Type*} [Fintype R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : prob P ≤ (s.card : ℝ) / Fintype.card R := by
  rw [prob_eq_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · rw [Finset.sum_congr rfl (fun v hv => ind_of hv)]; simp
        · intro v _ hv; exact ind_of_not hv

/-! ## Splitting a dependent uniform function at one coordinate -/

section Split
variable {I : Type} [Fintype I] [DecidableEq I] {β : I → Type} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

lemma sum_split_dep (i : I) (g : ((j : I) → β j) → ℝ)
    (hg : ∀ f w, g (Function.update f i w) = g f) (v : β i) :
    ∑ f : ((j : I) → β j), ind (f i = v) * g f =
      (∑ f : ((j : I) → β j), g f) / Fintype.card (β i) := by
  have key : ∀ v', ∑ f : ((j : I) → β j), ind (f i = v') * g f =
      ∑ f : ((j : I) → β j), ind (f i = v) * g f := by
    intro v'
    let φ : ((j : I) → β j) ≃ ((j : I) → β j) :=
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
  have hsum : ∑ f : ((j : I) → β j), g f =
      ∑ v' : β i, ∑ f : ((j : I) → β j), ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : β i, ind (f i = v') = 1 := by
      rw [Finset.sum_eq_single (f i)]
      · exact ind_of rfl
      · intro b _ hb; exact ind_of_not (Ne.symm hb)
      · simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (β i) : ℝ) ≠ 0 := by
    have : Nonempty (β i) := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := β i))
  field_simp

/-- `∑_f G f (f i) = ∑_v (∑_f G f v) / |β i|` when `G · v` ignores coordinate `i`. -/
lemma sum_split_eval (i : I) (G : ((j : I) → β j) → β i → ℝ)
    (hG : ∀ f w v, G (Function.update f i w) v = G f v) :
    ∑ f : ((j : I) → β j), G f (f i) =
      ∑ v : β i, (∑ f : ((j : I) → β j), G f v) / Fintype.card (β i) := by
  have h1 : ∀ f : ((j : I) → β j), G f (f i) = ∑ v : β i, ind (f i = v) * G f v := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  exact sum_split_dep i (fun f => G f v) (fun f w => hG f w v) v

end Split

/-! ## Oracle computations: bind, bounds, table runs -/

namespace OComp

variable {Q R α β : Type}

/-- Monadic bind. -/
def bind' : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query x k, f => .query x (fun r => bind' (k r) f)

lemma eval_bind' (H : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind' f).eval H = (f (c.eval H)).eval H := by
  induction c with
  | ret a => rfl
  | query x k ih => simp only [bind', eval]; exact ih _

lemma trace_bind' (H : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind' f).trace H = c.trace H ++ (f (c.eval H)).trace H := by
  induction c with
  | ret a => simp [bind', trace, eval]
  | query x k ih => simp only [bind', trace, eval, ih, List.cons_append]

lemma numQ_mono (p : Q → Bool) (c : OComp Q R α) :
    ∀ n n', c.NumQ p n → n ≤ n' → c.NumQ p n' := by
  induction c with
  | ret a => intros; trivial
  | query x k ih =>
    intro n n' h hle
    simp only [NumQ] at h ⊢
    split_ifs at h ⊢ with hp
    · exact ⟨by omega, fun r => ih r _ _ (h.2 r) (by omega)⟩
    · exact fun r => ih r _ _ (h r) hle

lemma numQ_bind' (p : Q → Bool) (c : OComp Q R α) (f : α → OComp Q R β) (m : ℕ)
    (hf : ∀ a, (f a).NumQ p m) : ∀ n, c.NumQ p n → (c.bind' f).NumQ p (n + m) := by
  induction c with
  | ret a => intro n _; exact numQ_mono p (f a) m (n + m) (hf a) (by omega)
  | query x k ih =>
    intro n h
    simp only [NumQ, bind'] at h ⊢
    split_ifs at h ⊢ with hp
    · refine ⟨by omega, fun r => ?_⟩
      have := ih r (n - 1) (h.2 r)
      have e : n - 1 + m = n + m - 1 := by omega
      rw [← e]; exact this
    · exact fun r => ih r n (h r)

lemma numQ_of_bounded (p : Q → Bool) (c : OComp Q R α) :
    ∀ n, c.Bounded n → c.NumQ p n := by
  induction c with
  | ret a => intros; trivial
  | query x k ih =>
    intro n h
    simp only [Bounded, NumQ, if_true] at h
    simp only [NumQ]
    split_ifs
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    · exact fun r => numQ_mono p _ (n - 1) n (ih r _ (h.2 r)) (by omega)

lemma bounded_bind' (c : OComp Q R α) (f : α → OComp Q R β) (n m : ℕ)
    (hc : c.Bounded n) (hf : ∀ a, (f a).Bounded m) : (c.bind' f).Bounded (n + m) :=
  numQ_bind' _ c f m hf n hc

lemma bounded_query (x : Q) (k : R → OComp Q R α) (n : ℕ) :
    (OComp.query x k).Bounded n ↔ 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := by
  simp [OComp.Bounded, OComp.NumQ]

lemma bounded_ret (a : α) (n : ℕ) : (OComp.ret a : OComp Q R α).Bounded n := trivial

end OComp

section Tab

variable {D A α : Type} [DecidableEq D]

/-- Table run: known points are answered from the table, fresh points are appended. -/
def wtab (O : D → A) : OComp D A α → List (D × A) → List (D × A)
  | .ret _, L => L
  | .query x k, L =>
    match L.lookup x with
    | some v => wtab O (k v) L
    | none => wtab O (k (O x)) (L ++ [(x, O x)])

/-- Table consistent with the oracle. -/
def Cons (O : D → A) (L : List (D × A)) : Prop := ∀ p ∈ L, O p.1 = p.2

lemma mem_of_lookup {L : List (D × A)} {x : D} {v : A} (h : L.lookup x = some v) :
    (x, v) ∈ L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    by_cases hx : x = a
    · subst hx; simp at h; subst h; simp
    · have hb : (x == a) = false := beq_eq_false_iff_ne.mpr hx
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma cons_lookup {O : D → A} {L : List (D × A)} (hL : Cons O L) {x : D} {v : A}
    (h : L.lookup x = some v) : v = O x := (hL _ (mem_of_lookup h)).symm

lemma cons_append {O : D → A} {L : List (D × A)} (hL : Cons O L) (x : D) :
    Cons O (L ++ [(x, O x)]) := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hL p hp
  · rfl

lemma wtab_cons (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → Cons O (wtab O c L) := by
  induction c with
  | ret a => intro L h; exact h
  | query x k ih =>
    intro L hL
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L hL
    | none => exact ih _ _ (cons_append hL x)

lemma wtab_prefix (O : D → A) (c : OComp D A α) :
    ∀ L, ∃ L', wtab O c L = L ++ L' := by
  induction c with
  | ret a => intro L; exact ⟨[], by simp [wtab]⟩
  | query x k ih =>
    intro L
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L
    | none =>
      obtain ⟨L', hL'⟩ := ih (O x) (L ++ [(x, O x)])
      exact ⟨(x, O x) :: L', by simp [hL']⟩

lemma wtab_bind' (O : D → A) {β : Type} (c : OComp D A α) (f : α → OComp D A β) :
    ∀ L, Cons O L → wtab O (c.bind' f) L = wtab O (f (c.eval O)) (wtab O c L) := by
  induction c with
  | ret a => intro L _; rfl
  | query x k ih =>
    intro L hL
    simp only [OComp.bind', wtab, OComp.eval]
    cases h : L.lookup x with
    | some v =>
      have := cons_lookup hL h; subst this
      exact ih _ L hL
    | none => exact ih _ _ (cons_append hL x)

lemma lookup_isSome_of_mem {L : List (D × A)} {x : D} (h : x ∈ L.map Prod.fst) :
    (L.lookup x).isSome := by
  rw [List.lookup_isSome_iff]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, by simp⟩

lemma pair_mem_of_cons {O : D → A} {L : List (D × A)} (hL : Cons O L) {x : D}
    (h : x ∈ L.map Prod.fst) : (x, O x) ∈ L := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have := hL p hp
  rw [this]; exact hp

/-- Every traced point is in the final table. -/
lemma trace_sub_wtab (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → ∀ p ∈ c.trace O, p ∈ wtab O c L := by
  induction c with
  | ret a => intro L _ p hp; simp [OComp.trace] at hp
  | query x k ih =>
    intro L hL p hp
    simp only [OComp.trace, List.mem_cons] at hp
    simp only [wtab]
    cases h : L.lookup x with
    | some v =>
      have hv := cons_lookup hL h; subst hv
      rcases hp with rfl | hp
      · obtain ⟨L', hL'⟩ := wtab_prefix O (k (O x)) L
        simp only; rw [hL']; exact List.mem_append_left _ (mem_of_lookup h)
      · exact ih _ L hL p hp
    | none =>
      simp only
      rcases hp with rfl | hp
      · obtain ⟨L', hL'⟩ := wtab_prefix O (k (O x)) (L ++ [(x, O x)])
        rw [hL']; simp
      · exact ih _ _ (cons_append hL x) p hp

/-- Entries of the final table are old entries or traced points. -/
lemma wtab_keys (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → ∀ p ∈ wtab O c L, p ∈ L ∨ p ∈ c.trace O := by
  induction c with
  | ret a => intro L _ p hp; exact Or.inl hp
  | query x k ih =>
    intro L hL p hp
    simp only [wtab] at hp
    simp only [OComp.trace, List.mem_cons]
    cases h : L.lookup x with
    | some v =>
      rw [h] at hp
      have hv := cons_lookup hL h; subst hv
      rcases ih _ L hL p hp with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    | none =>
      rw [h] at hp
      rcases ih _ _ (cons_append hL x) p hp with h1 | h1
      · simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)

lemma wtab_length (O : D → A) (c : OComp D A α) :
    ∀ n L, c.Bounded n → (wtab O c L).length ≤ L.length + n := by
  induction c with
  | ret a => intro n L _; simp [wtab]
  | query x k ih =>
    intro n L hb
    rw [OComp.bounded_query] at hb
    simp only [wtab]
    cases h : L.lookup x with
    | some v => have := ih v (n - 1) L (hb.2 v); simp only; omega
    | none =>
      have := ih (O x) (n - 1) (L ++ [(x, O x)]) (hb.2 _); simp at this; simp only; omega

/-- Keys of a table stay without duplicates. -/
lemma wtab_nodup (O : D → A) (c : OComp D A α) :
    ∀ L, (L.map Prod.fst).Nodup → ((wtab O c L).map Prod.fst).Nodup := by
  induction c with
  | ret a => intro L h; exact h
  | query x k ih =>
    intro L hL
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L hL
    | none =>
      apply ih
      rw [List.lookup_eq_none_iff] at h
      simp only [List.map_append, List.map_cons, List.map_nil]
      apply List.Nodup.append hL (List.nodup_singleton _)
      simp only [List.disjoint_singleton]
      intro hm
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
      have := h p hp; simp [hpx] at this

lemma wtab_update {O O' : D → A} (x : D) (hO : ∀ z, z ≠ x → O z = O' z) (c : OComp D A α) :
    ∀ L, (L.lookup x).isSome → wtab O c L = wtab O' c L := by
  induction c with
  | ret a => intros; rfl
  | query z k ih =>
    intro L hx
    simp only [wtab]
    cases h : L.lookup z with
    | some v => exact ih v L hx
    | none =>
      have hz : z ≠ x := by
        intro e; subst e; rw [h] at hx; simp at hx
      simp only [hO z hz]
      apply ih
      rw [List.lookup_append]; cases hh : L.lookup x <;> simp_all

end Tab

end CityBCS

-- ===== Exp =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section Exp

variable {D A α : Type} [DecidableEq D] [Fintype D] {β : D → Type} [∀ x, Fintype (β x)]
  [∀ x, DecidableEq (β x)]

/-- The oracle induced by a dependent function and an embedding of answers. -/
def embO (emb : (x : D) → β x → A) (H : (x : D) → β x) : D → A := fun x => emb x (H x)

lemma card_pi_ne_zero (hne : ∀ x, Nonempty (β x)) :
    (Fintype.card ((x : D) → β x) : ℝ) ≠ 0 := by
  have : Nonempty ((x : D) → β x) := ⟨fun x => Classical.choice (hne x)⟩
  exact_mod_cast Fintype.card_ne_zero

/-- **Potential-function (lazy sampling) lemma.** If the potential `Ψ` of the table does not
increase in expectation when a fresh point gets a uniform answer, then its expectation after
any table run is at most its initial value. -/
lemma exp_wtab (emb : (x : D) → β x → A) (Ψ : List (D × A) → ℝ) (hne : ∀ x, Nonempty (β x))
    (hΨ : ∀ L x, L.lookup x = none →
      (∑ v : β x, Ψ (L ++ [(x, emb x v)])) / Fintype.card (β x) ≤ Ψ L)
    (c : OComp D A α) : ∀ L,
      (∑ H : ((x : D) → β x), Ψ (wtab (embO emb H) c L)) / Fintype.card ((x : D) → β x)
        ≤ Ψ L := by
  have hc := card_pi_ne_zero (D := D) (β := β) hne
  induction c with
  | ret a =>
    intro L
    simp only [wtab, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; rfl
  | query x k ih =>
    intro L
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L
    | none =>
      simp only
      let G : ((y : D) → β y) → β x → ℝ := fun H v =>
        Ψ (wtab (embO emb H) (k (emb x v)) (L ++ [(x, emb x v)]))
      have hG : ∀ H w v, G (Function.update H x w) v = G H v := by
        intro H w v
        simp only [G]
        congr 1
        apply wtab_update x
        · intro z hz; simp [embO, Function.update_of_ne hz]
        · rw [List.lookup_append]; cases L.lookup x <;> simp
      have e : ∀ H : ((y : D) → β y), Ψ (wtab (embO emb H) (k (embO emb H x))
          (L ++ [(x, embO emb H x)])) = G H (H x) := fun H => rfl
      simp only [e]
      rw [sum_split_eval x G hG, Finset.sum_div]
      refine le_trans ?_ (hΨ L x h)
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro v _
      rw [div_div, mul_comm, ← div_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact ih _ _

/-- Bad event along a table: some entry is bad relative to the entries before it. -/
def badAux (B : List (D × A) → D → A → Prop) : List (D × A) → List (D × A) → Prop
  | _, [] => False
  | acc, p :: rest => B acc p.1 p.2 ∨ badAux B (acc ++ [p]) rest

/-- Accumulated cost along a table. -/
noncomputable def costAux (δ : List (D × A) → D → ℝ) : List (D × A) → List (D × A) → ℝ
  | _, [] => 0
  | acc, p :: rest => δ acc p.1 + costAux δ (acc ++ [p]) rest

lemma badAux_append (B : List (D × A) → D → A → Prop) (L : List (D × A)) :
    ∀ acc p, badAux B acc (L ++ [p]) ↔ badAux B acc L ∨ B (acc ++ L) p.1 p.2 := by
  induction L with
  | nil => intro acc p; simp [badAux]
  | cons q L ih =>
    intro acc p
    simp only [List.cons_append, badAux, ih, List.append_assoc, List.singleton_append]
    tauto

lemma costAux_append (δ : List (D × A) → D → ℝ) (L : List (D × A)) :
    ∀ acc p, costAux δ acc (L ++ [p]) = costAux δ acc L + δ (acc ++ L) p.1 := by
  induction L with
  | nil => intro acc p; simp [costAux]
  | cons q L ih =>
    intro acc p
    simp only [List.cons_append, costAux, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

lemma not_badAux (B : List (D × A) → D → A → Prop) (L : List (D × A)) :
    ∀ acc, ¬ badAux B acc L → ∀ L₁ p L₂, L = L₁ ++ p :: L₂ → ¬ B (acc ++ L₁) p.1 p.2 := by
  induction L with
  | nil => intro acc _ L₁ p L₂ h; simp at h
  | cons q L ih =>
    intro acc hb L₁ p L₂ h
    simp only [badAux, not_or] at hb
    cases L₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using hb.1
    | cons q' L₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (acc ++ [q]) hb.2 L₁ p L₂ h
      simpa using this

lemma costAux_len (g : ℕ → ℝ) (L : List (D × A)) :
    ∀ acc, costAux (fun L _ => g L.length) acc L =
      ∑ j ∈ Finset.range L.length, g (acc.length + j) := by
  induction L with
  | nil => intro; simp [costAux]
  | cons q L ih =>
    intro acc
    simp only [costAux, ih, List.length_append, List.length_cons, List.length_nil]
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _; congr 1; omega

lemma costAux_key (g : D → ℝ) (L : List (D × A)) :
    ∀ acc, costAux (fun _ x => g x) acc L = (L.map (fun p => g p.1)).sum := by
  induction L with
  | nil => intro; simp [costAux]
  | cons q L ih => intro acc; simp [costAux, ih]

/-- **Bad-event bound.** If a fresh point's uniform answer is bad with probability at most
`δ L x`, the probability that the table run contains a bad entry is at most the expected
accumulated cost. -/
lemma bad_bound (emb : (x : D) → β x → A) (B : List (D × A) → D → A → Prop)
    (δ : List (D × A) → D → ℝ) (hne : ∀ x, Nonempty (β x))
    (hB : ∀ L x, L.lookup x = none → prob (fun v : β x => B L x (emb x v)) ≤ δ L x)
    (c : OComp D A α) :
    prob (fun H : ((x : D) → β x) => badAux B [] (wtab (embO emb H) c [])) ≤
      (∑ H : ((x : D) → β x), costAux δ [] (wtab (embO emb H) c [])) /
        Fintype.card ((x : D) → β x) := by
  let Ψ : List (D × A) → ℝ := fun L => ind (badAux B [] L) - costAux δ [] L
  have hΨ : ∀ L x, L.lookup x = none →
      (∑ v : β x, Ψ (L ++ [(x, emb x v)])) / Fintype.card (β x) ≤ Ψ L := by
    intro L x hx
    have hcx : (Fintype.card (β x) : ℝ) ≠ 0 := by
      have := hne x; exact_mod_cast Fintype.card_ne_zero
    have hpos : (0 : ℝ) < Fintype.card (β x) := by
      have := hne x; exact_mod_cast Fintype.card_pos
    have h1 : ∀ v : β x, Ψ (L ++ [(x, emb x v)]) ≤
        ind (badAux B [] L) + ind (B L x (emb x v)) - costAux δ [] L - δ L x := by
      intro v
      simp only [Ψ, costAux_append, badAux_append, List.nil_append]
      have := ind_or_le (badAux B [] L) (B L x (emb x v))
      linarith
    have h2 := hB L x hx
    rw [prob_eq_sum] at h2
    rw [div_le_iff₀ hpos]
    calc (∑ v : β x, Ψ (L ++ [(x, emb x v)]))
        ≤ ∑ v : β x, (ind (badAux B [] L) + ind (B L x (emb x v)) - costAux δ [] L - δ L x) :=
          Finset.sum_le_sum fun v _ => h1 v
      _ = (ind (badAux B [] L) - costAux δ [] L - δ L x) * Fintype.card (β x) +
            ∑ v : β x, ind (B L x (emb x v)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (ind (badAux B [] L) - costAux δ [] L - δ L x) * Fintype.card (β x) +
            δ L x * Fintype.card (β x) := by
          have := (div_le_iff₀ hpos).mp h2; linarith
      _ = Ψ L * Fintype.card (β x) := by simp only [Ψ]; ring
  have key := exp_wtab emb Ψ hne hΨ c []
  have hc := card_pi_ne_zero (D := D) (β := β) hne
  have hcpos : (0 : ℝ) < Fintype.card ((x : D) → β x) := by
    have : Nonempty ((x : D) → β x) := ⟨fun x => Classical.choice (hne x)⟩
    exact_mod_cast Fintype.card_pos
  simp only [Ψ, badAux, costAux, ind_of_not not_false, sub_zero] at key
  rw [prob_eq_sum]
  simp only [Finset.sum_sub_distrib, sub_div] at key
  linarith

end Exp

end CityBCS

-- ===== Merkle =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section MerkleC

variable {R : Type}

/-- The input of a tree node from the sibling `s` and the current value `p`. -/
def node : Bool → R → R → R × R
  | true, s, p => (s, p)
  | false, s, p => (p, s)

lemma node_inj {b : Bool} {s p s' p' : R} (h : node b s p = node b s' p') : s = s' ∧ p = p' := by
  cases b <;> simp [node] at h <;> tauto

/-- Path verification as an oracle computation (bottom-up, `d` queries). -/
def pathComp : (d : ℕ) → (Fin d → Bool) → R → (Fin d → R) → OComp (R × R) R R
  | 0, _, v, _ => .ret v
  | d + 1, b, v, s => (pathComp d (Fin.tail b) v (Fin.tail s)).bind'
      (fun P => .query (node (b 0) (s 0) P) .ret)

lemma mpr_succ (G : R × R → R) (d : ℕ) (b : Fin (d + 1) → Bool) (v : R) (s : Fin (d + 1) → R) :
    merklePathRoot G (d + 1) b v s =
      G (node (b 0) (s 0) (merklePathRoot G d (Fin.tail b) v (Fin.tail s))) := by
  simp only [merklePathRoot]; cases b 0 <;> rfl

lemma eval_pathComp (G : R × R → R) :
    ∀ d b v s, (pathComp d b v s).eval G = merklePathRoot G d b v s := by
  intro d
  induction d with
  | zero => intro b v s; rfl
  | succ d ih =>
    intro b v s
    simp only [pathComp, OComp.eval_bind', OComp.eval, ih, mpr_succ]

lemma bounded_pathComp : ∀ d b v s, (pathComp (R := R) d b v s).Bounded d := by
  intro d
  induction d with
  | zero => intro b v s; trivial
  | succ d ih =>
    intro b v s
    exact OComp.bounded_bind' _ _ d 1 (ih _ _ _) (fun P => by
      rw [OComp.bounded_query]; exact ⟨by omega, fun _ => OComp.bounded_ret _ _⟩)

lemma trace_pathComp_succ (G : R × R → R) (d : ℕ) (b : Fin (d + 1) → Bool) (v : R)
    (s : Fin (d + 1) → R) :
    (pathComp (d + 1) b v s).trace G = (pathComp d (Fin.tail b) v (Fin.tail s)).trace G ++
      [(node (b 0) (s 0) (merklePathRoot G d (Fin.tail b) v (Fin.tail s)),
        G (node (b 0) (s 0) (merklePathRoot G d (Fin.tail b) v (Fin.tail s))))] := by
  simp only [pathComp, OComp.trace_bind', eval_pathComp, OComp.trace]

lemma path_collision (G : R × R → R) :
    ∀ d b v s v' s', v ≠ v' → merklePathRoot G d b v s = merklePathRoot G d b v' s' →
      ∃ u u', u ≠ u' ∧ G u = G u' ∧ (u, G u) ∈ (pathComp d b v s).trace G ∧
        (u', G u') ∈ (pathComp d b v' s').trace G := by
  intro d
  induction d with
  | zero => intro b v s v' s' hne heq; exact absurd heq hne
  | succ d ih =>
    intro b v s v' s' hne heq
    rw [mpr_succ, mpr_succ] at heq
    rw [trace_pathComp_succ, trace_pathComp_succ]
    by_cases hu : node (b 0) (s 0) (merklePathRoot G d (Fin.tail b) v (Fin.tail s)) =
        node (b 0) (s' 0) (merklePathRoot G d (Fin.tail b) v' (Fin.tail s'))
    · obtain ⟨-, hp⟩ := node_inj hu
      obtain ⟨u, u', h1, h2, h3, h4⟩ := ih _ _ _ _ _ hne hp
      exact ⟨u, u', h1, h2, List.mem_append_left _ h3, List.mem_append_left _ h4⟩
    · exact ⟨_, _, hu, heq, by simp, by simp⟩

end MerkleC

section Nodup

variable {D A : Type} [DecidableEq D]

/-- Without bad entries, answers of `p`-entries are distinct. -/
lemma nodup_of_not_bad (B : List (D × A) → D → A → Prop) (p : D × A → Bool)
    (hB : ∀ L x v, p (x, v) → v ∈ (L.filter p).map Prod.snd → B L x v) :
    ∀ (L acc : List (D × A)), ¬ badAux B acc L → ((acc.filter p).map Prod.snd).Nodup →
      (((acc ++ L).filter p).map Prod.snd).Nodup := by
  intro L
  induction L with
  | nil => intro acc _ h; simpa using h
  | cons q L ih =>
    intro acc hb hn
    simp only [badAux, not_or] at hb
    have : acc ++ q :: L = (acc ++ [q]) ++ L := by simp
    rw [this]
    apply ih _ hb.2
    rw [List.filter_append]
    by_cases hq : p q
    · have hq' : p (q.1, q.2) := hq
      simp only [List.filter_cons, hq, if_true, List.filter_nil, List.map_append,
        List.map_cons, List.map_nil]
      apply List.Nodup.append hn (List.nodup_singleton _)
      rw [List.disjoint_singleton]
      intro hm; exact hb.1 (hB acc q.1 q.2 hq' hm)
    · simp only [List.filter_cons, hq, List.filter_nil, List.append_nil]
      simpa using hn

end Nodup

lemma sum_range_cast (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_mono {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.range a, g j ≤ ∑ j ∈ Finset.range b, g j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun j _ _ => hg j)

theorem merkle_binding_proof {R : Type} [Fintype R] [DecidableEq R] (d q : ℕ)
    (A : OAdv Unit (R × R) R (R × (Fin d → Bool) × (R × (Fin d → R)) × (R × (Fin d → R))))
    (hA : A.Bounded q) :
    advMerkleBind A ≤
      (((q + 2 * d : ℕ) : ℝ) * ((q + 2 * d : ℕ) - 1 : ℝ) / 2) / Fintype.card R := by
  set T := q + 2 * d with hT
  have hT0 : (0 : ℝ) ≤ ((T : ℝ) * ((T : ℝ) - 1) / 2) / Fintype.card R := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ T := by exact_mod_cast h
      have : 0 ≤ (T : ℝ) * ((T : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
  unfold advMerkleBind
  rcases isEmpty_or_nonempty R with hR | hR
  · refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; exact hT0)
    intro w h; exact IsEmpty.false ((A.comp w.1 ()).eval w.2).1
  apply prob_prod_le _ _ hT0
  intro ω
  set c := A.comp ω ()
  let g : (R × (Fin d → Bool) × (R × (Fin d → R)) × (R × (Fin d → R))) → OComp (R × R) R R :=
    fun o => (pathComp d o.2.1 o.2.2.1.1 o.2.2.1.2).bind'
      (fun _ => pathComp d o.2.1 o.2.2.2.1 o.2.2.2.2)
  let c' := c.bind' g
  have hb : c'.Bounded T := by
    rw [hT, show q + 2 * d = q + (d + d) by ring]
    exact OComp.bounded_bind' c g q (d + d) (hA ω ()) (fun o =>
      OComp.bounded_bind' _ _ d d (bounded_pathComp _ _ _ _) (fun _ => bounded_pathComp _ _ _ _))
  let B : List ((R × R) × R) → R × R → R → Prop := fun L _ v => v ∈ L.map Prod.snd
  let emb : (x : R × R) → (fun _ => R) x → R := fun _ v => v
  have hpt : ∀ G : R × R → R,
      ((c.eval G).2.2.1.1 ≠ (c.eval G).2.2.2.1 ∧
        merklePathRoot G d (c.eval G).2.1 (c.eval G).2.2.1.1 (c.eval G).2.2.1.2 = (c.eval G).1 ∧
          merklePathRoot G d (c.eval G).2.1 (c.eval G).2.2.2.1 (c.eval G).2.2.2.2 =
            (c.eval G).1) →
      badAux B [] (wtab (embO emb G) c' []) := by
    intro G hw
    by_contra hbad
    have hO : embO emb G = G := rfl
    rw [hO] at hbad
    set o := c.eval G
    obtain ⟨hne, h1, h2⟩ := hw
    obtain ⟨u, u', huu, hGu, hu, hu'⟩ :=
      path_collision G d o.2.1 o.2.2.1.1 o.2.2.1.2 o.2.2.2.1 o.2.2.2.2 hne (h1.trans h2.symm)
    have htr : c'.trace G = c.trace G ++ ((pathComp d o.2.1 o.2.2.1.1 o.2.2.1.2).trace G ++
        (pathComp d o.2.1 o.2.2.2.1 o.2.2.2.2).trace G) := by
      simp only [c', g, OComp.trace_bind']; rfl
    have hsub := trace_sub_wtab G c' [] (by simp [Cons])
    have m1 : (u, G u) ∈ wtab G c' [] := hsub _ (by rw [htr]; simp [hu])
    have m2 : (u', G u') ∈ wtab G c' [] := hsub _ (by rw [htr]; simp [hu'])
    have hnd := nodup_of_not_bad B (fun _ => true) (fun L x v _ hv => by simpa [B] using hv)
      (wtab G c' []) [] hbad (by simp)
    simp only [List.nil_append, List.filter_true] at hnd
    have := List.inj_on_of_nodup_map hnd m1 m2 hGu
    exact huu (congrArg Prod.fst this)
  refine le_trans (prob_mono (F := fun G => badAux B [] (wtab (embO emb G) c' [])) hpt) ?_
  have hne : ∀ x : R × R, Nonempty ((fun _ => R) x) := fun _ => hR
  have hBd : ∀ (L : List ((R × R) × R)) (x : R × R),
      prob (fun v : (fun _ => R) x => B L x (emb x v)) ≤
        (fun L _ => ((L.length : ℝ) / Fintype.card R)) L x := by
    intro L x
    refine le_trans (prob_le_card _ (L.map Prod.snd).toFinset (fun v hv => by
      simpa [B, emb] using hv)) ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have := List.toFinset_card_le (L.map Prod.snd)
    simp only [List.length_map] at this
    exact_mod_cast this
  refine le_trans (bad_bound emb B _ hne (fun L x _ => hBd L x) c') ?_
  apply avg_le _ _ hT0
  intro G
  rw [costAux_len (fun j => (j : ℝ) / Fintype.card R)]
  simp only [List.length_nil, zero_add]
  have hl := wtab_length (embO emb G) c' T [] hb
  simp only [List.length_nil, zero_add] at hl
  refine le_trans (sum_range_mono (fun j => div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg _)) hl) ?_
  rw [← Finset.sum_div, sum_range_cast]

end CityBCS

-- ===== MExt =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section TabRun
variable {D A α : Type} [DecidableEq D]

/-- Run a computation answering only from the table (`none` if it needs a fresh point). -/
def tabRun (L : List (D × A)) : OComp D A α → Option α
  | .ret a => some a
  | .query x k =>
    match L.lookup x with
    | some v => tabRun L (k v)
    | none => none

lemma lookup_of_cons {O : D → A} {L : List (D × A)} (hL : Cons O L) {x : D}
    (h : x ∈ L.map Prod.fst) : L.lookup x = some (O x) := by
  have := lookup_isSome_of_mem h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
  rw [hv, cons_lookup hL hv]

lemma tabRun_eq (O : D → A) (L : List (D × A)) (hL : Cons O L) (c : OComp D A α)
    (h : ∀ p ∈ c.trace O, p.1 ∈ L.map Prod.fst) : tabRun L c = some (c.eval O) := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [OComp.trace, List.mem_cons, forall_eq_or_imp] at h
    simp only [tabRun, OComp.eval, lookup_of_cons hL h.1]
    exact ih _ h.2

end TabRun

section Ext
variable {R : Type} [DecidableEq R]

lemma ext_claim (G : R × R → R) (tr L1 L2 : List ((R × R) × R))
    (hnd : ((L1 ++ L2).map Prod.snd).Nodup) (htrL : ∀ e ∈ tr, e ∈ L1)
    (hL1tr : ∀ e ∈ L1, e ∈ tr)
    (hcomp : ∀ e ∈ L1, ∀ e' ∈ L2, e'.2 ≠ e.1.1 ∧ e'.2 ≠ e.1.2) :
    ∀ d b v s h, (∀ p ∈ (pathComp d b v s).trace G, p ∈ L1 ++ L2) →
      merklePathRoot G d b v s = h → (∀ e' ∈ L2, e'.2 ≠ h) → merkleExt tr d h b = v := by
  intro d
  induction d with
  | zero => intro b v s h _ hm _; simp only [merkleExt]; rw [← hm]; rfl
  | succ d ih =>
    intro b v s h htr hm hprot
    rw [mpr_succ] at hm
    rw [trace_pathComp_succ] at htr
    set P := merklePathRoot G d (Fin.tail b) v (Fin.tail s)
    set u := node (b 0) (s 0) P
    have hu : (u, G u) ∈ L1 ++ L2 := htr _ (List.mem_append_right _ (List.mem_singleton_self _))
    have htr' : ∀ p ∈ (pathComp d (Fin.tail b) v (Fin.tail s)).trace G, p ∈ L1 ++ L2 :=
      fun p hp => htr p (List.mem_append_left _ hp)
    rcases List.mem_append.mp hu with hu1 | hu2
    · have hut : (u, G u) ∈ tr := hL1tr _ hu1
      have hsome : (tr.find? (fun e => decide (e.2 = h))).isSome := by
        rw [List.find?_isSome]; exact ⟨_, hut, by simp only [decide_eq_true_eq]; exact hm⟩
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
      have he2 : e.2 = h := by simpa using List.find?_some he
      have hemem : e ∈ L1 ++ L2 := List.mem_append_left _ (htrL _ (List.mem_of_find?_eq_some he))
      have heq : e = (u, G u) := List.inj_on_of_nodup_map hnd hemem hu (he2.trans hm.symm)
      have hP : (if b 0 = true then u.2 else u.1) = P := by
        simp only [u]; cases b 0 <;> rfl
      simp only [merkleExt, he, heq, hP]
      apply ih _ _ _ P htr' rfl
      intro e' he'
      have := hcomp _ hu1 e' he'
      rw [← hP]
      cases hb : b 0 <;> simp_all
    · exact absurd hm (hprot _ hu2)

end Ext

theorem merkle_extract_proof {R : Type} [Fintype R] [DecidableEq R] (d q₁ q₂ : ℕ)
    (A : MerkleAdv R d) (hA : A.Bounded q₁ q₂) :
    advMerkleExt A ≤ (3 * ((q₁ + q₂ + d : ℕ) : ℝ) ^ 2) / (2 * Fintype.card R) := by
  set T := q₁ + q₂ + d with hT
  have hT0 : (0 : ℝ) ≤ (3 * (T : ℝ) ^ 2) / (2 * Fintype.card R) := by positivity
  unfold advMerkleExt
  rcases isEmpty_or_nonempty R with hR | hR
  · refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; exact hT0)
    intro w h; exact IsEmpty.false ((A.commit w.1).eval w.2).1
  apply prob_prod_le _ _ hT0
  intro ω
  set c1 := A.commit ω
  let g : R × A.St → OComp (R × R) R R := fun p =>
    (A.opening ω p.2).bind' (fun o => pathComp d o.1 o.2.1 o.2.2)
  let c' := c1.bind' g
  have hb : c'.Bounded T := by
    rw [hT, add_assoc]
    exact OComp.bounded_bind' c1 g q₁ (q₂ + d) (hA ω).1 (fun p =>
      OComp.bounded_bind' _ _ q₂ d ((hA ω).2 p.2) (fun _ => bounded_pathComp _ _ _ _))
  let comps : List ((R × R) × R) → List R := fun L => L.map (·.1.1) ++ L.map (·.1.2)
  let tgt : List ((R × R) × R) → List R := fun L =>
    L.map Prod.snd ++ comps L ++ ((tabRun L c1).map (·.1)).toList
  let B : List ((R × R) × R) → R × R → R → Prop := fun L _ v => v ∈ tgt L
  let emb : (x : R × R) → (fun _ => R) x → R := fun _ v => v
  have hpt : ∀ G : R × R → R,
      (merklePathRoot G d ((A.opening ω (c1.eval G).2).eval G).1
          ((A.opening ω (c1.eval G).2).eval G).2.1 ((A.opening ω (c1.eval G).2).eval G).2.2 =
          (c1.eval G).1 ∧
        ((A.opening ω (c1.eval G).2).eval G).2.1 ≠
          merkleExt (c1.trace G) d (c1.eval G).1 ((A.opening ω (c1.eval G).2).eval G).1) →
      badAux B [] (wtab (embO emb G) c' []) := by
    intro G hw
    by_contra hbad
    have hO : embO emb G = G := rfl
    rw [hO] at hbad
    set o := (A.opening ω (c1.eval G).2).eval G with ho
    obtain ⟨hv, hne⟩ := hw
    set L1 := wtab G c1 []
    have hcons0 : Cons G ([] : List ((R × R) × R)) := by simp [Cons]
    have hL1c : Cons G L1 := wtab_cons G c1 [] hcons0
    have hLf : wtab G c' [] = wtab G (g (c1.eval G)) L1 := wtab_bind' G c1 g [] hcons0
    obtain ⟨L2, hL2⟩ := wtab_prefix G (g (c1.eval G)) L1
    rw [hLf, hL2] at hbad
    have hLfc : Cons G (L1 ++ L2) := hL2 ▸ wtab_cons G _ L1 hL1c
    have hnd := nodup_of_not_bad B (fun _ => true) (fun L x v _ hv => by
      simp only [B, tgt, List.filter_true] at hv ⊢; simp [hv]) (L1 ++ L2) [] hbad (by simp)
    simp only [List.nil_append, List.filter_true] at hnd
    have htrL : ∀ e ∈ c1.trace G, e ∈ L1 := trace_sub_wtab G c1 [] hcons0
    have hL1tr : ∀ e ∈ L1, e ∈ c1.trace G := by
      intro e he
      rcases wtab_keys G c1 [] hcons0 e he with h | h
      · simp at h
      · exact h
    have hnb : ∀ a e' b', L2 = a ++ e' :: b' → ¬ B (L1 ++ a) e'.1 e'.2 := by
      intro a e' b' h
      have := not_badAux B (L1 ++ L2) [] hbad (L1 ++ a) e' b' (by rw [h]; simp)
      simpa using this
    have hcomp : ∀ e ∈ L1, ∀ e' ∈ L2, e'.2 ≠ e.1.1 ∧ e'.2 ≠ e.1.2 := by
      intro e he e' he'
      obtain ⟨a, b', rfl⟩ := List.mem_iff_append.mp he'
      have := hnb a e' b' rfl
      simp only [B, tgt, comps, List.mem_append, List.mem_map, not_or, not_exists, not_and] at this
      refine ⟨fun h => this.1.2.1 e (Or.inl he) h.symm,
        fun h => this.1.2.2 e (Or.inl he) h.symm⟩
    have hprot : ∀ e' ∈ L2, e'.2 ≠ (c1.eval G).1 := by
      intro e' he'
      obtain ⟨a, b', rfl⟩ := List.mem_iff_append.mp he'
      have := hnb a e' b' rfl
      have hrun : tabRun (L1 ++ a) c1 = some (c1.eval G) := by
        apply tabRun_eq G _ _ c1
        · intro p hp; simp only [List.map_append, List.mem_append]
          exact Or.inl (List.mem_map_of_mem (htrL p hp))
        · intro p hp; exact hLfc p (by
            rcases List.mem_append.mp hp with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (by simp [h]))
      simp only [B, tgt, hrun, List.mem_append, Option.map_some, Option.toList_some,
        List.mem_singleton, not_or] at this
      exact this.2
    have hpath : ∀ p ∈ (pathComp d o.1 o.2.1 o.2.2).trace G, p ∈ L1 ++ L2 := by
      intro p hp
      have hs := trace_sub_wtab G (g (c1.eval G)) L1 hL1c p (by
        simp only [g, OComp.trace_bind', ← ho]; exact List.mem_append_right _ hp)
      rw [hL2] at hs; exact hs
    exact hne (ext_claim G (c1.trace G) L1 L2 hnd htrL hL1tr hcomp d o.1 o.2.1 o.2.2 _ hpath hv
      hprot).symm
  refine le_trans (prob_mono (F := fun G => badAux B [] (wtab (embO emb G) c' [])) hpt) ?_
  have hne : ∀ x : R × R, Nonempty ((fun _ => R) x) := fun _ => hR
  have hBd : ∀ (L : List ((R × R) × R)) (x : R × R),
      prob (fun v : (fun _ => R) x => B L x (emb x v)) ≤
        (fun L _ => ((3 * L.length + 1 : ℕ) : ℝ) / Fintype.card R) L x := by
    intro L x
    refine le_trans (prob_le_card _ (tgt L).toFinset (fun v hv => by
      simpa [B, emb] using hv)) ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h1 := List.toFinset_card_le (tgt L)
    have h2 : (tgt L).length ≤ 3 * L.length + 1 := by
      simp only [tgt, comps, List.length_append, List.length_map]
      have : ((tabRun L c1).map (·.1)).toList.length ≤ 1 := by
        cases tabRun L c1 <;> simp
      omega
    exact_mod_cast h1.trans h2
  refine le_trans (bad_bound emb B _ hne (fun L x _ => hBd L x) c') ?_
  apply avg_le _ _ hT0
  intro G
  rw [costAux_len (fun j => ((3 * j + 1 : ℕ) : ℝ) / Fintype.card R)]
  simp only [List.length_nil, zero_add]
  have hl := wtab_length (embO emb G) c' T [] hb
  simp only [List.length_nil, zero_add] at hl
  refine le_trans (sum_range_mono (fun j => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) hl) ?_
  rw [← Finset.sum_div]
  have hs : ∑ j ∈ Finset.range T, ((3 * j + 1 : ℕ) : ℝ) = 3 * (T * (T - 1) / 2) + T := by
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast]; simp
  rw [hs, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
  have : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have hT1 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  nlinarith

end CityBCS

open CityBCS in
theorem solution {R : Type} [Fintype R] [DecidableEq R] (d q₁ q₂ : ℕ)
    (A : MerkleAdv R d) (hA : A.Bounded q₁ q₂) :
    advMerkleExt A ≤ (3 * ((q₁ + q₂ + d : ℕ) : ℝ) ^ 2) / (2 * Fintype.card R) :=
  CityBCS.merkle_extract_proof d q₁ q₂ A hA
