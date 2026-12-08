-- Prove2me | solution 1 for CityROM.ro_commit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:38.135485+00:00
-- url     : https://prove2.me/submissions/882a89f6-2f98-4c19-99cb-db03a3de7dd5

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

section Lazy
variable {D R α : Type}

/-- `H` overridden by the table `L`. -/
def ovr [DecidableEq D] (L : List (D × R)) (H : D → R) : D → R :=
  fun x => (L.lookup x).getD (H x)

lemma ovr_nil [DecidableEq D] (H : D → R) : ovr [] H = H := by
  funext x; simp [ovr]

lemma ovr_append_of_none [DecidableEq D] (L : List (D × R)) (H : D → R) (x : D)
    (hx : L.lookup x = none) : ovr (L ++ [(x, H x)]) H = ovr L H := by
  funext z
  simp only [ovr, List.lookup_append]
  rcases hL : L.lookup z with _ | r
  · by_cases hz : z = x
    · subst hz; simp
    · have hb : (z == x) = false := beq_eq_false_iff_ne.mpr hz
      simp [List.lookup, hb]
  · simp

lemma ovr_update_of_mem [DecidableEq D] (L : List (D × R)) (H : D → R) (x : D) (v w : R) :
    ovr (L ++ [(x, v)]) (Function.update H x w) = ovr (L ++ [(x, v)]) H := by
  funext z
  simp only [ovr, List.lookup_append]
  by_cases hz : z = x
  · subst hz
    cases L.lookup z <;> simp
  · simp [hz]

lemma bounded_query {Q : Type} (x : Q) (k : R → OComp Q R α) (n : ℕ) :
    (OComp.query x k).Bounded n ↔ 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := by
  simp [OComp.Bounded, OComp.NumQ]

lemma lazy_update [DecidableEq D] [Inhabited R] {m : ℕ} (c : OComp D R α) :
    ∀ (L : List (D × R)) (t : Fin m → R) (j : Fin m) (w : R), j.val < L.length →
      c.lazy (Function.update t j w) L = c.lazy t L := by
  induction c with
  | ret a => intros; rfl
  | query x k ih =>
    intro L t j w hj
    simp only [OComp.lazy]
    cases h : L.lookup x with
    | some r => exact ih r L t j w hj
    | none =>
      simp only
      by_cases hl : L.length < m
      · simp only [hl, dite_true]
        have hne : (⟨L.length, hl⟩ : Fin m) ≠ j := by
          intro he; rw [← he] at hj; simp at hj
        rw [Function.update_of_ne hne]
        exact ih _ _ t j w (by simp; omega)
      · simp only [hl, dite_false]
        exact ih _ _ t j w (by simp; omega)

theorem lazy_gen [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R] (q : ℕ)
    (E : α → Prop) (c : OComp D R α) :
    ∀ (n : ℕ) (L : List (D × R)), c.Bounded n → L.length + n ≤ q →
      prob (fun t : Fin q → R => E (c.lazy t L)) =
        prob (fun H : D → R => E (c.eval (ovr L H))) := by
  induction c with
  | ret a =>
    intro n L _ _
    simp only [OComp.lazy, OComp.eval]
    rw [prob_const, prob_const]
  | query x k ih =>
    intro n L hb hn
    rw [bounded_query] at hb
    obtain ⟨hn0, hk⟩ := hb
    simp only [OComp.lazy, OComp.eval]
    cases h : L.lookup x with
    | some r =>
      have : ovr L = fun H z => ((L.lookup z).getD (H z)) := rfl
      have hx : ∀ H : D → R, ovr L H x = r := by intro H; simp [ovr, h]
      simp only [hx]
      exact ih r (n - 1) L (hk r) (by omega)
    | none =>
      simp only
      have hl : L.length < q := by omega
      simp only [hl, dite_true]
      have hx : ∀ H : D → R, ovr L H x = H x := by intro H; simp [ovr, h]
      simp only [hx]
      -- left side
      have hL := prob_split (I := Fin q) (R := R) ⟨L.length, hl⟩
        (fun t v => E ((k v).lazy t (L ++ [(x, v)])))
        (fun t w v => by
          rw [lazy_update]
          simp)
      rw [hL]
      -- right side
      have hR0 : ∀ H : D → R, E ((k (H x)).eval (ovr L H)) ↔
          E ((k (H x)).eval (ovr (L ++ [(x, H x)]) H)) := by
        intro H; rw [ovr_append_of_none L H x h]
      rw [prob_congr hR0]
      have hR := prob_split (I := D) (R := R) x
        (fun H v => E ((k v).eval (ovr (L ++ [(x, v)]) H)))
        (fun H w v => by rw [ovr_update_of_mem])
      rw [hR]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      exact ih v (n - 1) (L ++ [(x, v)]) (hk v) (by simp; omega)

theorem lazy_eager_proof {D R α : Type} [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R]
    (q : ℕ) (c : OComp D R α) (hc : c.Bounded q) (E : α → Prop) :
    prob (fun H : D → R => E (c.eval H)) = prob (fun t : Fin q → R => E (c.lazy t [])) := by
  rw [lazy_gen q E c q [] hc (by simp)]
  simp only [ovr_nil]

end Lazy

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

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

lemma bounded_bind' (c : OComp Q R α) (f : α → OComp Q R β) (n m : ℕ)
    (hc : c.Bounded n) (hf : ∀ a, (f a).Bounded m) : (c.bind' f).Bounded (n + m) :=
  numQ_bind' _ c f m hf n hc

lemma bounded_ret (a : α) (n : ℕ) : (OComp.ret a : OComp Q R α).Bounded n := trivial

end OComp

section Walk

variable {D R α : Type} [DecidableEq D]

/-- Walk of `c` against `H` with a table of fresh queries; `B L x v` flags a bad fresh
answer `v` at `x` given the current table `L`. Known points are answered from the table. -/
def walk (B : List (D × R) → D → R → Prop) (H : D → R) :
    OComp D R α → List (D × R) → Prop
  | .ret _, _ => False
  | .query x k, L =>
    match L.lookup x with
    | some v => walk B H (k v) L
    | none => B L x (H x) ∨ walk B H (k (H x)) (L ++ [(x, H x)])

/-- Final table of the walk. -/
def wtab (H : D → R) : OComp D R α → List (D × R) → List (D × R)
  | .ret _, L => L
  | .query x k, L =>
    match L.lookup x with
    | some v => wtab H (k v) L
    | none => wtab H (k (H x)) (L ++ [(x, H x)])

lemma lookup_isSome_append (L : List (D × R)) (x y : D) (v : R) (h : (L.lookup x).isSome) :
    ((L ++ [(y, v)]).lookup x).isSome := by
  rw [List.lookup_append]
  cases hh : L.lookup x <;> simp_all

lemma walk_update (B : List (D × R) → D → R → Prop) (H : D → R) (x : D) (w : R)
    (c : OComp D R α) : ∀ L : List (D × R), (L.lookup x).isSome →
      (walk B (Function.update H x w) c L ↔ walk B H c L) := by
  induction c with
  | ret a => intros; rfl
  | query z k ih =>
    intro L hx
    simp only [walk]
    cases h : L.lookup z with
    | some v => exact ih v L hx
    | none =>
      have hz : z ≠ x := by
        intro e; subst e; rw [h] at hx; simp at hx
      simp only [Function.update_of_ne hz]
      rw [ih _ _ (lookup_isSome_append L x z (H z) hx)]

lemma walk_bound [Fintype D] [Fintype R] (B : List (D × R) → D → R → Prop) (m : ℕ → ℕ)
    (hB : ∀ L x, (∑ v : R, ind (B L x v)) ≤ m L.length)
    (c : OComp D R α) : ∀ (n : ℕ) (L : List (D × R)), c.Bounded n →
      prob (fun H : D → R => walk B H c L) ≤
        (∑ i ∈ Finset.range n, (m (L.length + i) : ℝ)) / Fintype.card R := by
  induction c with
  | ret a =>
    intro n L _
    simp only [walk]
    rw [prob_eq_sum]
    simp only [ind_of_not not_false, Finset.sum_const_zero, zero_div]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | query x k ih =>
    intro n L hb
    rw [bounded_query] at hb
    obtain ⟨hn, hk⟩ := hb
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hk
    simp only [walk]
    cases h : L.lookup x with
    | some v =>
      refine le_trans (ih v n' L (hk v)) ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Finset.sum_range_succ]
      linarith [(Nat.cast_nonneg (m (L.length + n')) : (0:ℝ) ≤ _)]
    | none =>
      simp only
      refine le_trans (prob_or_le _ _) ?_
      have h1 : prob (fun H : D → R => B L x (H x)) ≤ (m L.length : ℝ) / Fintype.card R := by
        have := prob_split (I := D) (R := R) x (fun _ v => B L x v) (fun _ _ _ => Iff.rfl)
        rw [this]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        rcases isEmpty_or_nonempty (D → R) with he | he
        · -- impossible unless R empty; then sum over R is empty
          have : IsEmpty R := by
            constructor; intro r; exact he.false (fun _ => r)
          simp
        · simp only [prob_const]
          exact hB L x
      have h2 : prob (fun H : D → R => walk B H (k (H x)) (L ++ [(x, H x)])) ≤
          (∑ i ∈ Finset.range n', (m (L.length + 1 + i) : ℝ)) / Fintype.card R := by
        have := prob_split (I := D) (R := R) x (fun H v => walk B H (k v) (L ++ [(x, v)]))
          (fun H w v => walk_update B H x w (k v) _ (by simp [List.lookup_append, h]))
        rw [this]
        apply avg_le _ _ (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (Nat.cast_nonneg _))
        intro v
        have := ih v n' (L ++ [(x, v)]) (hk v)
        simpa using this
      calc _ ≤ (m L.length : ℝ) / Fintype.card R +
            (∑ i ∈ Finset.range n', (m (L.length + 1 + i) : ℝ)) / Fintype.card R := add_le_add h1 h2
        _ = _ := by
          rw [← add_div, Finset.sum_range_succ']
          congr 1
          rw [add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          congr 2; omega

/-- Table consistent with `H`. -/
def Cons (H : D → R) (L : List (D × R)) : Prop := ∀ p ∈ L, H p.1 = p.2

lemma mem_of_lookup {L : List (D × R)} {x : D} {v : R} (h : L.lookup x = some v) :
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

lemma cons_lookup {H : D → R} {L : List (D × R)} (hL : Cons H L) {x : D} {v : R}
    (h : L.lookup x = some v) : v = H x := (hL _ (mem_of_lookup h)).symm

lemma cons_append {H : D → R} {L : List (D × R)} (hL : Cons H L) (x : D) :
    Cons H (L ++ [(x, H x)]) := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hL p hp
  · rfl

lemma wtab_cons (H : D → R) (c : OComp D R α) :
    ∀ L, Cons H L → Cons H (wtab H c L) := by
  induction c with
  | ret a => intro L h; exact h
  | query x k ih =>
    intro L hL
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L hL
    | none => exact ih _ _ (cons_append hL x)

lemma wtab_prefix (H : D → R) (c : OComp D R α) :
    ∀ L, ∃ L', wtab H c L = L ++ L' := by
  induction c with
  | ret a => intro L; exact ⟨[], by simp [wtab]⟩
  | query x k ih =>
    intro L
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L
    | none =>
      obtain ⟨L', hL'⟩ := ih (H x) (L ++ [(x, H x)])
      exact ⟨(x, H x) :: L', by simp [hL']⟩

lemma lookup_isSome_of_mem {L : List (D × R)} {x : D} (h : x ∈ L.map Prod.fst) :
    (L.lookup x).isSome := by
  rw [List.lookup_isSome_iff]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, by simp⟩

lemma wtab_bind' (H : D → R) {β : Type} (c : OComp D R α) (f : α → OComp D R β) :
    ∀ L, Cons H L → wtab H (c.bind' f) L = wtab H (f (c.eval H)) (wtab H c L) := by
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

lemma walk_bind' (B : List (D × R) → D → R → Prop) (H : D → R) {β : Type}
    (c : OComp D R α) (f : α → OComp D R β) :
    ∀ L, Cons H L → walk B H (c.bind' f) L →
      walk B H c L ∨ walk B H (f (c.eval H)) (wtab H c L) := by
  induction c with
  | ret a => intro L _ h; exact Or.inr h
  | query x k ih =>
    intro L hL hw
    simp only [OComp.bind', walk, wtab, OComp.eval] at hw ⊢
    cases h : L.lookup x with
    | some v =>
      rw [h] at hw
      have := cons_lookup hL h; subst this
      exact ih _ L hL hw
    | none =>
      rw [h] at hw
      simp only at hw ⊢
      rcases hw with hw | hw
      · exact Or.inl (Or.inl hw)
      · rcases ih _ _ (cons_append hL x) hw with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr h'

/-- Invariant preserved along a walk without bad steps. -/
lemma wtab_inv (B : List (D × R) → D → R → Prop) (H : D → R) (Inv : List (D × R) → Prop)
    (hInv : ∀ L x v, Inv L → L.lookup x = none → ¬ B L x v → Inv (L ++ [(x, v)]))
    (c : OComp D R α) : ∀ L, Inv L → ¬ walk B H c L → Inv (wtab H c L) := by
  induction c with
  | ret a => intro L h _; exact h
  | query x k ih =>
    intro L hI hw
    simp only [walk, wtab] at hw ⊢
    cases h : L.lookup x with
    | some v => rw [h] at hw; exact ih v L hI hw
    | none =>
      rw [h] at hw
      simp only [not_or] at hw
      exact ih _ _ (hInv L x _ hI h hw.1) hw.2

lemma mem_wtab_query (H : D → R) (x : D) (k : R → OComp D R α) (L : List (D × R)) :
    x ∈ (wtab H (.query x k) L).map Prod.fst := by
  simp only [wtab]
  cases h : L.lookup x with
  | some v =>
    simp only
    obtain ⟨L', hL'⟩ := wtab_prefix H (k v) L
    rw [hL']
    have := mem_of_lookup h
    simp only [List.map_append, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨_, this, rfl⟩)
  | none =>
    simp only
    obtain ⟨L', hL'⟩ := wtab_prefix H (k (H x)) (L ++ [(x, H x)])
    rw [hL']
    simp

lemma mem_wtab_of_mem (H : D → R) (c : OComp D R α) (L : List (D × R)) (x : D)
    (h : x ∈ L.map Prod.fst) : x ∈ (wtab H c L).map Prod.fst := by
  obtain ⟨L', hL'⟩ := wtab_prefix H c L
  rw [hL']; simp only [List.map_append, List.mem_append]; exact Or.inl h

lemma pair_mem_of_cons {H : D → R} {L : List (D × R)} (hL : Cons H L) {x : D}
    (h : x ∈ L.map Prod.fst) : (x, H x) ∈ L := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have := hL p hp
  rw [this]; exact hp

end Walk

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section Coll

variable {D R : Type}

lemma sum_range_cast (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma mem_wtab_query2 [DecidableEq D] {α : Type} (H : D → R) (x y : D)
    (k : R → OComp D R α) (L : List (D × R)) :
    y ∈ (wtab H (.query x (fun _ => .query y k)) L).map Prod.fst := by
  rw [wtab.eq_2]
  cases L.lookup x with
  | some v => exact mem_wtab_query H y k L
  | none => exact mem_wtab_query H y k _

lemma bounded_two {Q α : Type} (a b : Q) (z : α) :
    (OComp.query a (fun _ => OComp.query b (fun _ => OComp.ret z)) : OComp Q R α).Bounded 2 := by
  simp [bounded_query, OComp.bounded_ret]

lemma bounded_one {Q α : Type} (a : Q) (z : α) :
    (OComp.query a (fun _ => OComp.ret z) : OComp Q R α).Bounded 1 := by
  simp [bounded_query, OComp.bounded_ret]

theorem collision_proof [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (q : ℕ) (A : OAdv Unit D R (D × D)) (hA : A.Bounded q) :
    advColl A ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card R := by
  unfold advColl
  have hc0 : (0 : ℝ) ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card R := by positivity
  apply prob_prod_le _ _ hc0
  intro ω
  set c := A.comp ω ()
  let g : D × D → OComp D R (D × D) := fun p =>
    .query p.1 (fun _ => .query p.2 (fun _ => .ret p))
  let c' := c.bind' g
  let B : List (D × R) → D → R → Prop := fun L _ v => v ∈ L.map Prod.snd
  have hb : c'.Bounded (q + 2) :=
    OComp.bounded_bind' c g q 2 (hA ω ()) (fun p => bounded_two p.1 p.2 p)
  have hB : ∀ L x, (∑ v : R, ind (B L x v)) ≤ ((id L.length : ℕ) : ℝ) := by
    intro L x
    refine le_trans (sum_ind_le_card _ (L.map Prod.snd).toFinset (fun v hv => by simpa [B] using hv)) ?_
    have := List.toFinset_card_le (L.map Prod.snd)
    simp only [List.length_map] at this
    exact_mod_cast this
  have hmono : ∀ H : D → R, ((c.eval H).1 ≠ (c.eval H).2 ∧ H (c.eval H).1 = H (c.eval H).2) →
      walk B H c' [] := by
    intro H ⟨hne, heq⟩
    by_contra hw
    let Inv : List (D × R) → Prop := fun L => (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup
    have hInv : ∀ L x v, Inv L → L.lookup x = none → ¬ B L x v → Inv (L ++ [(x, v)]) := by
      intro L x v hI hx hB'
      rw [List.lookup_eq_none_iff] at hx
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        apply List.Nodup.append hI.1 (List.nodup_singleton _)
        simp only [List.disjoint_singleton]
        intro hm
        obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
        have := hx p hp; simp [hpx] at this
      · simp only [List.map_append, List.map_cons, List.map_nil]
        apply List.Nodup.append hI.2 (List.nodup_singleton _)
        rw [List.disjoint_singleton]
        exact hB'
    have hT := wtab_inv B H Inv hInv c' [] (by simp [Inv]) hw
    have hcons : Cons H (wtab H c' []) := wtab_cons H c' [] (by simp [Cons])
    have hTeq : wtab H c' [] = wtab H (g (c.eval H)) (wtab H c []) :=
      wtab_bind' H c g [] (by simp [Cons])
    have m1 : (c.eval H).1 ∈ (wtab H c' []).map Prod.fst := by
      rw [hTeq]; exact mem_wtab_query H _ _ _
    have m2 : (c.eval H).2 ∈ (wtab H c' []).map Prod.fst := by
      rw [hTeq]; exact mem_wtab_query2 H _ _ _ _
    have p1 := pair_mem_of_cons hcons m1
    have p2 := pair_mem_of_cons hcons m2
    have := List.inj_on_of_nodup_map hT.2 p1 p2 heq
    exact hne (congrArg Prod.fst this)
  refine le_trans (prob_mono hmono) ?_
  refine le_trans (walk_bound B id hB c' (q + 2) [] hb) ?_
  apply le_of_eq
  simp only [List.length_nil, zero_add, id]
  rw [sum_range_cast]; push_cast; ring

theorem preimage_proof [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]
    (q : ℕ) (A : OAdv R D R D) (hA : A.Bounded q) (B : OAdv D D R D) (hB : B.Bounded q) :
    advPre A ≤ ((q : ℝ) + 1) / Fintype.card R ∧ advSec B ≤ ((q : ℝ) + 1) / Fintype.card R := by
  have hc0 : (0 : ℝ) ≤ ((q : ℝ) + 1) / Fintype.card R := by positivity
  constructor
  · unfold advPre
    apply prob_prod_le _ _ hc0
    intro ω
    rw [← prob_equiv (Equiv.prodComm R (D → R))]
    apply prob_prod_le _ _ hc0
    intro y
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    set c := A.comp ω y
    let g : D → OComp D R D := fun x => .query x (fun _ => .ret x)
    let c' := c.bind' g
    let Bd : List (D × R) → D → R → Prop := fun _ _ v => v = y
    have hb : c'.Bounded (q + 1) :=
      OComp.bounded_bind' c g q 1 (hA ω y) (fun x => bounded_one x x)
    have hBd : ∀ L x, (∑ v : R, ind (Bd L x v)) ≤ (((fun _ => 1) L.length : ℕ) : ℝ) := by
      intro L x
      refine le_trans (sum_ind_le_card _ {y} (fun v hv => by simpa using hv)) ?_
      simp
    have hmono : ∀ H : D → R, H (c.eval H) = y → walk Bd H c' [] := by
      intro H heq
      by_contra hw
      let Inv : List (D × R) → Prop := fun L => ∀ p ∈ L, p.2 ≠ y
      have hInv : ∀ L x v, Inv L → L.lookup x = none → ¬ Bd L x v → Inv (L ++ [(x, v)]) := by
        intro L x v hI _ hB' p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hI p hp
        · exact hB'
      have hT := wtab_inv Bd H Inv hInv c' [] (by simp [Inv]) hw
      have hcons : Cons H (wtab H c' []) := wtab_cons H c' [] (by simp [Cons])
      have hTeq : wtab H c' [] = wtab H (g (c.eval H)) (wtab H c []) :=
        wtab_bind' H c g [] (by simp [Cons])
      have m1 : c.eval H ∈ (wtab H c' []).map Prod.fst := by
        rw [hTeq]; exact mem_wtab_query H _ _ _
      exact hT _ (pair_mem_of_cons hcons m1) heq
    refine le_trans (prob_mono hmono) ?_
    refine le_trans (walk_bound Bd (fun _ => 1) hBd c' (q + 1) [] hb) ?_
    apply le_of_eq
    simp
  · unfold advSec
    apply prob_prod_le _ _ hc0
    intro ω
    rw [← prob_equiv (Equiv.prodComm D (D → R))]
    apply prob_prod_le _ _ hc0
    intro x₀
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    set c := B.comp ω x₀
    let g : D → OComp D R D := fun x => .query x (fun _ => .ret x)
    let c' : OComp D R D := .query x₀ (fun _ => c.bind' g)
    let Bd : List (D × R) → D → R → Prop := fun L _ v => ∃ p ∈ L.head?, v = p.2
    let m : ℕ → ℕ := fun j => if j = 0 then 0 else 1
    have hb : c'.Bounded (q + 2) := by
      rw [bounded_query]
      exact ⟨by omega, fun _ => OComp.bounded_bind' c g q 1 (hB ω x₀) (fun x => bounded_one x x)⟩
    have hBd : ∀ L x, (∑ v : R, ind (Bd L x v)) ≤ ((m L.length : ℕ) : ℝ) := by
      intro L x
      cases L with
      | nil =>
        refine le_trans (sum_ind_le_card _ ∅ (fun v hv => by simp [Bd] at hv)) ?_
        simp
      | cons p L =>
        refine le_trans (sum_ind_le_card _ {p.2} (fun v hv => by
          obtain ⟨p', hp', rfl⟩ := hv
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp'
          subst hp'; simp)) ?_
        simp [m]
    have hmono : ∀ H : D → R, (c.eval H ≠ x₀ ∧ H (c.eval H) = H x₀) → walk Bd H c' [] := by
      intro H ⟨hne, heq⟩
      by_contra hw
      let Inv : List (D × R) → Prop := fun L =>
        (L.map Prod.fst).Nodup ∧ ∀ p ∈ L.head?, ∀ e ∈ L.tail, e.2 ≠ p.2
      have hInv : ∀ L x v, Inv L → L.lookup x = none → ¬ Bd L x v → Inv (L ++ [(x, v)]) := by
        intro L x v hI hx hB'
        rw [List.lookup_eq_none_iff] at hx
        refine ⟨?_, ?_⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]
          apply List.Nodup.append hI.1 (List.nodup_singleton _)
          simp only [List.disjoint_singleton]
          intro hm
          obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
          have := hx p hp; simp [hpx] at this
        · cases L with
          | nil => simp
          | cons p L =>
            intro p' hp' e he
            simp only [List.cons_append, List.head?_cons, Option.mem_def,
              Option.some.injEq] at hp'
            subst hp'
            simp only [List.cons_append, List.tail_cons, List.mem_append,
              List.mem_singleton] at he
            rcases he with he | rfl
            · exact hI.2 p (by simp) e (by simpa using he)
            · intro hv; exact hB' ⟨p, by simp, hv⟩
      have hT := wtab_inv Bd H Inv hInv c' [] (by simp [Inv]) hw
      have hcons : Cons H (wtab H c' []) := wtab_cons H c' [] (by simp [Cons])
      have hT0 : wtab H c' [] = wtab H (c.bind' g) [(x₀, H x₀)] := by
        simp [c', wtab]
      have hTeq : wtab H (c.bind' g) [(x₀, H x₀)] =
          wtab H (g (c.eval H)) (wtab H c [(x₀, H x₀)]) :=
        wtab_bind' H c g _ (by simp [Cons])
      have m1 : c.eval H ∈ (wtab H c' []).map Prod.fst := by
        rw [hT0, hTeq]; exact mem_wtab_query H _ _ _
      have p1 := pair_mem_of_cons hcons m1
      obtain ⟨L', hL'⟩ := wtab_prefix H (c.bind' g) [(x₀, H x₀)]
      rw [hT0, hL'] at hT p1
      simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq] at p1
      rcases p1 with ⟨h1, _⟩ | p1
      · exact hne h1
      · exact hT.2 (x₀, H x₀) (by simp) _ (by simpa using p1) heq
    refine le_trans (prob_mono hmono) ?_
    refine le_trans (walk_bound Bd m hBd c' (q + 2) [] hb) ?_
    apply le_of_eq
    rw [Finset.sum_range_succ']
    simp [m]

end Coll

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

namespace OComp

variable {Q R α : Type}

/-- Queries made by `c` against the function `H`. -/
def trace (H : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query x k => x :: trace H (k (H x))

lemma trace_length (H : Q → R) (c : OComp Q R α) :
    ∀ n, c.Bounded n → (c.trace H).length ≤ n := by
  induction c with
  | ret a => intros; simp [trace]
  | query x k ih =>
    intro n hb
    simp only [Bounded, NumQ, if_true] at hb
    have := ih (H x) (n - 1) (hb.2 (H x))
    simp only [trace, List.length_cons]; omega

lemma eval_eq_of_trace (H1 H2 : Q → R) (c : OComp Q R α)
    (h : ∀ x ∈ c.trace H2, H1 x = H2 x) : c.eval H1 = c.eval H2 := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [trace, List.mem_cons] at h
    simp only [eval]
    rw [h x (Or.inl rfl)]
    exact ih _ (fun y hy => h y (Or.inr hy))

/-- Run hits a bad (state, query) pair. -/
def hitsBad {S : Type} (O : S → Q → R × S) (bad : S → Q → Prop) : OComp Q R α → S → Prop
  | .ret _, _ => False
  | .query x k, s => bad s x ∨ hitsBad O bad (k (O s x).1) (O s x).2

lemma run_until_bad {S1 S2 : Type} (O1 : S1 → Q → R × S1) (O2 : S2 → Q → R × S2)
    (Rel : S1 → S2 → Prop) (bad : S2 → Q → Prop)
    (h : ∀ s1 s2 x, Rel s1 s2 → ¬ bad s2 x →
      (O1 s1 x).1 = (O2 s2 x).1 ∧ Rel (O1 s1 x).2 (O2 s2 x).2)
    (c : OComp Q R α) : ∀ s1 s2, Rel s1 s2 → ¬ hitsBad O2 bad c s2 →
      (run O1 c s1).1 = (run O2 c s2).1 ∧ Rel (run O1 c s1).2 (run O2 c s2).2 := by
  induction c with
  | ret a => intro s1 s2 hr _; exact ⟨rfl, hr⟩
  | query x k ih =>
    intro s1 s2 hr hb
    simp only [hitsBad, not_or] at hb
    obtain ⟨he, hr'⟩ := h s1 s2 x hr hb.1
    simp only [run]
    rw [he]
    exact ih _ _ _ hr' hb.2

lemma hitsBad_mono {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop)
    (h : ∀ s x, b1 s x → b2 s x) (c : OComp Q R α) :
    ∀ s, hitsBad O b1 c s → hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact h
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (h s x hb)
    · exact Or.inr (ih _ _ hb)

lemma hitsBad_or {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop) (c : OComp Q R α) :
    ∀ s, hitsBad O (fun s x => b1 s x ∨ b2 s x) c s → hitsBad O b1 c s ∨ hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact absurd h id
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inr (Or.inl hb)
    · rcases ih _ _ hb with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

end OComp

lemma prob_abs_sub_le {Ω : Type*} [Fintype Ω] (E1 E2 B : Ω → Prop)
    (h : ∀ w, (E1 w ↔ E2 w) ∨ B w) : |prob E1 - prob E2| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le E2 E1
    have h2 : prob (fun w => E2 w ∧ ¬ E1 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mpr hw.1) hw.2
      · exact h'
    linarith
  · have := prob_sub_le E1 E2
    have h2 : prob (fun w => E1 w ∧ ¬ E2 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mp hw.1) hw.2
      · exact h'
    linarith

lemma abs_sub_le_two {a b c e1 e2 : ℝ} (h1 : |a - c| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - b| ≤ e1 + e2 := by
  calc |a - b| = |(a - c) - (b - c)| := by ring_nf
    _ ≤ |a - c| + |b - c| := abs_sub _ _
    _ ≤ e1 + e2 := add_le_add h1 h2

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

lemma prob_prod_abs_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 B : α × γ → Prop)
    (h : ∀ a, |prob (fun b => E1 (a, b)) - prob (fun c => E2 (a, c))| ≤ prob (fun c => B (a, c))) :
    |prob E1 - prob E2| ≤ prob B := by
  rw [prob_prod E1, prob_prod E2, prob_prod B, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => h a)

lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 : α × γ → Prop)
    (h : ∀ a, prob (fun b => E1 (a, b)) = prob (fun c => E2 (a, c))) : prob E1 = prob E2 := by
  rw [prob_prod E1, prob_prod E2]; simp only [h]

/-- Reprogramming a uniform function at one point. -/
lemma prob_reprog {X M : Type} [Fintype X] [DecidableEq X] [Fintype M] (r : X)
    (F : (X → M) → M → Prop) :
    prob (fun G : X → M => F G (G r)) =
      prob (fun p : M × (X → M) => F (Function.update p.2 r p.1) p.1) := by
  have h1 := prob_split (I := X) (R := M) r (fun G v => F (Function.update G r v) v)
    (fun G w v => by simp)
  simp only [Function.update_eq_self] at h1
  rw [h1, prob_prod]

/-- Translation invariance of a uniform group element. -/
lemma prob_add_right {M : Type} [AddCommGroup M] [Fintype M] (m : M) (F : M → Prop) :
    prob (fun v : M => F (v + m)) = prob F :=
  prob_equiv (Equiv.addRight m) F

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section Commit

variable {M Rn C : Type} [Fintype M] [Fintype Rn] [Fintype C] [DecidableEq M] [DecidableEq Rn]
  [DecidableEq C]

lemma hide_one (q : ℕ) (m : M) (A : OAdv C (M × Rn) C Bool) (hA : A.Bounded q) :
    |prob (fun w : A.Ω × (M × Rn → C) × Rn => (A.comp w.1 (w.2.1 (m, w.2.2))).eval w.2.1 = true) -
      prob (fun w : A.Ω × Rn × (C × (M × Rn → C)) =>
        (A.comp w.1 w.2.2.1).eval w.2.2.2 = true)| ≤ (q : ℝ) / Fintype.card Rn := by
  have hq : (0 : ℝ) ≤ (q : ℝ) / Fintype.card Rn := by positivity
  -- reorder the first space as (ω, r, H)
  let e : A.Ω × Rn × (M × Rn → C) ≃ A.Ω × (M × Rn → C) × Rn :=
    { toFun := fun w => (w.1, w.2.2, w.2.1)
      invFun := fun w => (w.1, w.2.2, w.2.1)
      left_inv := fun w => rfl
      right_inv := fun w => rfl }
  rw [← prob_equiv e]
  let BAD : A.Ω × Rn × (C × (M × Rn → C)) → Prop := fun w =>
    (m, w.2.1) ∈ (A.comp w.1 w.2.2.1).trace w.2.2.2
  refine le_trans (prob_prod_abs_le _ _ BAD ?_) ?_
  · intro ω
    refine prob_prod_abs_le _ _ _ ?_
    intro r
    simp only [e, Equiv.coe_fn_mk, BAD]
    rw [prob_reprog (m, r) (fun H v => (A.comp ω v).eval H = true)]
    apply prob_abs_sub_le
    intro p
    by_cases hb : (m, r) ∈ (A.comp ω p.1).trace p.2
    · exact Or.inr hb
    · left
      rw [OComp.eval_eq_of_trace (Function.update p.2 (m, r) p.1) p.2 (A.comp ω p.1)]
      intro x hx
      have : x ≠ (m, r) := fun e => hb (e ▸ hx)
      simp [Function.update_of_ne this]
  · let e2 : (A.Ω × C × (M × Rn → C)) × Rn ≃ A.Ω × Rn × (C × (M × Rn → C)) :=
      { toFun := fun u => (u.1.1, u.2, u.1.2)
        invFun := fun w => ((w.1, w.2.2), w.2.1)
        left_inv := fun u => rfl
        right_inv := fun w => rfl }
    rw [← prob_equiv e2]
    apply prob_prod_le _ _ hq
    intro u
    simp only [e2, Equiv.coe_fn_mk, BAD]
    rw [prob_eq_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    set tr := (A.comp u.1 u.2.1).trace u.2.2
    refine le_trans (sum_ind_le_card _ (tr.map Prod.snd).toFinset ?_) ?_
    · intro r hr; simp only [List.mem_toFinset, List.mem_map]; exact ⟨_, hr, rfl⟩
    · have h1 := List.toFinset_card_le (tr.map Prod.snd)
      have h2 := OComp.trace_length u.2.2 (A.comp u.1 u.2.1) q (hA _ _)
      simp only [List.length_map] at h1
      exact_mod_cast le_trans h1 h2

theorem ro_commit_proof (q : ℕ) (m₀ m₁ : M)
    (A : OAdv C (M × Rn) C Bool) (hA : A.Bounded q)
    (B : OAdv Unit (M × Rn) C ((M × Rn) × (M × Rn))) (hB : B.Bounded q) :
    advHide m₀ m₁ A ≤ 2 * (q : ℝ) / Fintype.card Rn ∧
      advBind B ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card C := by
  constructor
  · unfold advHide
    have := abs_sub_le_two (hide_one q m₀ A hA) (hide_one q m₁ A hA)
    have e2 : 2 * (q : ℝ) / Fintype.card Rn = (q : ℝ) / Fintype.card Rn + q / Fintype.card Rn := by
      ring
    rw [e2]; exact this
  · refine le_trans ?_ (collision_proof q B hB)
    unfold advBind advColl
    apply prob_mono
    intro w hw
    refine ⟨fun e => hw.1 (by rw [e]), hw.2⟩

end Commit

end CityROM

open CityROM in
theorem solution {M Rn C : Type} [Fintype M] [Fintype Rn] [Fintype C] [DecidableEq M]
    [DecidableEq Rn] [DecidableEq C] (q : ℕ) (m₀ m₁ : M)
    (A : OAdv C (M × Rn) C Bool) (hA : A.Bounded q)
    (B : OAdv Unit (M × Rn) C ((M × Rn) × (M × Rn))) (hB : B.Bounded q) :
    advHide m₀ m₁ A ≤ 2 * (q : ℝ) / Fintype.card Rn ∧
      advBind B ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card C :=
  ro_commit_proof q m₀ m₁ A hA B hB
