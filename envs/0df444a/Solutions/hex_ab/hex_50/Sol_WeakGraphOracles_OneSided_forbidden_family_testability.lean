-- Prove2me | solution 1 for WeakGraphOracles.OneSided.forbidden_family_testability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:39:55.593741+00:00
-- url     : https://prove2.me/submissions/7f5a7ae9-eb72-4e25-9676-83c464018508

import Mathlib
import Definitions.hex_5e.hex_98.Def_WeakGraphOracles_OneSided_testing
set_option autoImplicit false
namespace WeakGraphOracles.OneSided
namespace W8
open scoped ENNReal
noncomputable def prob {X : Type} (μ : PMF X) (P : X → Prop) : ℝ≥0∞ :=
  μ.toOuterMeasure {x | P x}
lemma eventProbability_eq {X : Type} (μ : PMF X) (P : X → Prop) :
    eventProbability μ P = (prob μ P).toReal := by
  classical
  unfold eventProbability prob
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_setOf_eq]
lemma prob_le_one {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≤ 1 := by
  unfold prob
  calc μ.toOuterMeasure {x | P x} ≤ μ.toOuterMeasure Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
    _ = 1 := μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_ne_top {X : Type} (μ : PMF X) (P : X → Prop) : prob μ P ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one μ P)
lemma prob_mono {X : Type} (μ : PMF X) {P P' : X → Prop} (h : ∀ x, P x → P' x) :
    prob μ P ≤ prob μ P' :=
  MeasureTheory.measure_mono (fun x hx => h x hx)
lemma prob_mono_support {X : Type} (μ : PMF X) {P P' : X → Prop}
    (h : ∀ x ∈ μ.support, P x → P' x) : prob μ P ≤ prob μ P' := by
  unfold prob
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ μ.support
  · by_cases hp : P x
    · simp [Set.indicator, hp, h x hx hp]
    · simp [Set.indicator, hp]
  · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [Set.indicator, this]
lemma prob_bind {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) :
    prob (μ.bind f) P = ∑' x, μ x * prob (f x) P :=
  PMF.toOuterMeasure_bind_apply _ _ _
lemma prob_map {X Y : Type} (μ : PMF X) (f : X → Y) (P : Y → Prop) :
    prob (μ.map f) P = prob μ (fun x => P (f x)) :=
  PMF.toOuterMeasure_map_apply _ _ _
lemma prob_pure {X : Type} (x : X) (P : X → Prop) [Decidable (P x)] :
    prob (PMF.pure x) P = if P x then 1 else 0 := by
  unfold prob
  rw [PMF.toOuterMeasure_pure_apply]
  simp
lemma prob_not {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ (fun x => ¬ P x) = 1 - prob μ P := by
  have h : prob μ P + prob μ (fun x => ¬ P x) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    have : ∀ x, ({x | P x} : Set X).indicator μ x + ({x | ¬ P x} : Set X).indicator μ x = μ x := by
      intro x
      by_cases hx : P x <;> simp [Set.indicator, hx]
    simp only [this]
    exact μ.tsum_coe
  rw [← h, ENNReal.add_sub_cancel_left (prob_ne_top μ P)]
lemma prob_or_le {X : Type} (μ : PMF X) (P P' : X → Prop) :
    prob μ (fun x => P x ∨ P' x) ≤ prob μ P + prob μ P' := by
  unfold prob
  have : {x | P x ∨ P' x} = {x | P x} ∪ {x | P' x} := rfl
  rw [this]
  exact MeasureTheory.measure_union_le _ _
lemma prob_bind_ge {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, c ≤ prob (f x) P) : c ≤ prob (μ.bind f) P := by
  rw [prob_bind]
  calc c = ∑' x, μ x * c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' x, μ x * prob (f x) P := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ μ.support
      · gcongr; exact h x hx
      · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [this]
lemma prob_bind_le {X Y : Type} (μ : PMF X) (f : X → PMF Y) (P : Y → Prop) (c : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, prob (f x) P ≤ c) : prob (μ.bind f) P ≤ c := by
  rw [prob_bind]
  calc ∑' x, μ x * prob (f x) P ≤ ∑' x, μ x * c := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ μ.support
        · gcongr; exact h x hx
        · have : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [this]
    _ = c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
lemma prob_eq_tsum {X : Type} (μ : PMF X) (P : X → Prop) :
    prob μ P = ∑' x, μ x * prob (PMF.pure x) P := by
  rw [← prob_bind, PMF.bind_pure]
lemma prob_of_forall {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, P x) : prob μ P = 1 := by
  unfold prob
  have : {x | P x} = Set.univ := Set.eq_univ_of_forall h
  rw [this]
  exact μ.toOuterMeasure_apply_eq_one_iff _ |>.2 (Set.subset_univ _)
lemma prob_of_forall_not {X : Type} (μ : PMF X) {P : X → Prop} (h : ∀ x, ¬ P x) :
    prob μ P = 0 := by
  unfold prob
  have : {x | P x} = ∅ := Set.eq_empty_of_forall_notMem h
  rw [this]
  exact MeasureTheory.measure_empty
lemma prob_pure_of {X : Type} (x : X) (P : X → Prop) (h : P x) : prob (PMF.pure x) P = 1 := by
  classical
  rw [prob_pure]; simp [h]
lemma prob_pure_of_not {X : Type} (x : X) (P : X → Prop) (h : ¬ P x) :
    prob (PMF.pure x) P = 0 := by
  classical
  rw [prob_pure]; simp [h]
inductive Prog (Q R α : Type) : Type 1
  | ret (a : α) : Prog Q R α
  | ask (q : Q) (k : R → Prog Q R α) : Prog Q R α
  | rand (β : Type) (μ : PMF β) (k : β → Prog Q R α) : Prog Q R α
namespace Prog
variable {Q R α β γ : Type}
def bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | ret a, f => f a
  | ask q k, f => ask q (fun r => bind (k r) f)
  | rand B μ k, f => rand B μ (fun b => bind (k b) f)
noncomputable def run (K : Q → PMF R) : Prog Q R α → PMF (α × List (Q × R))
  | ret a => PMF.pure (a, [])
  | ask q k => (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2)
  | rand B μ k => μ.bind fun b => run K (k b)
@[simp] lemma run_ret (K : Q → PMF R) (a : α) : run K (ret a : Prog Q R α) = PMF.pure (a, []) := rfl
@[simp] lemma run_ask (K : Q → PMF R) (q : Q) (k : R → Prog Q R α) :
    run K (ask q k) = (K q).bind fun r => (run K (k r)).map fun o => (o.1, (q, r) :: o.2) := rfl
@[simp] lemma run_rand (K : Q → PMF R) (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
    run K (rand B μ k) = μ.bind fun b => run K (k b) := rfl
theorem run_bind (K : Q → PMF R) (p : Prog Q R α) (f : α → Prog Q R β) :
    run K (p.bind f) =
      (run K p).bind fun o => (run K (f o.1)).map fun o' => (o'.1, o.2 ++ o'.2) := by
  induction p with
  | ret a =>
    simp only [bind, run_ret, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | ask q k ih =>
    simp only [bind, run_ask, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map]
    congr 1; funext r
    congr 1; funext o
    simp only [Function.comp, PMF.map_comp]
    congr 1
  | rand B μ k ih =>
    simp only [bind, run_rand, ih, PMF.bind_bind]
inductive Bounded : Prog Q R α → ℕ → Prop
  | ret (a : α) (d : ℕ) : Bounded (ret a) d
  | ask (q : Q) (k : R → Prog Q R α) (d : ℕ) : (∀ r, Bounded (k r) d) → Bounded (ask q k) (d + 1)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) (d : ℕ) :
      (∀ b, Bounded (k b) d) → Bounded (rand B μ k) d
theorem Bounded.mono {p : Prog Q R α} {d d' : ℕ} (h : Bounded p d) (hd : d ≤ d') :
    Bounded p d' := by
  induction h generalizing d' with
  | ret a d => exact Bounded.ret a d'
  | ask q k d _ ih =>
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    exact Bounded.ask q k d'' fun r => ih r (by omega)
  | rand B μ k d _ ih => exact Bounded.rand B μ k d' fun b => ih b hd
theorem Bounded.bind {p : Prog Q R α} {f : α → Prog Q R β} {d e : ℕ} (hp : Bounded p d)
    (hf : ∀ a, Bounded (f a) e) : Bounded (p.bind f) (d + e) := by
  induction hp with
  | ret a d => exact (hf a).mono (by omega)
  | ask q k d _ ih =>
    rw [show d + 1 + e = (d + e) + 1 by omega]
    exact Bounded.ask q _ _ fun r => ih r
  | rand B μ k d _ ih => exact Bounded.rand B μ _ _ fun b => ih b
inductive QueriesIn (S : Q → Prop) : Prog Q R α → Prop
  | ret (a : α) : QueriesIn S (ret a)
  | ask (q : Q) (k : R → Prog Q R α) : S q → (∀ r, QueriesIn S (k r)) → QueriesIn S (ask q k)
  | rand (B : Type) (μ : PMF B) (k : B → Prog Q R α) :
      (∀ b, QueriesIn S (k b)) → QueriesIn S (rand B μ k)
theorem QueriesIn.bind {S : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : QueriesIn S p) (hf : ∀ a, QueriesIn S (f a)) : QueriesIn S (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | ask q k hq _ ih => exact QueriesIn.ask q _ hq fun r => ih r
  | rand B μ k _ ih => exact QueriesIn.rand B μ _ fun b => ih b
def seq (p q : Prog Q R Unit) : Prog Q R Unit := p.bind fun _ => q
def rep (p : Prog Q R Unit) : ℕ → Prog Q R Unit
  | 0 => ret ()
  | m + 1 => p.bind fun _ => rep p m
theorem Bounded.seq {p q : Prog Q R Unit} {d e : ℕ} (hp : Bounded p d) (hq : Bounded q e) :
    Bounded (p.seq q) (d + e) := hp.bind fun _ => hq
theorem Bounded.rep {p : Prog Q R Unit} {d : ℕ} (hp : Bounded p d) (m : ℕ) :
    Bounded (p.rep m) (m * d) := by
  induction m with
  | zero => exact Bounded.ret () _
  | succ m ih =>
    rw [show (m + 1) * d = d + m * d by ring]
    exact hp.bind fun _ => ih
theorem QueriesIn.seq {S : Q → Prop} {p q : Prog Q R Unit} (hp : QueriesIn S p)
    (hq : QueriesIn S q) : QueriesIn S (p.seq q) := hp.bind fun _ => hq
theorem QueriesIn.rep {S : Q → Prop} {p : Prog Q R Unit} (hp : QueriesIn S p) (m : ℕ) :
    QueriesIn S (p.rep m) := by
  induction m with
  | zero => exact QueriesIn.ret ()
  | succ m ih => exact hp.bind fun _ => ih
def MonoEvent (E : List (Q × R) → Prop) : Prop :=
  ∀ t₁ t₂, (E t₁ ∨ E t₂) → E (t₁ ++ t₂)
theorem prob_seq_left (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K p) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind, prob_bind, prob_eq_tsum]
  refine ENNReal.tsum_le_tsum fun o => ?_
  gcongr
  by_cases h : E o.2
  · rw [prob_pure_of o (fun o => E o.2) h, prob_map, prob_of_forall]
    intro o'; exact hE _ _ (Or.inl h)
  · rw [prob_pure_of_not o (fun o => E o.2) h]; exact bot_le
theorem prob_seq_right (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p q : Prog Q R Unit) :
    prob (run K q) (fun o => E o.2) ≤ prob (run K (p.seq q)) (fun o => E o.2) := by
  rw [seq, run_bind]
  refine prob_bind_ge _ _ _ _ fun o _ => ?_
  rw [prob_map]
  exact prob_mono _ fun o' h => hE _ _ (Or.inr h)
theorem prob_rep (K : Q → PMF R) (E : List (Q × R) → Prop) (hE : MonoEvent E)
    (p : Prog Q R Unit) (c : ℝ≥0∞) (hc : c ≤ prob (run K p) (fun o => E o.2)) (m : ℕ) :
    1 - (1 - c) ^ m ≤ prob (run K (p.rep m)) (fun o => E o.2) := by
  have key : ∀ m, prob (run K (p.rep m)) (fun o => ¬ E o.2) ≤ (1 - c) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [rep, run_ret, pow_zero]
      exact prob_le_one _ _
    | succ m ih =>
      simp only [rep]
      rw [run_bind, prob_bind]
      calc ∑' o, run K p o * prob ((run K (p.rep m)).map fun o' => (o'.1, o.2 ++ o'.2))
              (fun o => ¬ E o.2)
          ≤ ∑' o, run K p o * (prob (PMF.pure o) (fun o => ¬ E o.2) *
              prob (run K (p.rep m)) (fun o => ¬ E o.2)) := by
            refine ENNReal.tsum_le_tsum fun o => ?_
            gcongr
            rw [prob_map]
            by_cases h : E o.2
            · rw [prob_of_forall_not]
              · exact bot_le
              intro o' h'; exact h' (hE _ _ (Or.inl h))
            · rw [prob_pure_of o (fun o => ¬ E o.2) h, one_mul]
              exact prob_mono _ fun o' h' h'' => h' (hE _ _ (Or.inr h''))
        _ = prob (run K p) (fun o => ¬ E o.2) * prob (run K (p.rep m)) (fun o => ¬ E o.2) := by
            rw [prob_eq_tsum (run K p), ← ENNReal.tsum_mul_right]
            congr 1; funext o; ring
        _ ≤ (1 - c) * (1 - c) ^ m := by
            gcongr
            rw [prob_not]
            exact tsub_le_tsub_left hc _
        _ = (1 - c) ^ (m + 1) := by ring
  have h1 := key m
  rw [prob_not] at h1
  have hle := prob_le_one (run K (p.rep m)) (fun o => E o.2)
  calc 1 - (1 - c) ^ m ≤ 1 - (1 - prob (run K (p.rep m)) (fun o => E o.2)) :=
        tsub_le_tsub_left h1 _
    _ = prob (run K (p.rep m)) (fun o => E o.2) := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
noncomputable def piList {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X) :
    List ι → PMF (ι → X)
  | [] => PMF.pure fun _ => x0
  | i :: l => (μ i).bind fun x => (piList μ x0 l).map fun f => Function.update f i x
theorem piList_bind_eval {ι X Y : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (i : ι) (hi : i ∈ l) (g : X → PMF Y) :
    (piList μ x0 l).bind (fun f => g (f i)) = (μ i).bind g := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [piList, PMF.bind_bind, PMF.bind_map]
    by_cases hij : i = j
    · subst hij
      congr 1; funext x
      simp only [Function.comp_def, Function.update_self]
      exact PMF.bind_const _ _
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h hij
        · exact h
      simp only [Function.comp_def, Function.update_of_ne hij]
      rw [ih hil]
      exact PMF.bind_const _ _
theorem piList_support {ι X : Type} [DecidableEq ι] (μ : ι → PMF X) (x0 : X)
    (l : List ι) (f : ι → X) (hf : f ∈ (piList μ x0 l).support) (i : ι) :
    f i ∈ (μ i).support ∨ f i = x0 := by
  induction l generalizing f with
  | nil =>
    simp only [piList, PMF.support_pure, Set.mem_singleton_iff] at hf
    subst hf; exact Or.inr rfl
  | cons j l ih =>
    simp only [piList, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hf
    obtain ⟨x, hx, g, hg, rfl⟩ := hf
    by_cases hij : i = j
    · subst hij; left; simpa using hx
    · rw [Function.update_of_ne hij]; exact ih g hg
noncomputable def derandAux [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool) :
    Prog Q R α → List (Q × R) → (d : ℕ) → PMF (QueryTree Q R d)
  | ret _, pre, _ => PMF.pure (QueryTree.stop (acc pre))
  | ask _ _, pre, 0 => PMF.pure (QueryTree.stop (acc pre))
  | ask q k, pre, d + 1 =>
      (piList (fun r => derandAux acc (k r) (pre ++ [(q, r)]) d) (QueryTree.stop true)
        (Finset.univ : Finset R).toList).map (QueryTree.ask q)
  | rand _ μ k, pre, d => μ.bind fun b => derandAux acc (k b) pre d
noncomputable def toPolicy [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) : RandomPolicy Q R d :=
  derandAux acc p [] d
theorem executePolicy_toPolicy [Fintype R] [DecidableEq R] (K : Q → PMF R)
    (acc : List (Q × R) → Bool) (p : Prog Q R α) (d : ℕ) (hb : Bounded p d) :
    executePolicy K (toPolicy acc p d) = (run K p).map fun o => (acc o.2, o.2) := by
  have key : ∀ pre, (derandAux acc p pre d).bind (executeTree K) =
      (run K p).map fun o => (acc (pre ++ o.2), o.2) := by
    induction hb with
    | ret a d =>
      intro pre
      simp [derandAux, executeTree, run_ret, PMF.pure_bind, PMF.pure_map]
    | ask q k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_map, run_ask, PMF.map_bind]
      have h1 : (executeTree K ∘ QueryTree.ask q) = fun f : R → QueryTree Q R d =>
          (K q).bind fun r => (executeTree K (f r)).map fun out => (out.1, (q, r) :: out.2) := by
        funext f; rfl
      rw [h1, PMF.bind_comm]
      congr 1; funext r
      rw [piList_bind_eval _ _ _ r (by simp) (fun t => (executeTree K t).map
        fun out => (out.1, (q, r) :: out.2)), ← PMF.map_bind, ih r, PMF.map_comp, PMF.map_comp]
      congr 1; funext o
      simp
    | rand B μ k d _ ih =>
      intro pre
      simp only [derandAux, PMF.bind_bind, run_rand, PMF.map_bind]
      congr 1; funext b
      exact ih b pre
  have := key []
  simpa [executePolicy, toPolicy] using this
theorem toPolicy_allowed [Fintype R] [DecidableEq R] (acc : List (Q × R) → Bool)
    (p : Prog Q R α) (d : ℕ) (S : Q → Prop) (hS : QueriesIn S p) :
    ∀ t ∈ (toPolicy acc p d).support, ∀ (P : {m : ℕ} → QueryTree Q R m → Prop),
      (∀ {m} (b : Bool), P (QueryTree.stop (q := m) b)) →
      (∀ {m} (a : Q) (next : R → QueryTree Q R m), S a → (∀ r, P (next r)) →
        P (QueryTree.ask a next)) → P t := by
  intro t ht P hstop hask
  suffices H : ∀ (p : Prog Q R α), QueriesIn S p → ∀ pre d (t : QueryTree Q R d),
      t ∈ (derandAux acc p pre d).support → P t from H p hS [] d t ht
  intro p
  induction p with
  | ret a =>
    intro _ pre d t ht
    simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht; exact hstop _
  | ask q k ih =>
    intro hS pre d t ht
    cases hS with
    | ask _ _ hq hk =>
    cases d with
    | zero =>
      simp only [derandAux, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht; exact hstop _
    | succ d =>
      simp only [derandAux, PMF.support_map, Set.mem_image] at ht
      obtain ⟨f, hf, rfl⟩ := ht
      refine hask q f hq fun r => ?_
      rcases piList_support _ _ _ f hf r with h | h
      · exact ih r (hk r) _ _ _ h
      · rw [h]; exact hstop _
  | rand B μ k ih =>
    intro hS pre d t ht
    cases hS with
    | rand _ _ _ hk =>
    simp only [derandAux, PMF.mem_support_bind_iff] at ht
    obtain ⟨b, _, hb⟩ := ht
    exact ih b (hk b) _ _ _ hb
end Prog
def replyEquiv (n : ℕ) : Reply n ≃ Unit ⊕ Unit ⊕ Fin n ⊕ (Fin n × Fin n) where
  toFun
    | .noEdge => Sum.inl ()
    | .isolated => Sum.inr (Sum.inl ())
    | .neighbor w => Sum.inr (Sum.inr (Sum.inl w))
    | .edge u v => Sum.inr (Sum.inr (Sum.inr (u, v)))
  invFun
    | Sum.inl () => .noEdge
    | Sum.inr (Sum.inl ()) => .isolated
    | Sum.inr (Sum.inr (Sum.inl w)) => .neighbor w
    | Sum.inr (Sum.inr (Sum.inr (u, v))) => .edge u v
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | w | ⟨u, v⟩ <;> rfl
noncomputable instance (n : ℕ) : Fintype (Reply n) := Fintype.ofEquiv _ (replyEquiv n).symm
instance (n : ℕ) : Fintype (Query n) :=
  Fintype.ofEquiv (Unit ⊕ Fin n)
    { toFun := fun x => match x with
        | Sum.inl () => Query.randomEdge
        | Sum.inr v => Query.randomNeighbor v
      invFun := fun q => match q with
        | Query.randomEdge => Sum.inl ()
        | Query.randomNeighbor v => Sum.inr v
      left_inv := by intro x; rcases x with ⟨⟩ | v <;> rfl
      right_inv := by intro q; cases q <;> rfl }
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => G.Adj v w).card
noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2
lemma card_orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (orientedEdges G).card = 2 * (edges G).card := by
  classical
  have h1 : (edges G) = G.edgeFinset := by unfold edges; congr
  rw [h1, ← G.sum_degrees_eq_twice_card_edges]
  unfold orientedEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
open Classical in
lemma oracle_neighbor_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    oracle G (Query.randomNeighbor v) (Reply.neighbor w) =
      if G.Adj v w then ((deg G v : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj v w
  · rw [if_pos h]
    have hs : (Finset.univ.filter fun x => G.Adj v x).Nonempty := ⟨w, by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show Reply.neighbor ⁻¹' {Reply.neighbor w} = ({w} : Set (Fin n)) by ext; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_isolated_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    oracle G (Query.randomNeighbor v) Reply.isolated = if deg G v = 0 then 1 else 0 := by
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso; unfold deg at h; rw [Finset.card_eq_zero] at h
    obtain ⟨x, hx⟩ := hs; rw [h] at hx; simp at hx
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show Reply.neighbor ⁻¹' {Reply.isolated} = (∅ : Set (Fin n)) by ext; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h; unfold deg; rw [Finset.card_eq_zero]
    by_contra h'; exact hs (Finset.nonempty_iff_ne_empty.2 (by convert h'))
open Classical in
lemma oracle_edge_apply {n : ℕ} (G : SimpleGraph (Fin n)) (u w : Fin n) :
    oracle G Query.randomEdge (Reply.edge u w) =
      if G.Adj u w then (((orientedEdges G).card : ℝ≥0∞))⁻¹ else 0 := by
  unfold oracle
  simp only
  by_cases h : G.Adj u w
  · rw [if_pos h]
    have hs : ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => G.Adj e.1 e.2).Nonempty :=
      ⟨(u, w), by simpa using h⟩
    rw [dif_pos hs]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
        by ext ⟨a, b⟩; simp,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
    rw [if_pos (by simpa using h)]
    rfl
  · rw [if_neg h]
    split_ifs with hs
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
        show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.edge u w} = ({(u, w)} : Set _)
          by ext ⟨a, b⟩; simp,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply]
      rw [if_neg (by simpa using h)]
    · simp [PMF.pure_apply]
lemma oracle_noEdge_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    oracle G Query.randomEdge Reply.noEdge = if (edges G).card = 0 then 1 else 0 := by
  have hc := card_orientedEdges G
  unfold oracle
  simp only
  split_ifs with hs h h
  · exfalso
    have : (orientedEdges G).card = 0 := by rw [hc, h]
    rw [Finset.card_eq_zero] at this
    obtain ⟨x, hx⟩ := hs
    have : x ∈ orientedEdges G := by unfold orientedEdges; convert hx
    simp_all
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      show (fun e : Fin n × Fin n => Reply.edge e.1 e.2) ⁻¹' {Reply.noEdge} = (∅ : Set _)
        by ext ⟨a, b⟩; simp]
    simp
  · simp [PMF.pure_apply]
  · exfalso; apply h
    have : (orientedEdges G).card = 0 := by
      rw [Finset.card_eq_zero]
      by_contra h'
      exact hs (by unfold orientedEdges at h'; exact Finset.nonempty_iff_ne_empty.2 (by convert h'))
    omega
lemma oracle_support {n : ℕ} (G : SimpleGraph (Fin n)) (a : Query n) (r : Reply n)
    (hr : r ∈ (oracle G a).support) :
    (∀ u w, r = Reply.edge u w → a = Query.randomEdge ∧ G.Adj u w) ∧
    (∀ w, r = Reply.neighbor w → ∃ v, a = Query.randomNeighbor v ∧ G.Adj v w) ∧
    (r = Reply.isolated → ∃ v, a = Query.randomNeighbor v ∧ ∀ w, ¬ G.Adj v w) ∧
    (r = Reply.noEdge → a = Query.randomEdge ∧ G = ⊥) := by
  classical
  unfold oracle at hr
  cases a with
  | randomEdge =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨⟨u, w⟩, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨fun u' w' he => ?_, fun w' he => ?_, fun he => ?_, fun he => ?_⟩
      · simp only [Reply.edge.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact ⟨rfl, hm⟩
      · cases he
      · cases he
      · cases he
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun he => by cases he),
        fun _ => ⟨rfl, ?_⟩⟩
      ext u w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro h; exact hs ⟨(u, w), by simpa using h⟩
  | randomNeighbor v =>
    simp only at hr
    split_ifs at hr with hs
    · rw [PMF.support_map, PMF.support_uniformOfFinset] at hr
      obtain ⟨w, hm, rfl⟩ := hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hm
      refine ⟨(fun u' w' he => by cases he), (fun w' he => ?_), (fun he => by cases he),
        (fun he => by cases he)⟩
      simp only [Reply.neighbor.injEq] at he; subst he; exact ⟨v, rfl, hm⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨(fun u w he => by cases he), (fun w he => by cases he), (fun _ => ⟨v, rfl, ?_⟩),
        (fun he => by cases he)⟩
      intro w h; exact hs ⟨w, by simpa using h⟩
def Disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H ∈ F, Nonempty (Appearance H G)
lemma free_iff_not_disc {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) :
    Free F G ↔ ¬ Disc F G := by
  unfold Free Disc
  simp only [not_exists, not_and, not_nonempty_iff]
lemma Disc.mono {n : ℕ} {F : Finset Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (hd : Disc F G) : Disc F G' := by
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  exact ⟨H, hH, ⟨(SimpleGraph.Copy.ofLE G G' h).comp c⟩⟩
lemma observedEdges_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges (x :: t) = observedEdges [x] ∪ observedEdges t := by
  ext e
  simp only [observedEdges, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedEdges_append {n : ℕ} (t₁ t₂ : List (Query n × Reply n)) :
    observedEdges (t₁ ++ t₂) = observedEdges t₁ ∪ observedEdges t₂ := by
  ext e
  simp only [observedEdges, List.mem_append, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, r, h | h, hx⟩
    · exact Or.inl ⟨a, r, h, hx⟩
    · exact Or.inr ⟨a, r, h, hx⟩
  · rintro (⟨a, r, h, hx⟩ | ⟨a, r, h, hx⟩)
    · exact ⟨a, r, Or.inl h, hx⟩
    · exact ⟨a, r, Or.inr h, hx⟩
lemma observedGraph_mono {n : ℕ} {t t' : List (Query n × Reply n)}
    (h : observedEdges t ⊆ observedEdges t') : observedGraph t ≤ observedGraph t' :=
  SimpleGraph.fromEdgeSet_mono h
lemma monoEvent_disc {n : ℕ} (F : Finset Pattern) :
    Prog.MonoEvent (fun t : List (Query n × Reply n) => Disc F (observedGraph t)) := by
  intro t₁ t₂ h
  rcases h with h | h
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left))
  · exact h.mono (observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right))
def SuppT {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n)) : Prop :=
  ∀ x ∈ t, x.2 ∈ (oracle G x.1).support
lemma observedGraph_le_of_suppT {n : ℕ} (G : SimpleGraph (Fin n))
    (t : List (Query n × Reply n)) (ht : SuppT G t) : observedGraph t ≤ G := by
  intro u w huw
  simp only [observedGraph, SimpleGraph.fromEdgeSet_adj, observedEdges, Set.mem_setOf_eq] at huw
  obtain ⟨⟨a, r, hm, hx⟩, hne⟩ := huw
  have hs := oracle_support G a r (ht _ hm)
  rcases hx with ⟨u', w', rfl, he⟩ | ⟨v, w', rfl, rfl, he⟩
  · have := (hs.1 u' w' rfl).2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
  · obtain ⟨v', hv', hadj⟩ := hs.2.1 w' rfl
    cases hv'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
lemma suppT_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, SuppT G o.2 := by
  induction p with
  | ret a =>
    intro o ho
    simp only [Prog.run_ret, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask q k ih =>
    intro o ho
    simp only [Prog.run_ask, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
  | rand B μ k ih =>
    intro o ho
    simp only [Prog.run_rand, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, _, hb⟩ := ho
    exact ih b o hb
lemma suppT_of_tree {n q : ℕ} (G : SimpleGraph (Fin n)) (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G o.2 := by
  induction τ with
  | stop b =>
    intro o ho
    simp only [executeTree, PMF.support_pure, Set.mem_singleton_iff] at ho
    subst ho; intro x hx; simp at hx
  | ask a next ih =>
    intro o ho
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho
    obtain ⟨r, hr, o', ho', rfl⟩ := ho
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr
    · exact ih r o' ho' x hx
theorem observedGraph_le_of_run {n : ℕ} {α : Type} (G : SimpleGraph (Fin n))
    (p : Prog (Query n) (Reply n) α) :
    ∀ o ∈ (Prog.run (oracle G) p).support, observedGraph o.2 ≤ G :=
  fun o ho => observedGraph_le_of_suppT G _ (suppT_of_run G p o ho)
noncomputable def accF {n : ℕ} (F : Finset Pattern) (t : List (Query n × Reply n)) : Bool := by
  classical
  exact decide (¬ Disc F (observedGraph t))
noncomputable def tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : Policy n d :=
  Prog.toPolicy (accF F) p d
noncomputable def discProb {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (G : SimpleGraph (Fin n)) : ℝ≥0∞ :=
  prob (Prog.run (oracle G) p) (fun o => Disc F (observedGraph o.2))
lemma allowedTree_true {n q : ℕ} (t : QueryTree (Query n) (Reply n) q) : AllowedTree true t := by
  induction t with
  | stop b => trivial
  | ask a next ih => exact ⟨fun _ => rfl, ih⟩
theorem tester_valid_gen1 {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) : ValidPolicy true (tester F p d) := fun t _ => allowedTree_true t
theorem tester_valid_rn {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hp : Prog.QueriesIn (fun a => a ≠ Query.randomEdge) p) :
    ValidPolicy false (tester F p d) := by
  intro t ht
  exact Prog.toPolicy_allowed (accF F) p d _ hp t ht (fun {m} t => AllowedTree false t)
    (fun _ => trivial) (fun a next ha hn => ⟨fun h => absurd h ha, hn⟩)
lemma acceptProbability_tester {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    acceptProbability (tester F p d) G =
      (prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2))).toReal := by
  unfold acceptProbability WeakGraphOracles.OneSided.run tester
  rw [eventProbability_eq, Prog.executePolicy_toPolicy _ _ _ _ hb, prob_map]
  congr 2
  funext o
  simp [accF]
theorem tester_accept_free {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) (hG : Free F G) :
    acceptProbability (tester F p d) G = 1 := by
  rw [acceptProbability_tester F p d hb G]
  have : prob (Prog.run (oracle G) p) (fun o => ¬ Disc F (observedGraph o.2)) = 1 := by
    unfold prob
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro o ho hd
    exact (free_iff_not_disc F G).1 hG (hd.mono (observedGraph_le_of_run G p o ho))
  rw [this]; rfl
theorem tester_reject {n : ℕ} (F : Finset Pattern) (p : Prog (Query n) (Reply n) Unit)
    (d : ℕ) (hb : p.Bounded d) (G : SimpleGraph (Fin n)) :
    1 - acceptProbability (tester F p d) G = (discProb F p G).toReal := by
  rw [acceptProbability_tester F p d hb G, prob_not,
    ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top]
  simp [discProb]
lemma suppT_observed {n : ℕ} (G : SimpleGraph (Fin n)) (t : List (Query n × Reply n))
    (ht : SuppT G t) : SuppT (observedGraph t) t := by
  have hle := observedGraph_le_of_suppT G t ht
  intro x hx
  have hs := oracle_support G x.1 x.2 (ht x hx)
  obtain ⟨a, r⟩ := x
  simp only at hs ⊢
  rw [PMF.mem_support_iff]
  cases r with
  | noEdge =>
    obtain ⟨rfl, hG⟩ := hs.2.2.2 rfl
    subst hG
    have hb : observedGraph t = ⊥ := le_bot_iff.1 hle
    rw [oracle_noEdge_apply, if_pos]
    · exact one_ne_zero
    · rw [hb]
      unfold edges
      simp
  | isolated =>
    obtain ⟨v, rfl, hv⟩ := hs.2.2.1 rfl
    rw [oracle_isolated_apply, if_pos]
    · exact one_ne_zero
    · classical
      unfold deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw; exact hv w (hle hw)
  | neighbor w =>
    obtain ⟨v, rfl, hv⟩ := hs.2.1 w rfl
    classical
    have hadj : (observedGraph t).Adj v w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_neighbor_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  | edge u w =>
    obtain ⟨rfl, hv⟩ := hs.1 u w rfl
    classical
    have hadj : (observedGraph t).Adj u w := by
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨_, _, hx, Or.inl ⟨u, w, rfl, rfl⟩⟩, hv.ne⟩
    rw [oracle_edge_apply, if_pos hadj]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
lemma mem_support_tree_of_suppT {n q : ℕ} (G G0 : SimpleGraph (Fin n))
    (τ : QueryTree (Query n) (Reply n) q) :
    ∀ o ∈ (executeTree (oracle G) τ).support, SuppT G0 o.2 →
      o ∈ (executeTree (oracle G0) τ).support := by
  induction τ with
  | stop b =>
    intro o ho _
    simpa [executeTree] using ho
  | ask a next ih =>
    intro o ho h0
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ho ⊢
    obtain ⟨r, _, o', ho', rfl⟩ := ho
    refine ⟨r, h0 (a, r) (by simp), o', ih r o' ho' fun x hx => h0 x (by simp [hx]), rfl⟩
theorem reject_le_disc {n q : ℕ} (F : Finset Pattern) (A : Policy n q)
    (hfree : ∀ G' : SimpleGraph (Fin n), Free F G' → acceptProbability A G' = 1)
    (G : SimpleGraph (Fin n)) :
    1 - acceptProbability A G ≤
      (prob (run A G) (fun out => Disc F (observedGraph out.2))).toReal := by
  unfold acceptProbability
  rw [eventProbability_eq, ← ENNReal.toReal_one,
    ← ENNReal.toReal_sub_of_le (prob_le_one _ _) ENNReal.one_ne_top, ← prob_not]
  refine ENNReal.toReal_mono (prob_ne_top _ _) (prob_mono_support _ ?_)
  intro o ho hrej
  by_contra hnd
  unfold WeakGraphOracles.OneSided.run executePolicy at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨τ, hτ, ho⟩ := ho
  set G0 := observedGraph o.2
  have hsup : SuppT G o.2 := suppT_of_tree G τ o ho
  have ho0 : o ∈ (executeTree (oracle G0) τ).support :=
    mem_support_tree_of_suppT G G0 τ o ho (suppT_observed G o.2 hsup)
  have hacc := hfree G0 ((free_iff_not_disc F G0).2 hnd)
  unfold acceptProbability at hacc
  rw [eventProbability_eq, ENNReal.toReal_eq_one_iff] at hacc
  unfold prob at hacc
  rw [PMF.toOuterMeasure_apply_eq_one_iff] at hacc
  apply hrej
  apply hacc
  unfold WeakGraphOracles.OneSided.run executePolicy
  rw [PMF.mem_support_bind_iff]
  exact ⟨τ, hτ, ho0⟩
def fakeReply {n : ℕ} : Query n → Reply n
  | Query.randomEdge => Reply.noEdge
  | Query.randomNeighbor _ => Reply.isolated
noncomputable def pretend {n : ℕ} {α : Type} :
    Prog (Query n) (Reply n) α → Prog (Query n) (Reply n) α
  | Prog.ret a => Prog.ret a
  | Prog.ask q k => Prog.rand Bool (PMF.uniformOfFintype Bool) fun b =>
      if b then Prog.ask q (fun r => pretend (k r)) else pretend (k (fakeReply q))
  | Prog.rand B μ k => Prog.rand B μ fun b => pretend (k b)
theorem Prog.Bounded.pretend {n : ℕ} {α : Type} {p : Prog (Query n) (Reply n) α} {d : ℕ}
    (hb : p.Bounded d) : (W8.pretend p).Bounded d := by
  induction hb with
  | ret a d => exact Prog.Bounded.ret a d
  | ask q k d _ ih =>
    refine Prog.Bounded.rand _ _ _ _ fun b => ?_
    cases b
    · exact (ih _).mono (Nat.le_succ d)
    · exact Prog.Bounded.ask q _ d ih
  | rand B μ k d _ ih => exact Prog.Bounded.rand _ _ _ _ ih
theorem Prog.QueriesIn.pretend {n : ℕ} {α : Type} {S : Query n → Prop}
    {p : Prog (Query n) (Reply n) α} (hp : p.QueriesIn S) : (W8.pretend p).QueriesIn S := by
  induction hp with
  | ret a => exact Prog.QueriesIn.ret a
  | ask q k hq _ ih =>
    refine Prog.QueriesIn.rand _ _ _ fun b => ?_
    cases b
    · exact ih _
    · exact Prog.QueriesIn.ask q _ hq ih
  | rand B μ k _ ih => exact Prog.QueriesIn.rand _ _ _ ih
lemma mem_copyEdges {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    (e : Sym2 (Fin n)) :
    e ∈ copyEdges c ↔ ∃ a b, H.graph.Adj a b ∧ e = s(c a, c b) := by
  classical
  unfold copyEdges edges
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨c.toHom.map_adj hab, a, b, hab, rfl⟩
theorem le_deletionDistance {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n))
    (H : Pattern) (hH : H ∈ F) (C : Finset (Appearance H G)) (hC : EdgeDisjoint C) :
    (C.card : ℝ≥0∞) ≤ deletionDistance F G := by
  classical
  unfold deletionDistance
  refine le_iInf fun D => le_iInf fun _ => le_iInf fun hfree => ?_
  have key : ∀ c ∈ C, ∃ e, e ∈ D ∧ e ∈ copyEdges c := by
    intro c hc
    by_contra hno
    push Not at hno
    have hfH := hfree H hH
    refine hfH.false ⟨⟨c, fun {a b} hab => ?_⟩, c.injective⟩
    simp only [delete, SimpleGraph.deleteEdges_adj]
    exact ⟨c.toHom.map_adj hab, fun hmem => hno _ hmem ((mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩)⟩
  choose f hfD hfc using key
  have : C.attach.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn (fun x => f x.1 x.2) (fun x _ => hfD x.1 x.2) ?_
    intro x _ y _ hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hd := hC x.1 x.2 y.1 y.2 hne'
    exact Finset.disjoint_left.1 hd (hfc x.1 x.2) (by simp only at hxy; rw [hxy]; exact hfc y.1 y.2)
  rw [Finset.card_attach] at this
  exact_mod_cast this
theorem deletionDistance_le_card {n : ℕ} (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k) (G : SimpleGraph (Fin n)) :
    deletionDistance F G ≤ (edges G).card := by
  classical
  have hfree : Free F (delete G (edges G)) := by
    intro H hH
    constructor
    intro c
    obtain ⟨e, he⟩ := Finset.card_pos.1 (hF H hH).1.2
    induction e using Sym2.ind with
    | h a b =>
    have hab : H.graph.Adj a b := by
      unfold edges at he; simpa using he
    have := c.toHom.map_adj hab
    simp only [delete, SimpleGraph.deleteEdges_adj] at this
    apply this.2
    rw [Finset.mem_coe]
    unfold edges
    rw [SimpleGraph.mem_edgeFinset]
    exact this.1
  unfold deletionDistance
  exact iInf_le_of_le (edges G) (iInf_le_of_le subset_rfl (iInf_le_of_le hfree le_rfl))
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Comb1
open scoped ENNReal
lemma count_roles (H : Pattern) (hH : 0 < H.order) {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Appearance H G) [DecidablePred (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)] :
    (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card *
      H.order ^ H.order = H.order ^ n := by
  classical
  have : Nonempty (Fin H.order) := ⟨⟨0, hH⟩⟩
  have hinj : Function.Injective c := c.injective
  let e : {ρ : Fin n → Fin H.order // ∀ a, ρ (c a) = a} ≃
      ({v : Fin n // v ∉ Set.range c} → Fin H.order) :=
    { toFun := fun ρ v => ρ.1 v.1
      invFun := fun g => ⟨fun v => if h : v ∈ Set.range c then Function.invFun c v else g ⟨v, h⟩,
        fun a => by
          have : c a ∈ Set.range c := ⟨a, rfl⟩
          simp only [this, dite_true]
          exact Function.leftInverse_invFun hinj a⟩
      left_inv := by
        intro ρ
        apply Subtype.ext
        funext v
        by_cases h : v ∈ Set.range c
        · obtain ⟨a, rfl⟩ := h
          simp only [Set.mem_range_self, dite_true]
          rw [Function.leftInverse_invFun hinj a, ρ.2 a]
        · simp [h]
      right_inv := by
        intro g
        funext v
        simp [v.2] }
  have h1 : (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card =
      H.order ^ (n - H.order) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have hc : Fintype.card {v // v ∈ Set.range c} = H.order := by
      exact (Fintype.card_congr (Equiv.ofInjective c hinj)).symm.trans (Fintype.card_fin _)
    congr 2
  have hle : H.order ≤ n := by
    have := Fintype.card_le_of_injective c hinj
    simpa using this
  rw [h1, ← pow_add, Nat.sub_add_cancel hle]
theorem _root_.WeakGraphOracles.OneSided.W8.role_pres (H : Pattern) (hH : 0 < H.order) {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Appearance H G)) :
    ∃ C' ⊆ C, RolePreserving C' ∧ (C.card : ℝ) ≤ (H.order : ℝ) ^ H.order * C'.card := by
  classical
  rcases C.eq_empty_or_nonempty with hC | ⟨c0, hc0⟩
  · refine ⟨∅, by simp [hC], ⟨fun _ => ⟨0, hH⟩, by simp⟩, by simp [hC]⟩
  have : Nonempty (Fin H.order) := ⟨⟨0, hH⟩⟩
  let S : (Fin n → Fin H.order) → Finset (Appearance H G) :=
    fun ρ => C.filter (fun c => ∀ a, ρ (c a) = a)
  have hsum : ∑ ρ : Fin n → Fin H.order, H.order ^ H.order * (S ρ).card =
      ∑ _ρ : Fin n → Fin H.order, C.card := by
    have hA : ∑ ρ : Fin n → Fin H.order, (S ρ).card =
        ∑ c ∈ C, (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card := by
      simp only [S, Finset.card_filter]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hA, Finset.mul_sum]
    have hB : ∀ c ∈ C, H.order ^ H.order *
        (Finset.univ.filter (fun ρ : Fin n → Fin H.order => ∀ a, ρ (c a) = a)).card =
        H.order ^ n := by
      intro c _
      rw [mul_comm]
      exact count_roles H hH G c
    rw [Finset.sum_congr rfl hB, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin n → Fin H.order)))
    Finset.univ_nonempty hsum.ge
  refine ⟨S ρ, Finset.filter_subset _ _, ⟨ρ, fun c hc a => (Finset.mem_filter.1 hc).2 a⟩, ?_⟩
  exact_mod_cast hρ
noncomputable def ce {n : ℕ} {G : SimpleGraph (Fin n)} (x : Σ H : Pattern, Appearance H G) :
    Finset (Sym2 (Fin n)) := copyEdges x.2
lemma copyEdges_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    copyEdges c ⊆ edges G := by
  classical
  intro e he
  unfold copyEdges at he
  exact (Finset.mem_filter.1 he).1
lemma card_copyEdges_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    (copyEdges c).card ≤ (edges H.graph).card := by
  classical
  have hsub : copyEdges c ⊆ (edges H.graph).image (Sym2.map c) := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := (mem_copyEdges c e).1 he
    refine Finset.mem_image.2 ⟨s(a, b), ?_, by simp⟩
    unfold edges
    simpa using hab
  exact (Finset.card_le_card hsub).trans Finset.card_image_le
lemma copyEdges_nonempty {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    (hH : 0 < (edges H.graph).card) : (copyEdges c).Nonempty := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.1 hH
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.graph.Adj a b := by
      unfold edges at he
      simpa using he
    exact ⟨s(c a, c b), (mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩⟩
def PackOf {n : ℕ} (F : Finset Pattern) (G : SimpleGraph (Fin n)) (j : ℕ) : Prop :=
  ∃ D : Finset (Σ H : Pattern, Appearance H G), (∀ x ∈ D, x.1 ∈ F) ∧
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (ce x) (ce y)) ∧ D.card = j
lemma pack_le {n : ℕ} (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k)
    (G : SimpleGraph (Fin n)) (j : ℕ) (hj : PackOf F G j) : j ≤ (edges G).card := by
  classical
  obtain ⟨D, hF', hdis, rfl⟩ := hj
  have h1 : D.card ≤ (D.biUnion ce).card := by
    rw [Finset.card_biUnion (fun x hx y hy hxy => hdis x hx y hy hxy)]
    calc D.card = ∑ _x ∈ D, 1 := by simp
      _ ≤ ∑ x ∈ D, (ce x).card := Finset.sum_le_sum fun x hx =>
          Finset.card_pos.2 (copyEdges_nonempty x.2 (hF x.1 (hF' x hx)).1.2)
  refine h1.trans (Finset.card_le_card ?_)
  intro e he
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 he
  exact copyEdges_subset x.2 hx
theorem _root_.WeakGraphOracles.OneSided.W8.forbidden_copy_packing' (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k)
    {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hfar : EdgeFar F ε G) :
    ∃ H ∈ F, ∃ C : Finset (Appearance H G), EdgeDisjoint C ∧
      ε * (edges G).card / ((F.card : ℝ) * k) ≤ (C.card : ℝ) := by
  classical
  set m := Nat.findGreatest (PackOf F G) (edges G).card with hm
  have hP0 : PackOf F G 0 := ⟨∅, by simp, by simp, rfl⟩
  obtain ⟨D, hDF, hDdis, hDcard⟩ : PackOf F G m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ¬ PackOf F G (m + 1) := by
    intro h
    have hle := pack_le F k hF G _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hle h
  set Del := D.biUnion ce with hDel
  have hDelsub : Del ⊆ edges G := by
    intro e he
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 he
    exact copyEdges_subset x.2 hx
  have hfree : Free F (delete G Del) := by
    intro H hH
    refine ⟨fun c => ?_⟩
    have hle : delete G Del ≤ G := by
      unfold delete
      exact SimpleGraph.deleteEdges_le _
    let c' : Appearance H G := (SimpleGraph.Copy.ofLE _ _ hle).comp c
    have hc'disj : Disjoint (copyEdges c') Del := by
      rw [Finset.disjoint_left]
      intro e he hd
      obtain ⟨a, b, hab, rfl⟩ := (mem_copyEdges c' e).1 he
      have hadj := c.toHom.map_adj hab
      unfold delete at hadj
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 hd
    have hnotin : (⟨H, c'⟩ : Σ H : Pattern, Appearance H G) ∉ D := by
      intro hin
      obtain ⟨e, he⟩ := copyEdges_nonempty c' (hF H hH).1.2
      have : e ∈ Del := Finset.mem_biUnion.2 ⟨_, hin, he⟩
      exact Finset.disjoint_left.1 hc'disj he this
    apply hmax
    refine ⟨insert ⟨H, c'⟩ D, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hH
      · exact hDF x hx
    · have key : ∀ y ∈ D, Disjoint (ce (⟨H, c'⟩ : Σ H : Pattern, Appearance H G)) (ce y) := by
        intro y hy
        refine Finset.disjoint_of_subset_right ?_ hc'disj
        intro e he
        exact Finset.mem_biUnion.2 ⟨y, hy, he⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd rfl hxy
      · exact key y hy
      · exact (key x hx).symm
      · exact hDdis x hx y hy hxy
    · rw [Finset.card_insert_of_notMem hnotin, hDcard]
  have hd : deletionDistance F G ≤ (Del.card : ℝ≥0∞) :=
    (iInf_le _ Del).trans ((iInf_le _ hDelsub).trans (iInf_le _ hfree))
  have hDelcard : Del.card ≤ k * m := by
    calc Del.card ≤ ∑ x ∈ D, (ce x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ D, k := Finset.sum_le_sum fun x hx =>
          (card_copyEdges_le x.2).trans (hF x.1 (hDF x hx)).2
      _ = k * m := by rw [Finset.sum_const, hDcard, smul_eq_mul, mul_comm]
  have hlt : ε * (edges G).card < (k * m : ℝ) := by
    have h1 : ENNReal.ofReal (ε * (edges G).card) < ENNReal.ofReal ((k * m : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      calc ENNReal.ofReal (ε * (edges G).card) < deletionDistance F G := hfar
        _ ≤ (Del.card : ℝ≥0∞) := hd
        _ ≤ ((k * m : ℕ) : ℝ≥0∞) := by exact_mod_cast hDelcard
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    exact_mod_cast this
  have hnonneg : 0 ≤ ε * (edges G).card := by positivity
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hlt; simp at hlt; linarith
    · exact h
  obtain ⟨x0, hx0⟩ : D.Nonempty := by
    rw [← Finset.card_pos, hDcard]; exact hmpos
  have hFne : F.Nonempty := ⟨x0.1, hDF x0 hx0⟩
  let cnt : Pattern → ℕ := fun H => (D.filter (fun x => x.1 = H)).card
  have hsumcnt : ∑ H ∈ F, cnt H = m := by
    rw [← hDcard]
    exact (Finset.card_eq_sum_card_fiberwise (fun x hx => hDF x hx)).symm
  have hFcard : (0 : ℝ) < F.card := by exact_mod_cast hFne.card_pos
  obtain ⟨H, hHF, hHcnt⟩ := Finset.exists_le_of_sum_le hFne
    (f := fun _ => (m : ℝ) / F.card) (g := fun H => (cnt H : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      have : (∑ H ∈ F, (cnt H : ℝ)) = m := by exact_mod_cast hsumcnt
      rw [this]
      field_simp
      rfl)
  let mk : Appearance H G → Σ H : Pattern, Appearance H G := fun c => ⟨H, c⟩
  have hinj : Set.InjOn mk (mk ⁻¹' (↑D : Set (Σ H : Pattern, Appearance H G))) := by
    intro a _ b _ hab
    simpa [mk] using hab
  refine ⟨H, hHF, D.preimage mk hinj, ?_, ?_⟩
  · intro c hc d hd hcd
    have hc' := Finset.mem_preimage.1 hc
    have hd' := Finset.mem_preimage.1 hd
    exact hDdis _ hc' _ hd' (fun h => hcd (by simpa [mk] using h))
  · have hcard : (D.preimage mk hinj).card = cnt H := by
      rw [Finset.card_preimage]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      constructor
      · rintro ⟨y, rfl⟩; rfl
      · intro h; obtain ⟨a, b⟩ := x; simp only at h; subst h; exact ⟨b, rfl⟩
    rw [hcard]
    refine le_trans ?_ hHcnt
    show ε * (edges G).card / ((F.card : ℝ) * k) ≤ (m : ℝ) / F.card
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]; positivity
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by positivity) hFcard]
      have : ε * (edges G).card * F.card ≤ (k * m : ℝ) * F.card :=
        mul_le_mul_of_nonneg_right hlt.le hFcard.le
      nlinarith
theorem role_preserving_subcollection (H : Pattern) (hH : EligiblePattern H)
    {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hfar : EdgeFar {H} ε G) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C)
    (hsize : ε * (edges G).card / (edges H.graph).card ≤ (C.card : ℝ)) :
    ∃ C' : Finset (Appearance H G), C' ⊆ C ∧ EdgeDisjoint C' ∧
      RolePreserving C' ∧
      ε * (edges G).card /
        (2 * (edges H.graph).card * (H.order : ℝ) ^ H.order) ≤ (C'.card : ℝ) := by
  have hord : 0 < H.order := by
    obtain ⟨v⟩ := hH.1.nonempty
    exact Fin.pos v
  obtain ⟨C', hsub, hrp, hcard⟩ := role_pres H hord G C
  refine ⟨C', hsub, fun c hc d hd hcd => hdis c (hsub hc) d (hsub hd) hcd, hrp, ?_⟩
  have he : (0 : ℝ) < (edges H.graph).card := by exact_mod_cast hH.2
  have hr : (0 : ℝ) < (H.order : ℝ) ^ H.order := by positivity
  have hx : 0 ≤ ε * (edges G).card := by positivity
  set e : ℝ := ((edges H.graph).card : ℝ)
  set R : ℝ := (H.order : ℝ) ^ H.order
  rw [div_le_iff₀ (by positivity)]
  have h1 : ε * (edges G).card ≤ C.card * e := by
    rwa [div_le_iff₀ he] at hsize
  have h2 : (C.card : ℝ) * e ≤ R * C'.card * e := mul_le_mul_of_nonneg_right hcard he.le
  nlinarith
end Comb1
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Comb2
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  unfold edges
  simp [SimpleGraph.mem_edgeFinset]
open Classical in
noncomputable def edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  (edges G).filter (fun e => ∀ x ∈ e, x ∈ S)
open Classical in
lemma edgesIn_erase_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    (edgesIn G S).card ≤ (edgesIn G (S.erase v)).card + (S.filter (G.Adj v)).card := by
  have hsub : edgesIn G S ⊆ edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w)) := by
    intro e he
    unfold edgesIn at he ⊢
    rw [Finset.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    induction e using Sym2.ind with
    | h a b =>
      have hadj : G.Adj a b := by rw [mem_edges] at he1; exact he1
      have ha : a ∈ S := he2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := he2 b (Sym2.mem_mk_right a b)
      by_cases hav : a = v
      · subst hav
        right
        exact ⟨b, Finset.mem_filter.2 ⟨hb, hadj⟩, rfl⟩
      · by_cases hbv : b = v
        · subst hbv
          right
          exact ⟨a, Finset.mem_filter.2 ⟨ha, hadj.symm⟩, Sym2.eq_swap⟩
        · left
          refine ⟨he1, ?_⟩
          intro x hx
          rw [Sym2.mem_iff] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.2 ⟨hav, ha⟩
          · exact Finset.mem_erase.2 ⟨hbv, hb⟩
  calc (edgesIn G S).card ≤ (edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        Finset.card_le_card hsub
    _ ≤ (edgesIn G (S.erase v)).card + ((S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        Finset.card_union_le _ _
    _ ≤ _ := by gcongr; exact Finset.card_image_le
open Classical in
lemma ncard_nbr_inter {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    (G.neighborSet v ∩ (S : Set (Fin n))).ncard = (S.filter (G.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborSet, and_comm]
lemma edgesIn_empty {n : ℕ} (G : SimpleGraph (Fin n)) : edgesIn G ∅ = ∅ := by
  unfold edgesIn
  apply Finset.filter_false_of_mem
  intro e _ h
  induction e using Sym2.ind with
  | h a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)
lemma edgesIn_le_degenerate {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hG : HadwigerConj.IsDegenerate G h) :
    ∀ S : Finset (Fin n), (edgesIn G S).card ≤ h * S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    classical
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst hS; simp [edgesIn_empty]
    · obtain ⟨v, hv, hdeg⟩ := hG (S : Set (Fin n)) (by exact_mod_cast hS)
      have hvS : v ∈ S := by exact_mod_cast hv
      rw [ncard_nbr_inter] at hdeg
      have h1 := edgesIn_erase_le G S v
      have h2 := ih (S.erase v) (Finset.erase_ssubset hvS)
      have h3 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
      calc (edgesIn G S).card ≤ h * (S.erase v).card + h := by omega
        _ = h * S.card := by rw [← h3]; ring
theorem _root_.WeakGraphOracles.OneSided.W8.degenerate_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hG : HadwigerConj.IsDegenerate G h) (S : Finset (Fin n))
    (hS : ∀ v w, G.Adj v w → v ∈ S) : (edges G).card ≤ h * S.card := by
  have : edges G ⊆ edgesIn G S := by
    intro e he
    unfold edgesIn
    rw [Finset.mem_filter]
    refine ⟨he, ?_⟩
    rw [mem_edges] at he
    induction e using Sym2.ind with
    | h a b =>
      intro x hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact hS _ _ he
      · exact hS _ _ he.symm
  exact (Finset.card_le_card this).trans (edgesIn_le_degenerate G h hG S)
theorem _root_.WeakGraphOracles.OneSided.W8.semi_bipartite_degeneracy' {n : ℕ} (G : SimpleGraph (Fin n)) (h : ℕ)
    (hsemi : SemiBipartite G h) :
    HadwigerConj.IsDegenerate G h ∧ (edges G).card ≤ h * n := by
  have hdeg : HadwigerConj.IsDegenerate G h := by
    intro S hS
    by_cases hl : ∃ v ∈ S, ¬ Heavy G h v
    · obtain ⟨v, hv, hlight⟩ := hl
      refine ⟨v, hv, ?_⟩
      unfold Heavy at hlight
      have : (G.neighborSet v ∩ S).ncard ≤ (G.neighborSet v).ncard :=
        Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      omega
    · push Not at hl
      obtain ⟨v, hv⟩ := hS
      refine ⟨v, hv, ?_⟩
      have : G.neighborSet v ∩ S = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hvw hw
        exact hsemi v w hvw ⟨hl v hv, hl w hw⟩
      rw [this, Set.ncard_empty]
      exact Nat.zero_le _
  refine ⟨hdeg, ?_⟩
  have := degenerate_card_edges G h hdeg Finset.univ (fun _ _ _ => Finset.mem_univ _)
  simpa using this
lemma embed_tree {n : ℕ} (G' : SimpleGraph (Fin n)) (S : Set (Fin n)) (k : ℕ) (hS : S.Nonempty)
    (hdeg : ∀ x ∈ S, k ≤ (G'.neighborSet x ∩ S).ncard) :
    ∀ (m : ℕ) (V : Type) [Fintype V] (T : SimpleGraph V), Fintype.card V = m → T.IsTree →
      m ≤ k + 1 → ∃ f : V → Fin n, Function.Injective f ∧ (∀ x, f x ∈ S) ∧
        ∀ a b, T.Adj a b → G'.Adj (f a) (f b) := by
  intro m
  induction m with
  | zero =>
    intro V _ T hc hT _
    have := Fintype.card_pos_iff.2 hT.connected.nonempty
    omega
  | succ m ih =>
    intro V _ T hc hT hm
    classical
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      obtain ⟨s, hs⟩ := hS
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      refine ⟨fun _ => s, fun a b _ => Subsingleton.elim a b, fun _ => hs, fun a b hab => ?_⟩
      exact absurd (Subsingleton.elim a b) hab.ne
    · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hvu, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hv
      have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hc' : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} = m := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]; rfl
      obtain ⟨f', hinj, hS', hadj'⟩ := ih {x : V // x ∈ ({v}ᶜ : Set V)} (T.induce ({v}ᶜ : Set V))
        hc' hT' (by omega)
      have huv : u ≠ v := hvu.ne.symm
      let u' : {x : V // x ∈ ({v}ᶜ : Set V)} := ⟨u, huv⟩
      have hex : ∃ w, G'.Adj (f' u') w ∧ w ∈ S ∧ ∀ y, f' y ≠ w := by
        by_contra hcon
        push Not at hcon
        let A := (Finset.univ.filter fun w => G'.Adj (f' u') w ∧ w ∈ S)
        have hA : k ≤ A.card := by
          have h1 := hdeg (f' u') (hS' u')
          have h2 : G'.neighborSet (f' u') ∩ S = (A : Set (Fin n)) := by
            ext x; simp [A, SimpleGraph.mem_neighborSet]
          rw [h2, Set.ncard_coe_finset] at h1
          exact h1
        have hsub : A ⊆ (Finset.univ.image f').erase (f' u') := by
          intro w hw
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨y, hy⟩ := hcon w hw.1 hw.2
          rw [Finset.mem_erase]
          refine ⟨fun h => ?_, Finset.mem_image.2 ⟨y, Finset.mem_univ _, hy⟩⟩
          rw [h] at hw
          exact hw.1.ne rfl
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.card_image_of_injective _ hinj, Finset.card_univ, hc'] at this
        omega
      obtain ⟨w, hw1, hw2, hw3⟩ := hex
      refine ⟨fun x => if h : x = v then w else f' ⟨x, h⟩, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a = v <;> by_cases hb : b = v
        · rw [ha, hb]
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab.symm (hw3 _)
        · simp only [ha, hb, dite_true, dite_false] at hab
          exact absurd hab (hw3 _)
        · simp only [ha, hb, dite_false] at hab
          have := hinj hab
          exact congrArg Subtype.val this
      · intro x
        by_cases hx : x = v
        · simp only [hx, dite_true]; exact hw2
        · simp only [hx, dite_false]; exact hS' _
      · intro a b hab
        by_cases ha : a = v
        · have hb : b = u := huniq b (ha ▸ hab)
          have hbv : b ≠ v := hb ▸ huv
          simp only [ha, hbv, dite_true, dite_false]
          have : (⟨b, hbv⟩ : {x : V // x ∈ ({v}ᶜ : Set V)}) = u' := Subtype.ext hb
          rw [this]
          exact hw1.symm
        · by_cases hb : b = v
          · have ha' : a = u := huniq a (hb ▸ hab.symm)
            simp only [ha, hb, dite_true, dite_false]
            have : (⟨a, ha⟩ : {x : V // x ∈ ({v}ᶜ : Set V)}) = u' := Subtype.ext ha'
            rw [this]
            exact hw1
          · simp only [ha, hb, dite_false]
            exact hadj' ⟨a, ha⟩ ⟨b, hb⟩ hab
lemma copyEdges_card_le {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance T G) :
    (copyEdges c).card ≤ (edges T.graph).card := by
  classical
  have : copyEdges c ⊆ (edges T.graph).image (Sym2.map c) := by
    intro e he
    rw [mem_copyEdges] at he
    obtain ⟨a, b, hab, rfl⟩ := he
    rw [Finset.mem_image]
    exact ⟨s(a, b), (mem_edges _ _).2 hab, rfl⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le
lemma copyEdges_nonempty {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)}
    (hk1 : 1 ≤ (edges T.graph).card) (c : Appearance T G) : (copyEdges c).Nonempty := by
  obtain ⟨e, he⟩ := Finset.card_pos.1 hk1
  rw [mem_edges] at he
  induction e using Sym2.ind with
  | h a b => exact ⟨s(c a, c b), (mem_copyEdges c _).2 ⟨a, b, he, rfl⟩⟩
lemma extend (T : Pattern) (hT : T.graph.IsTree) (k : ℕ)
    (hk : (edges T.graph).card ≤ k) {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : ∀ v w, G.Adj v w → v ∈ U) (hdense : 2 * k * U.card ≤ (edges G).card)
    (C : Finset (Appearance T G)) (hC : 2 * k * C.card < (edges G).card) :
    ∃ c : Appearance T G, ∀ d ∈ C, Disjoint (copyEdges c) (copyEdges d) := by
  classical
  set D := C.biUnion copyEdges with hDdef
  have hD : D.card ≤ k * C.card := by
    refine Finset.card_biUnion_le.trans ?_
    have := Finset.sum_le_card_nsmul C (fun d => (copyEdges d).card) k
      (fun d _ => (copyEdges_card_le d).trans hk)
    simpa [mul_comm] using this
  set G' := G.deleteEdges (D : Set (Sym2 (Fin n))) with hG'
  have hmemG' : ∀ e, e ∈ G'.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ D := by
    intro e
    rw [hG', SimpleGraph.edgeSet_deleteEdges]
    simp
  have hE' : (edges G).card ≤ (edges G').card + D.card := by
    have : edges G ⊆ edges G' ∪ D := by
      intro e he
      rw [Finset.mem_union]
      by_cases heD : e ∈ D
      · exact Or.inr heD
      · left
        rw [mem_edges, hmemG']
        exact ⟨(mem_edges _ _).1 he, heD⟩
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hcore : ∃ S : Set (Fin n), S.Nonempty ∧ ∀ x ∈ S, k ≤ (G'.neighborSet x ∩ S).ncard := by
    by_contra hno
    push Not at hno
    have hdg : HadwigerConj.IsDegenerate G' k := by
      intro S hS
      obtain ⟨x, hx, h⟩ := hno S hS
      exact ⟨x, hx, h.le⟩
    have h5 := degenerate_card_edges G' k hdg U (fun v w h => hU v w h.1)
    have e1 : 2 * k * C.card = 2 * (k * C.card) := by ring
    have e2 : 2 * k * U.card = 2 * (k * U.card) := by ring
    rw [e1] at hC
    rw [e2] at hdense
    omega
  obtain ⟨S, hSne, hSdeg⟩ := hcore
  have horder : T.order ≤ k + 1 := by
    have := hT.card_edgeFinset
    unfold edges at hk
    simp only [Fintype.card_fin] at this
    convert (show (T.graph.edgeFinset).card + 1 ≤ k + 1 by
      have : (T.graph.edgeFinset).card ≤ k := by convert hk
      omega) using 1
    omega
  obtain ⟨f, hinj, -, hadj⟩ := embed_tree G' S k hSne hSdeg T.order (Fin T.order) T.graph
    (Fintype.card_fin _) hT horder
  let c' : SimpleGraph.Copy T.graph G' := ⟨⟨f, fun {a b} h => hadj a b h⟩, hinj⟩
  let c : Appearance T G := (SimpleGraph.Copy.ofLE G' G (fun _ _ h => h.1)).comp c'
  refine ⟨c, fun d hd => Finset.disjoint_left.2 fun e he hed => ?_⟩
  rw [mem_copyEdges] at he
  obtain ⟨a, b, hab, rfl⟩ := he
  have hG'ab : G'.Adj (f a) (f b) := hadj a b hab
  have hmem : s(f a, f b) ∈ G'.edgeSet := hG'ab
  have hD' : s(c a, c b) ∈ D := Finset.mem_biUnion.2 ⟨d, hd, hed⟩
  exact ((hmemG' _).1 hmem).2 hD'
theorem _root_.WeakGraphOracles.OneSided.W8.tree_packing (T : Pattern) (hT : T.graph.IsTree) (k : ℕ) (hk1 : 1 ≤ (edges T.graph).card)
    (hk : (edges T.graph).card ≤ k) {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (hU : ∀ v w, G.Adj v w → v ∈ U) (hdense : 2 * k * U.card ≤ (edges G).card) :
    ∃ C : Finset (Appearance T G), EdgeDisjoint C ∧ ((edges G).card : ℝ) ≤ 2 * k * C.card := by
  classical
  have key : ∀ j : ℕ, ∃ C : Finset (Appearance T G), EdgeDisjoint C ∧
      (C.card = j ∨ (edges G).card ≤ 2 * k * C.card) := by
    intro j
    induction j with
    | zero => exact ⟨∅, by simp [EdgeDisjoint], Or.inl rfl⟩
    | succ j ih =>
      obtain ⟨C, hCd, hC⟩ := ih
      by_cases hbig : (edges G).card ≤ 2 * k * C.card
      · exact ⟨C, hCd, Or.inr hbig⟩
      · have hcj : C.card = j := hC.resolve_right hbig
        obtain ⟨c, hc⟩ := extend T hT k hk G U hU hdense C (not_le.1 hbig)
        have hcC : c ∉ C := by
          intro h
          have h1 := hc c h
          obtain ⟨e, he⟩ := copyEdges_nonempty hk1 c
          exact Finset.disjoint_left.1 h1 he he
        refine ⟨insert c C, ?_, Or.inl (by rw [Finset.card_insert_of_notMem hcC, hcj])⟩
        intro x hx y hy hxy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hc y hy
        · exact (hc x hx).symm
        · exact hCd x hx y hy hxy
  obtain ⟨C, hCd, hC⟩ := key (edges G).card
  refine ⟨C, hCd, ?_⟩
  have hk0 : 1 ≤ k := hk1.trans hk
  have : (edges G).card ≤ 2 * k * C.card := by
    rcases hC with h | h
    · rw [h]; nlinarith
    · exact h
  exact_mod_cast this
end Comb2
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Transfer
open scoped ENNReal
lemma key (a : ℝ) (ha : 0 ≤ a) (m m2 : ℕ) (hm : 0 < m) (hm2 : 0 < m2)
    (h : a * m ≤ m2) :
    ENNReal.ofReal (a / 2) * (m2 : ℝ≥0∞)⁻¹ ≤ 2⁻¹ * (m : ℝ≥0∞)⁻¹ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm2' : (0:ℝ) < m2 := by exact_mod_cast hm2
  rw [← ENNReal.ofReal_natCast m2, ← ENNReal.ofReal_natCast m,
    ← ENNReal.ofReal_inv_of_pos hm', ← ENNReal.ofReal_inv_of_pos hm2',
    ← ENNReal.ofReal_mul (by positivity)]
  have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, mul_comm (2⁻¹ : ℝ)]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [mul_assoc, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), mul_one]
  rw [mul_inv_le_iff₀ hm2', inv_mul_eq_div, le_div_iff₀ hm']
  linarith
lemma c_le_half (a : ℝ) (ha1 : a ≤ 1) : ENNReal.ofReal (a / 2) ≤ 2⁻¹ := by
  have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2]; apply ENNReal.ofReal_le_ofReal; linarith
lemma c_le_one (a : ℝ) (ha1 : a ≤ 1) : ENNReal.ofReal (a / 2) ≤ 1 :=
  (c_le_half a ha1).trans (by norm_num)
lemma obs_fake {n : ℕ} (q : Query n) : observedEdges [(q, fakeReply q)] = ∅ := by
  cases q <;> ext e <;> simp [observedEdges, fakeReply]
lemma pmf_eq_pure_of_one {X : Type} (μ : PMF X) (x : X) (h : μ x = 1) : μ = PMF.pure x := by
  have hs := (PMF.apply_eq_one_iff μ x).1 h
  ext y
  rw [PMF.pure_apply]
  by_cases hy : y = x
  · subst hy; simp [h]
  · rw [if_neg hy]
    have : y ∉ μ.support := by rw [hs]; simpa using hy
    simpa [PMF.mem_support_iff] using this
lemma prob_run_ask {n : ℕ} {α : Type} (K : Query n → PMF (Reply n)) (q : Query n)
    (k : Reply n → Prog (Query n) (Reply n) α) (S : Set (Sym2 (Fin n)))
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    prob (Prog.run K (Prog.ask q k)) (fun o => Ev (S ∪ observedEdges o.2)) =
      ∑' r, K q r * prob (Prog.run K (k r))
        (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
  rw [Prog.run_ask, prob_bind]
  congr 1; funext r; congr 1
  rw [prob_map]
  congr 1; funext o
  rw [observedEdges_cons, Set.union_assoc]
lemma prob_pretend_ask {n : ℕ} {α : Type} (K : Query n → PMF (Reply n)) (q : Query n)
    (k : Reply n → Prog (Query n) (Reply n) α) (E : α × List (Query n × Reply n) → Prop) :
    prob (Prog.run K (pretend (Prog.ask q k))) E =
      2⁻¹ * prob (Prog.run K (Prog.ask q (fun r => pretend (k r)))) E +
      2⁻¹ * prob (Prog.run K (pretend (k (fakeReply q)))) E := by
  rw [show pretend (Prog.ask q k) = Prog.rand Bool (PMF.uniformOfFintype Bool) (fun b =>
      if b then Prog.ask q (fun r => pretend (k r)) else pretend (k (fakeReply q))) from rfl]
  rw [Prog.run_rand, prob_bind, tsum_fintype, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply]
lemma good_or_bad {n : ℕ} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card) (q : Query n) :
    (∀ r, ENNReal.ofReal (a / 2) * oracle G2 q r ≤ 2⁻¹ * oracle G q r) ∨
      oracle G2 q = PMF.pure (fakeReply q) := by
  cases q with
  | randomEdge =>
    by_cases h0 : (edges G2).card = 0
    · right
      apply pmf_eq_pure_of_one
      show oracle G2 _ Reply.noEdge = 1
      rw [oracle_noEdge_apply, if_pos h0]
    · left
      intro r
      by_cases hr : oracle G2 Query.randomEdge r = 0
      · rw [hr, mul_zero]; exact bot_le
      have hsupp : r ∈ (oracle G2 Query.randomEdge).support := by
        simpa [PMF.mem_support_iff] using hr
      obtain ⟨h1, h2, h3, h4⟩ := oracle_support G2 _ r hsupp
      cases r with
      | noEdge =>
        exfalso; apply h0
        have := (h4 rfl).2
        subst this
        classical
        simp [edges]
      | isolated => obtain ⟨v, hv, -⟩ := h3 rfl; cases hv
      | neighbor w => obtain ⟨v, hv, -⟩ := h2 w rfl; cases hv
      | edge u w =>
        have hadj := (h1 u w rfl).2
        have hadjG : G.Adj u w := hle hadj
        rw [oracle_edge_apply, oracle_edge_apply, if_pos hadj, if_pos hadjG]
        have hpos : ∀ (H : SimpleGraph (Fin n)), H.Adj u w → 0 < (orientedEdges H).card := by
          intro H hH
          classical
          apply Finset.card_pos.2
          refine ⟨(u, w), ?_⟩
          simp [orientedEdges, hH]
        apply key a ha0.le _ _ (hpos G hadjG) (hpos G2 hadj)
        rw [card_orientedEdges, card_orientedEdges]
        push_cast
        nlinarith
  | randomNeighbor v =>
    by_cases h0 : deg G2 v = 0
    · right
      apply pmf_eq_pure_of_one
      show oracle G2 _ Reply.isolated = 1
      rw [oracle_isolated_apply, if_pos h0]
    · left
      intro r
      by_cases hr : oracle G2 (Query.randomNeighbor v) r = 0
      · rw [hr, mul_zero]; exact bot_le
      have hsupp : r ∈ (oracle G2 (Query.randomNeighbor v)).support := by
        simpa [PMF.mem_support_iff] using hr
      obtain ⟨h1, h2, h3, h4⟩ := oracle_support G2 _ r hsupp
      cases r with
      | noEdge => cases (h4 rfl).1
      | isolated =>
        exfalso; apply h0
        obtain ⟨v', hv', hno⟩ := h3 rfl
        cases hv'
        classical
        unfold deg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _; exact hno w
      | edge u w => cases (h1 u w rfl).1
      | neighbor w =>
        obtain ⟨v', hv', hadj⟩ := h2 w rfl
        cases hv'
        have hadjG : G.Adj v w := hle hadj
        rw [oracle_neighbor_apply, oracle_neighbor_apply, if_pos hadj, if_pos hadjG]
        have hdpos : ∀ (H : SimpleGraph (Fin n)), H.Adj v w → 0 < deg H v := by
          intro H hH
          classical
          unfold deg
          apply Finset.card_pos.2
          exact ⟨w, by simp [hH]⟩
        exact key a ha0.le _ _ (hdpos G hadjG) (hdpos G2 hadj) (hdeg v (hdpos G2 hadj))
theorem transfer_gen {n : ℕ} {α : Type} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card)
    (p : Prog (Query n) (Reply n) α) (d : ℕ) (hb : p.Bounded d)
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    ∀ S : Set (Sym2 (Fin n)),
    ENNReal.ofReal (a / 2) ^ d *
        prob (Prog.run (oracle G2) p) (fun o => Ev (S ∪ observedEdges o.2)) ≤
      prob (Prog.run (oracle G) (pretend p)) (fun o => Ev (S ∪ observedEdges o.2)) := by
  set c := ENNReal.ofReal (a / 2) with hc
  have hc1 : c ≤ 1 := c_le_one a ha1
  have hch : c ≤ 2⁻¹ := c_le_half a ha1
  induction hb with
  | ret x d =>
    intro S
    rw [show pretend (Prog.ret x : Prog (Query n) (Reply n) α) = Prog.ret x from rfl]
    rw [Prog.run_ret, Prog.run_ret]
    calc c ^ d * _ ≤ 1 * _ := by gcongr; exact pow_le_one₀ bot_le hc1
      _ = _ := one_mul _
  | rand B μ k d _ ih =>
    intro S
    rw [show pretend (Prog.rand B μ k) = Prog.rand B μ (fun b => pretend (k b)) from rfl]
    rw [Prog.run_rand, Prog.run_rand, prob_bind, prob_bind, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [mul_left_comm]
    gcongr
    exact ih b S
  | ask q k d _ ih =>
    intro S
    rw [prob_pretend_ask, prob_run_ask, prob_run_ask]
    rcases good_or_bad G G2 hle a ha0 ha1 hdeg hE q with hgood | hbad
    · calc c ^ (d + 1) * ∑' r, oracle G2 q r * prob (Prog.run (oracle G2) (k r))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2))
            = ∑' r, (c * oracle G2 q r) * (c ^ d * prob (Prog.run (oracle G2) (k r))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2))) := by
              rw [← ENNReal.tsum_mul_left]; congr 1; funext r; ring
          _ ≤ ∑' r, (2⁻¹ * oracle G q r) * prob (Prog.run (oracle G) (pretend (k r)))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
              refine ENNReal.tsum_le_tsum fun r => ?_
              exact mul_le_mul' (hgood r) (ih r _)
          _ = 2⁻¹ * ∑' r, oracle G q r * prob (Prog.run (oracle G) (pretend (k r)))
              (fun o => Ev ((S ∪ observedEdges [(q, r)]) ∪ observedEdges o.2)) := by
              rw [← ENNReal.tsum_mul_left]; congr 1; funext r; ring
          _ ≤ _ := le_self_add
    · rw [hbad]
      simp only [PMF.pure_apply]
      rw [tsum_eq_single (fakeReply q) (fun r hr => by rw [if_neg hr, zero_mul]), if_pos rfl,
        one_mul, obs_fake, Set.union_empty]
      calc c ^ (d + 1) * prob (Prog.run (oracle G2) (k (fakeReply q)))
              (fun o => Ev (S ∪ observedEdges o.2))
            = c * (c ^ d * prob (Prog.run (oracle G2) (k (fakeReply q)))
              (fun o => Ev (S ∪ observedEdges o.2))) := by ring
          _ ≤ 2⁻¹ * prob (Prog.run (oracle G) (pretend (k (fakeReply q))))
              (fun o => Ev (S ∪ observedEdges o.2)) := by
              gcongr
              exact ih _ S
          _ ≤ _ := le_add_self
theorem _root_.WeakGraphOracles.OneSided.W8.transfer {n : ℕ} {α : Type} (G G2 : SimpleGraph (Fin n)) (hle : G2 ≤ G) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hdeg : ∀ v, 0 < deg G2 v → a * deg G v ≤ deg G2 v)
    (hE : a * (edges G).card ≤ (edges G2).card)
    (p : Prog (Query n) (Reply n) α) (d : ℕ) (hb : p.Bounded d)
    (Ev : Set (Sym2 (Fin n)) → Prop) :
    ENNReal.ofReal ((a / 2) ^ d) * prob (Prog.run (oracle G2) p) (fun o => Ev (observedEdges o.2)) ≤
      prob (Prog.run (oracle G) (pretend p)) (fun o => Ev (observedEdges o.2)) := by
  have h := transfer_gen G G2 hle a ha0 ha1 hdeg hE p d hb Ev ∅
  simp only [Set.empty_union] at h
  rwa [ENNReal.ofReal_pow (by positivity)]
section Clean
open Classical
lemma deg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    deg G v = (Finset.univ.filter fun w => G.Adj v w).card := by
  unfold deg; congr
lemma deg_mono {n : ℕ} {G1 G2 : SimpleGraph (Fin n)} (h : G1 ≤ G2) (v : Fin n) :
    deg G1 v ≤ deg G2 v := by
  rw [deg_eq, deg_eq]
  apply Finset.card_le_card
  intro w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun hw => h hw
lemma sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v, (deg G v : ℝ) = 2 * (edges G).card := by
  have h1 : ∀ v, deg G v = G.degree v := by
    intro v
    rw [deg_eq, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h2 : edges G = G.edgeFinset := by unfold edges; congr
  have := SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp only [h1]
  rw [h2]
  exact_mod_cast this
lemma copyEdges_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G)
    {e : Sym2 (Fin n)} (he : e ∈ copyEdges c) : e ∈ G.edgeSet := by
  unfold copyEdges at he
  rw [Finset.mem_filter] at he
  have := he.1
  unfold edges at this
  simpa using this
lemma copyUnion_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (D : Finset (Appearance H G)) (v w : Fin n) :
    (copyUnion D).Adj v w ↔ (∃ c ∈ D, s(v, w) ∈ copyEdges c) ∧ v ≠ w := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  rfl
lemma copyUnion_mono {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {D' D : Finset (Appearance H G)} (h : D' ⊆ D) : copyUnion D' ≤ copyUnion D := by
  intro v w hvw
  rw [copyUnion_adj] at hvw ⊢
  obtain ⟨⟨c, hc, he⟩, hne⟩ := hvw
  exact ⟨⟨c, h hc, he⟩, hne⟩
lemma card_through_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (D : Finset (Appearance H G)) (hdis : EdgeDisjoint D) (v : Fin n) :
    (D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e).card ≤ deg (copyUnion D) v := by
  rw [deg_eq]
  set N := Finset.univ.filter fun w => (copyUnion D).Adj v w
  have hsub : (D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e) ⊆
      N.biUnion (fun w => D.filter fun c => s(v, w) ∈ copyEdges c) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨hcD, e, he, hve⟩ := hc
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    rw [Finset.mem_biUnion]
    refine ⟨w, ?_, ?_⟩
    · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [copyUnion_adj]
      refine ⟨⟨c, hcD, he⟩, ?_⟩
      have := copyEdges_adj c he
      exact (SimpleGraph.mem_edgeSet G).1 this |>.ne
    · rw [Finset.mem_filter]; exact ⟨hcD, he⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ N, (D.filter fun c => s(v, w) ∈ copyEdges c).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ N, 1 := by
      apply Finset.sum_le_sum
      intro w _
      apply Finset.card_le_one.2
      intro c hc d hd
      rw [Finset.mem_filter] at hc hd
      by_contra hcd
      have := hdis c hc.1 d hd.1 hcd
      exact Finset.disjoint_left.1 this hc.2 hd.2
    _ = N.card := by simp
lemma clean_aux {n : ℕ} (H : Pattern) (G : SimpleGraph (Fin n)) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C) (β : ℝ) (hβ : 0 < β) :
    ∀ m (D : Finset (Appearance H G)), D ⊆ C → D.card = m →
      ∀ B : Finset (Fin n), (∀ v ∈ B, deg (copyUnion D) v = 0) →
      ∃ C' ⊆ D, (D.card : ℝ) - β / 4 * ∑ v ∈ Bᶜ, (deg G v : ℝ) ≤ C'.card ∧
        ∀ v, 0 < deg (copyUnion C') v → β / 4 * deg G v ≤ deg (copyUnion C') v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hDC hDm B hB
  have hdisD : EdgeDisjoint D := fun c hc d hd hcd => hdis c (hDC hc) d (hDC hd) hcd
  by_cases hbad : ∃ v, 0 < deg (copyUnion D) v ∧ (deg (copyUnion D) v : ℝ) < β / 4 * deg G v
  · obtain ⟨v, hvpos, hvlt⟩ := hbad
    have hvB : v ∉ B := fun hv => by rw [hB v hv] at hvpos; exact lt_irrefl _ hvpos
    set D' := D.filter fun c => ¬ ∃ e ∈ copyEdges c, v ∈ e with hD'
    set R := D.filter fun c => ∃ e ∈ copyEdges c, v ∈ e with hR
    have hcard : R.card + D'.card = D.card := Finset.card_filter_add_card_filter_not _
    have hRle : R.card ≤ deg (copyUnion D) v := card_through_le D hdisD v
    have hD'sub : D' ⊆ D := Finset.filter_subset _ _
    have hdeg0 : deg (copyUnion D') v = 0 := by
      rw [deg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hadj
      rw [copyUnion_adj] at hadj
      obtain ⟨⟨c, hc, he⟩, _⟩ := hadj
      rw [Finset.mem_filter] at hc
      exact hc.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
    have hlt : D'.card < D.card := by
      have hRpos : 0 < R.card := by
        rw [deg_eq] at hvpos
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hvpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [copyUnion_adj] at hw
        obtain ⟨⟨c, hc, he⟩, _⟩ := hw
        exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, _, he, Sym2.mem_mk_left _ _⟩⟩
      omega
    have hB' : ∀ u ∈ insert v B, deg (copyUnion D') u = 0 := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hdeg0
      · exact Nat.le_zero.1 ((deg_mono (copyUnion_mono hD'sub) u).trans (hB u hu).le)
    obtain ⟨C', hC'sub, hC'card, hC'good⟩ :=
      ih D'.card (hDm ▸ hlt) D' (hD'sub.trans hDC) rfl (insert v B) hB'
    refine ⟨C', hC'sub.trans hD'sub, ?_, hC'good⟩
    have hsum : ∑ u ∈ Bᶜ, (deg G u : ℝ) = deg G v + ∑ u ∈ (insert v B)ᶜ, (deg G u : ℝ) := by
      rw [Finset.compl_insert]
      exact (Finset.add_sum_erase _ (fun u => (deg G u : ℝ)) (by simpa using hvB)).symm
    rw [hsum]
    have hcard' : (D.card : ℝ) = R.card + D'.card := by exact_mod_cast hcard.symm
    have hRle' : (R.card : ℝ) ≤ deg (copyUnion D) v := by exact_mod_cast hRle
    nlinarith
  · push Not at hbad
    refine ⟨D, subset_refl _, ?_, fun v hv => hbad v hv⟩
    have : 0 ≤ β / 4 * ∑ v ∈ Bᶜ, (deg G v : ℝ) := by positivity
    linarith
theorem _root_.WeakGraphOracles.OneSided.W8.clean {n : ℕ} (H : Pattern) (G : SimpleGraph (Fin n)) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C) (β : ℝ) (hβ : 0 < β) :
    ∃ C' ⊆ C, (C.card : ℝ) - β / 2 * (edges G).card ≤ C'.card ∧
      ∀ v, 0 < deg (copyUnion C') v → β / 4 * deg G v ≤ deg (copyUnion C') v := by
  obtain ⟨C', hsub, hcard, hgood⟩ :=
    clean_aux H G C hdis β hβ C.card C (subset_refl _) rfl ∅ (by simp)
  refine ⟨C', hsub, ?_, hgood⟩
  rw [Finset.compl_empty] at hcard
  have := sum_deg G
  rw [this] at hcard
  linarith
end Clean
end Transfer
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace NoTree
open scoped ENNReal
lemma card_edges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    (edges G).card = G.edgeFinset.card := by
  unfold edges
  congr
  exact Subsingleton.elim _ _
lemma turan_bound {n r : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree (r + 1)) :
    2 * r * (edges G).card ≤ (r - 1) * n ^ 2 := by
  classical
  have h1 := hG.card_edgeFinset_le
  simp only [Fintype.card_fin] at h1
  rw [← SimpleGraph.card_edgeFinset_turanGraph] at h1
  have h2 := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := n) (r := r)
  rw [card_edges_eq G]
  calc 2 * r * G.edgeFinset.card ≤ 2 * r * (SimpleGraph.turanGraph n r).edgeFinset.card := by
        gcongr
    _ ≤ _ := h2
lemma cliqueFree_of_free (H : Pattern) {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : IsEmpty (Appearance H G)) : G.CliqueFree H.order := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun c => hfree.false ?_⟩
  exact c.comp (SimpleGraph.Copy.ofLE _ _ le_top)
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  unfold edges
  exact SimpleGraph.mem_edgeFinset
lemma edges_delete_top {n : ℕ} (D : Finset (Sym2 (Fin n)))
    (hD : D ⊆ edges (⊤ : SimpleGraph (Fin n))) :
    (edges (delete (⊤ : SimpleGraph (Fin n)) D)).card + D.card =
      (edges (⊤ : SimpleGraph (Fin n))).card := by
  classical
  have : edges (delete (⊤ : SimpleGraph (Fin n)) D) = edges (⊤ : SimpleGraph (Fin n)) \ D := by
    ext e
    rw [Finset.mem_sdiff, mem_edges, mem_edges]
    simp [delete, SimpleGraph.edgeSet_deleteEdges]
  rw [this]
  exact Finset.card_sdiff_add_card_eq_card hD
lemma card_edges_top (n : ℕ) :
    ((edges (⊤ : SimpleGraph (Fin n))).card : ℝ) = n * (n - 1) / 2 := by
  classical
  rw [card_edges_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.cast_choose_two]
theorem top_far (F : Finset Pattern) (H : Pattern) (hH : H ∈ F) (h2 : 2 ≤ H.order) (n : ℕ)
    (hn : 2 * H.order ≤ n) :
    EdgeFar F (1 / (2 * (H.order : ℝ))) (⊤ : SimpleGraph (Fin n)) := by
  classical
  set ρ := H.order with hρdef
  have hρ : (2 : ℝ) ≤ ρ := by exact_mod_cast h2
  have hnρ : (2 * ρ : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℝ := ((n : ℝ) ^ 2 - ρ * n) / (2 * ρ) with hL
  have hLpos : 0 < L := by
    rw [hL]; apply div_pos _ (by positivity)
    nlinarith
  unfold EdgeFar deletionDistance
  rw [card_edges_top]
  calc ENNReal.ofReal (1 / (2 * (ρ : ℝ)) * (n * (n - 1) / 2)) < ENNReal.ofReal L := by
        rw [ENNReal.ofReal_lt_ofReal_iff hLpos, hL, one_div, ← div_eq_inv_mul,
          div_lt_div_iff₀ (by positivity) (by positivity)]
        have hx : 0 < (n : ℝ) * (n - 2 * ρ + 1) := mul_pos (by linarith) (by linarith)
        have hρ0 : (0 : ℝ) < ρ := by linarith
        nlinarith [mul_pos hx hρ0]
    _ ≤ _ := by
      refine le_iInf fun D => le_iInf fun hD => le_iInf fun hfree => ?_
      have hfH := hfree H hH
      have hcf : (delete (⊤ : SimpleGraph (Fin n)) D).CliqueFree ((ρ - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
        exact cliqueFree_of_free H _ hfH
      have hT := turan_bound (n := n) (r := ρ - 1) _ hcf
      have hsum := edges_delete_top D hD
      set M := (edges (delete (⊤ : SimpleGraph (Fin n)) D)).card
      have hsumR : (M : ℝ) + D.card = n * (n - 1) / 2 := by
        rw [← card_edges_top]; exact_mod_cast hsum
      have hTR : (2 * ((ρ : ℝ) - 1)) * M ≤ ((ρ : ℝ) - 1 - 1) * n ^ 2 := by
        have : ((2 * (ρ - 1) * M : ℕ) : ℝ) ≤ (((ρ - 1 - 1) * n ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hT
        push_cast [Nat.cast_sub (show 1 ≤ ρ by omega),
          Nat.cast_sub (show 1 ≤ ρ - 1 by omega)] at this
        linarith
      have hDle : L ≤ D.card := by
        rw [hL, div_le_iff₀ (by positivity)]
        have hD0 : (0 : ℝ) ≤ D.card := by positivity
        nlinarith
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hDle
def vertsOne {n : ℕ} : Query n × Reply n → Finset (Fin n)
  | (_, Reply.edge u w) => {u, w}
  | (Query.randomNeighbor v, Reply.neighbor w) => {v, w}
  | _ => ∅
def verts {n : ℕ} : List (Query n × Reply n) → Finset (Fin n)
  | [] => ∅
  | x :: t => vertsOne x ∪ verts t
lemma card_vertsOne {n : ℕ} (x : Query n × Reply n) : (vertsOne x).card ≤ 2 := by
  rcases x with ⟨a, r⟩
  cases r with
  | edge u w => exact Finset.card_le_two
  | neighbor w =>
    cases a with
    | randomEdge => simp [vertsOne]
    | randomNeighbor v => exact Finset.card_le_two
  | noEdge => simp [vertsOne]
  | isolated => simp [vertsOne]
lemma card_verts {n : ℕ} (t : List (Query n × Reply n)) : (verts t).card ≤ 2 * t.length := by
  induction t with
  | nil => simp [verts]
  | cons x t ih =>
    simp only [verts, List.length_cons]
    calc (vertsOne x ∪ verts t).card ≤ (vertsOne x).card + (verts t).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 2 * t.length := by have := card_vertsOne x; omega
      _ = 2 * (t.length + 1) := by ring
lemma vertsOne_subset {n : ℕ} {x : Query n × Reply n} {t : List (Query n × Reply n)}
    (h : x ∈ t) : vertsOne x ⊆ verts t := by
  induction t with
  | nil => simp at h
  | cons y t ih =>
    simp only [verts]
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right
lemma mem_verts_of_adj {n : ℕ} {t : List (Query n × Reply n)} {x y : Fin n}
    (h : (observedGraph t).Adj x y) : x ∈ verts t := by
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, h1 | h2⟩, -⟩ := h
  · obtain ⟨u, v, rfl, he⟩ := h1
    apply vertsOne_subset hmem
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vertsOne]
  · obtain ⟨v, w, rfl, rfl, he⟩ := h2
    apply vertsOne_subset hmem
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [vertsOne]
def newEdge {n : ℕ} : Query n × Reply n → Option (Fin n × Fin n)
  | (_, Reply.edge u w) => some (u, w)
  | (Query.randomNeighbor v, Reply.neighbor w) => some (v, w)
  | _ => none
noncomputable def edgeOf {n : ℕ} (x : Query n × Reply n) : SimpleGraph (Fin n) :=
  match newEdge x with
  | some (u, w) => SimpleGraph.edge u w
  | none => ⊥
lemma obs_snoc {n : ℕ} (pre : List (Query n × Reply n)) (x : Query n × Reply n) :
    observedGraph (pre ++ [x]) ≤ observedGraph pre ⊔ edgeOf x := by
  intro p q h
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, hh⟩, hne⟩ := h
  rcases List.mem_append.1 hmem with hm | hm
  · left
    unfold observedGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨a, r, hm, hh⟩, hne⟩
  · right
    simp only [List.mem_singleton] at hm
    subst hm
    rcases hh with ⟨u, v, rfl, he⟩ | ⟨v, w, rfl, rfl, he⟩
    · simp only [edgeOf, newEdge]
      rw [SimpleGraph.edge_adj]
      refine ⟨?_, hne⟩
      rcases Sym2.eq_iff.1 he with h | h <;> tauto
    · simp only [edgeOf, newEdge]
      rw [SimpleGraph.edge_adj]
      refine ⟨?_, hne⟩
      rcases Sym2.eq_iff.1 he with h | h <;> tauto
def Bad {n : ℕ} (V : Finset (Fin n)) (x : Query n × Reply n) : Prop :=
  ∃ u w, newEdge x = some (u, w) ∧ w ∈ V
lemma acyc_snoc {n : ℕ} (pre : List (Query n × Reply n)) (x : Query n × Reply n)
    (hpre : (observedGraph pre).IsAcyclic) (hx : ¬ Bad (verts pre) x) :
    (observedGraph (pre ++ [x])).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.anti (obs_snoc pre x)
  unfold edgeOf
  rcases hne : newEdge x with _ | ⟨u, w⟩
  · simpa using hpre
  · simp only
    have hw : w ∉ verts pre := fun hw => hx ⟨u, w, hne, hw⟩
    by_cases huw : u = w
    · subst huw; simpa [SimpleGraph.edge_self_eq_bot] using hpre
    · apply SimpleGraph.IsAcyclic.sup_edge_of_not_reachable _ hpre
      intro hr
      obtain ⟨p⟩ := hr.symm
      cases p with
      | nil => exact huw rfl
      | cons h _ => exact hw (mem_verts_of_adj h)
lemma observedGraph_nil_acyclic {n : ℕ} :
    (observedGraph ([] : List (Query n × Reply n))).IsAcyclic := by
  apply SimpleGraph.IsAcyclic.anti _ SimpleGraph.isAcyclic_bot
  intro x y h
  unfold observedGraph at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨a, r, hmem, -⟩, -⟩ := h
  simp at hmem
lemma deg_top {n : ℕ} (v : Fin n) : deg (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  classical
  unfold deg
  calc _ = (Finset.univ.erase v).card := by
        congr 1; ext w; simp [SimpleGraph.top_adj, eq_comm]
    _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
lemma card_oriented_top {n : ℕ} : (orientedEdges (⊤ : SimpleGraph (Fin n))).card = n * (n - 1) := by
  classical
  rw [card_orientedEdges, card_edges_eq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
lemma prob_bad_le {n : ℕ} (hn : 2 ≤ n) (V : Finset (Fin n)) (a : Query n) :
    prob (oracle (⊤ : SimpleGraph (Fin n)) a) (fun r => Bad V (a, r)) ≤
      (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  have hn1 : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  cases a with
  | randomNeighbor v =>
    calc prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => Bad V (Query.randomNeighbor v, r))
        ≤ prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => r ∈ ⋃ w ∈ V, {Reply.neighbor w}) := by
          apply prob_mono_support
          intro r hr hb
          obtain ⟨u, w, hne, hw⟩ := hb
          have hs := oracle_support _ _ r hr
          cases r with
          | edge u' w' => exact absurd (hs.1 u' w' rfl).1 (by simp)
          | neighbor w' =>
            simp only [newEdge, Option.some.injEq, Prod.mk.injEq] at hne
            obtain ⟨-, rfl⟩ := hne
            simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
            exact ⟨w', hw, rfl⟩
          | noEdge => simp [newEdge] at hne
          | isolated => simp [newEdge] at hne
      _ ≤ ∑ w ∈ V, prob (oracle ⊤ (Query.randomNeighbor v)) (fun r => r ∈ ({Reply.neighbor w} : Set (Reply n))) :=
          MeasureTheory.measure_biUnion_finset_le V _
      _ ≤ ∑ _w ∈ V, ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_le_sum
          intro w _
          unfold prob
          simp only [Set.ofPred_mem_eq]
          rw [PMF.toOuterMeasure_apply_singleton, oracle_neighbor_apply, deg_top]
          split_ifs <;> simp
      _ = (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  | randomEdge =>
    have hpos : ((n * (n - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
      have : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      exact_mod_cast this
    calc prob (oracle ⊤ Query.randomEdge) (fun r => Bad V (Query.randomEdge, r))
        ≤ prob (oracle ⊤ Query.randomEdge)
            (fun r => r ∈ ⋃ w ∈ V, ⋃ u ∈ (Finset.univ : Finset (Fin n)), {Reply.edge u w}) := by
          apply prob_mono
          intro r hb
          obtain ⟨u, w, hne, hw⟩ := hb
          cases r with
          | edge u' w' =>
            simp only [newEdge, Option.some.injEq, Prod.mk.injEq] at hne
            obtain ⟨rfl, rfl⟩ := hne
            simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Finset.mem_univ,
              true_and]
            exact ⟨w', hw, u', rfl⟩
          | neighbor w' => simp [newEdge] at hne
          | noEdge => simp [newEdge] at hne
          | isolated => simp [newEdge] at hne
      _ ≤ ∑ w ∈ V, prob (oracle ⊤ Query.randomEdge)
            (fun r => r ∈ ⋃ u ∈ (Finset.univ : Finset (Fin n)), ({Reply.edge u w} : Set (Reply n))) :=
          MeasureTheory.measure_biUnion_finset_le V _
      _ ≤ ∑ _w ∈ V, ∑ _u ∈ (Finset.univ : Finset (Fin n)), ((n * (n - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          apply Finset.sum_le_sum
          intro w _
          calc _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), prob (oracle ⊤ Query.randomEdge)
                (fun r => r ∈ ({Reply.edge u w} : Set (Reply n))) :=
                MeasureTheory.measure_biUnion_finset_le _ _
            _ ≤ _ := by
                apply Finset.sum_le_sum
                intro u _
                unfold prob
                simp only [Set.ofPred_mem_eq]
                rw [PMF.toOuterMeasure_apply_singleton, oracle_edge_apply, card_oriented_top]
                split_ifs <;> simp
      _ = (V.card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul, div_eq_mul_inv, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (by exact_mod_cast (show n ≠ 0 by omega)))
              (Or.inl (ENNReal.natCast_ne_top n))]
          rw [← mul_assoc (n : ℝ≥0∞),
            ENNReal.mul_inv_cancel (by exact_mod_cast (show n ≠ 0 by omega))
              (ENNReal.natCast_ne_top n), one_mul]
theorem birthday {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (τ : QueryTree (Query n) (Reply n) d) :
    ∀ pre : List (Query n × Reply n), (observedGraph pre).IsAcyclic →
    prob (executeTree (oracle (⊤ : SimpleGraph (Fin n))) τ)
        (fun o => ¬ (observedGraph (pre ++ o.2)).IsAcyclic)
      ≤ ((d * (2 * pre.length + 2 * d) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  induction τ with
  | stop b =>
    intro pre hpre
    simp only [executeTree]
    rw [prob_pure]
    simp [hpre]
  | @ask q a next ih =>
    intro pre hpre
    simp only [executeTree]
    rw [prob_bind]
    simp only [prob_map]
    set K := oracle (⊤ : SimpleGraph (Fin n))
    set c : ℝ≥0∞ := ((q * (2 * (pre.length + 1) + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞)
    have hf : ∀ r, prob (executeTree K (next r))
        (fun x => ¬ (observedGraph (pre ++ (a, r) :: x.2)).IsAcyclic) ≤
          (if Bad (verts pre) (a, r) then 1 else 0) + c := by
      intro r
      by_cases hb : Bad (verts pre) (a, r)
      · simp only [hb, if_true]
        exact le_add_right (prob_le_one _ _)
      · simp only [hb, if_false, zero_add]
        have := ih r (pre ++ [(a, r)]) (acyc_snoc pre (a, r) hpre hb)
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton] at this
        exact this
    calc ∑' r, K a r * prob (executeTree K (next r))
          (fun x => ¬ (observedGraph (pre ++ (a, r) :: x.2)).IsAcyclic)
        ≤ ∑' r, K a r * ((if Bad (verts pre) (a, r) then 1 else 0) + c) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          gcongr
          exact hf r
      _ = ∑' r, K a r * (if Bad (verts pre) (a, r) then 1 else 0) + ∑' r, K a r * c := by
          rw [← ENNReal.tsum_add]
          congr 1; ext r; ring
      _ = prob (K a) (fun r => Bad (verts pre) (a, r)) + c := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          congr 1
      _ ≤ ((verts pre).card : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) + c := by
          gcongr; exact prob_bad_le hn _ a
      _ ≤ ((2 * pre.length : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) + c := by
          gcongr; exact_mod_cast card_verts pre
      _ ≤ (((q + 1) * (2 * pre.length + 2 * (q + 1)) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.div_add_div_same]
          gcongr
          rw [← Nat.cast_add]
          exact_mod_cast (by nlinarith)
lemma disc_not_acyclic {n : ℕ} (F : Finset Pattern) (hcyc : ∀ H ∈ F, ¬ H.graph.IsAcyclic)
    (G : SimpleGraph (Fin n)) (hd : Disc F G) : ¬ G.IsAcyclic := by
  rintro hac
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  exact hcyc H hH (hac.comap c.toHom c.injective)
lemma two_le_order (H : Pattern) (hH : EligiblePattern H) : 2 ≤ H.order := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := Finset.card_pos.1 hH.2
  have he' : e ∈ H.graph.edgeSet := by
    have : edges H.graph = H.graph.edgeFinset := by unfold edges; congr
    rw [this, SimpleGraph.mem_edgeFinset] at he
    exact he
  induction e using Sym2.ind with
  | _ a b =>
    have hab := H.graph.ne_of_adj he'
    apply hab
    ext
    have := a.isLt; have := b.isLt
    omega
theorem _root_.WeakGraphOracles.OneSided.W8.no_tree (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (hne : F.Nonempty)
    (hnt : ∀ T ∈ F, ¬ T.graph.IsTree) : ¬ GEN1Testable F := by
  classical
  intro hT
  obtain ⟨H, hH⟩ := hne
  have hHel := (hF H hH).1
  have hcyc : ∀ H' ∈ F, ¬ H'.graph.IsAcyclic := fun H' hH' hac =>
    hnt H' hH' ⟨(hF H' hH').1.1, hac⟩
  have hρ := two_le_order H hHel
  obtain ⟨q, hq⟩ := hT (1 / (2 * (H.order : ℝ))) (by positivity)
  set n := 3 * q ^ 2 + 2 * H.order + 2 with hn
  obtain ⟨A, hA⟩ := hq n
  have hfar := top_far F H hH hρ n (by omega)
  have h1 := (hA.2 ⊤ trivial).2 hfar
  have h2 := reject_le_disc F A (fun G' hG' => (hA.2 G' trivial).1 hG') ⊤
  have hn2 : 2 ≤ n := by omega
  have h3 : prob (run A ⊤) (fun out => Disc F (observedGraph out.2)) ≤
      ((q * (2 * 0 + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) := by
    unfold run executePolicy
    apply prob_bind_le
    intro τ _
    calc prob (executeTree (oracle ⊤) τ) (fun out => Disc F (observedGraph out.2))
        ≤ prob (executeTree (oracle ⊤) τ)
            (fun o => ¬ (observedGraph ([] ++ o.2)).IsAcyclic) := by
          apply prob_mono
          intro o ho
          simpa using disc_not_acyclic F hcyc _ ho
      _ ≤ _ := by
          have := birthday hn2 τ [] observedGraph_nil_acyclic
          simpa using this
  have hne_top : ((q * (2 * 0 + 2 * q) : ℕ) : ℝ≥0∞) / ((n - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    apply ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  have h4 := ENNReal.toReal_mono hne_top h3
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h4
  have hn1 : ((n - 1 : ℕ) : ℝ) = 3 * q ^ 2 + 2 * H.order + 1 := by
    rw [hn]; push_cast [show 3 * q ^ 2 + 2 * H.order + 2 - 1 = 3 * q ^ 2 + 2 * H.order + 1 by omega]
    ring
  rw [hn1] at h4
  have h5 : (2 : ℝ) / 3 ≤ ((q * (2 * 0 + 2 * q) : ℕ) : ℝ) / (3 * q ^ 2 + 2 * H.order + 1) :=
    h1.trans (h2.trans h4)
  rw [le_div_iff₀ (by positivity)] at h5
  push_cast at h5
  have : (0 : ℝ) ≤ H.order := by positivity
  nlinarith
end NoTree
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Tree
open scoped ENNReal
section Det
variable {n r : ℕ} (T : SimpleGraph (Fin r)) (ρ : Fin n → Fin r) (H : SimpleGraph (Fin n))
def Ful : ℕ → Fin n → Prop
  | 0, _ => True
  | j + 1, v => ∀ b, T.Adj (ρ v) b → ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful j w
lemma Ful_mono {H H' : SimpleGraph (Fin n)} (hHH : H ≤ H') :
    ∀ (j : ℕ) (v : Fin n), Ful T ρ H j v → Ful T ρ H' j v
  | 0, _, _ => trivial
  | j + 1, v, h => by
      intro b hb
      obtain ⟨w, hw, hρ, hf⟩ := h b hb
      exact ⟨w, hHH hw, hρ, Ful_mono hHH j w hf⟩
noncomputable def wit (j : ℕ) (v : Fin n) (b : Fin r) : Fin n := by
  classical
  exact if h : ∃ w, H.Adj v w ∧ ρ w = b ∧ Ful T ρ H j w then h.choose else v
lemma wit_spec (i : ℕ) (x : Fin n) (b : Fin r) (hx : Ful T ρ H (i + 1) x) (hb : T.Adj (ρ x) b) :
    H.Adj x (wit T ρ H i x b) ∧ ρ (wit T ρ H i x b) = b ∧ Ful T ρ H i (wit T ρ H i x b) := by
  classical
  have h : ∃ w, H.Adj x w ∧ ρ w = b ∧ Ful T ρ H i w := hx b hb
  unfold wit
  rw [dif_pos h]
  exact h.choose_spec
noncomputable def follow : (j : ℕ) → (v : Fin n) → {t a : Fin r} → T.Walk t a → Fin n
  | _, v, _, _, SimpleGraph.Walk.nil => v
  | j, v, _, _, SimpleGraph.Walk.cons (v := b) _ p => follow (j - 1) (wit T ρ H (j - 1) v b) p
lemma follow_spec : ∀ {t a : Fin r} (p : T.Walk t a) (j : ℕ) (v : Fin n), ρ v = t →
    p.length ≤ j → Ful T ρ H j v →
    ρ (follow T ρ H j v p) = a ∧ Ful T ρ H (j - p.length) (follow T ρ H j v p)
  | _, _, SimpleGraph.Walk.nil, j, v, hv, _, hf => by
      simp only [follow, SimpleGraph.Walk.length_nil, Nat.sub_zero]; exact ⟨hv, hf⟩
  | _, _, SimpleGraph.Walk.cons (v := b) hab p, j, v, hv, hl, hf => by
      simp only [SimpleGraph.Walk.length_cons] at hl
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hw := wit_spec T ρ H j' v b hf (hv ▸ hab)
      have := follow_spec p j' (wit T ρ H j' v b) hw.2.1 (by omega) hw.2.2
      simp only [follow, Nat.add_sub_cancel, SimpleGraph.Walk.length_cons]
      refine ⟨this.1, ?_⟩
      have e : j' + 1 - (p.length + 1) = j' - p.length := by omega
      rw [e]; exact this.2
lemma follow_concat : ∀ {t a : Fin r} (p : T.Walk t a) {b : Fin r} (h : T.Adj a b) (j : ℕ)
    (v : Fin n), follow T ρ H j v (p.concat h) =
      wit T ρ H (j - p.length - 1) (follow T ρ H j v p) b
  | _, _, SimpleGraph.Walk.nil, b, h, j, v => by
      simp [SimpleGraph.Walk.concat_nil, follow]
  | _, _, SimpleGraph.Walk.cons (v := c) hc p, b, h, j, v => by
      rw [SimpleGraph.Walk.concat_cons]
      simp only [follow, SimpleGraph.Walk.length_cons]
      rw [follow_concat p h]
      congr 1
      omega
lemma tree_path_edge (hT : T.IsTree) (t0 : Fin r) (P : ∀ a, T.Walk t0 a)
    (hP : ∀ a, (P a).IsPath) (a b : Fin r) (hab : T.Adj a b) :
    P b = (P a).concat hab ∨ P a = (P b).concat hab.symm := by
  classical
  have uniq : ∀ c (q : T.Walk t0 c), q.IsPath → q = P c := fun c q hq =>
    (hT.existsUnique_path t0 c).unique hq (hP c)
  by_cases hb : b ∈ (P a).support
  · by_cases ha : a ∈ (P b).support
    · exfalso
      have h1 : ((P a).takeUntil b hb) = P b := uniq b _ ((hP a).takeUntil hb)
      have h2 : ((P b).takeUntil a ha) = P a := uniq a _ ((hP b).takeUntil ha)
      have l1 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P a) hb hab.ne.symm
      have l2 := SimpleGraph.Walk.length_takeUntil_lt_length (p := P b) ha hab.ne
      rw [h1] at l1; rw [h2] at l2; omega
    · right; exact (uniq a _ ((hP b).concat ha hab.symm)).symm
  · left; exact (uniq b _ ((hP a).concat hb hab)).symm
theorem appearance_of_Ful (hT : T.IsTree) (j : ℕ) (hj : r ≤ j + 1) (u : Fin n)
    (hu : Ful T ρ H j u) : Nonempty (SimpleGraph.Copy T H) := by
  classical
  set t0 := ρ u
  have hex : ∀ a, ∃ q : T.Walk t0 a, q.IsPath := fun a => (hT.existsUnique_path t0 a).exists
  choose P hP using hex
  have hlen : ∀ a, (P a).length ≤ j := fun a => by
    have := (hP a).length_lt; simp at this; omega
  have hspec : ∀ a, ρ (follow T ρ H j u (P a)) = a ∧
      Ful T ρ H (j - (P a).length) (follow T ρ H j u (P a)) := fun a =>
    follow_spec T ρ H (P a) j u rfl (hlen a) hu
  let φ : Fin r → Fin n := fun a => follow T ρ H j u (P a)
  have hadj1 : ∀ a b (hab : T.Adj a b), P b = (P a).concat hab → H.Adj (φ a) (φ b) := by
    intro a b hab he
    have hlb : (P a).length + 1 ≤ j := by
      have := hlen b; rw [he, SimpleGraph.Walk.length_concat] at this; exact this
    have hφb : φ b = wit T ρ H (j - (P a).length - 1) (φ a) b := by
      show follow T ρ H j u (P b) = _
      rw [he, follow_concat]
    have hf := (hspec a).2
    have e : j - (P a).length = (j - (P a).length - 1) + 1 := by omega
    rw [e] at hf
    have := wit_spec T ρ H (j - (P a).length - 1) (φ a) b hf (by rw [(hspec a).1]; exact hab)
    rw [hφb]; exact this.1
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro a b hab
    rcases tree_path_edge T hT t0 P hP a b hab with h | h
    · exact hadj1 a b hab h
    · exact (hadj1 b a hab.symm h).symm
  · intro a b he
    exact (hspec a).1.symm.trans ((congrArg ρ he).trans (hspec b).1)
end Det
section Count
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
lemma copyUnion_adj (x y : Fin n) :
    (copyUnion C).Adj x y ↔ x ≠ y ∧ ∃ c ∈ C, s(x, y) ∈ copyEdges c := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_setOf_eq]
  tauto
lemma copyUnion_adj_of (c : Appearance T G) (hc : c ∈ C) (a b : Fin T.order)
    (hab : T.graph.Adj a b) : (copyUnion C).Adj (c a) (c b) := by
  rw [copyUnion_adj]
  refine ⟨fun h => hab.ne (c.injective h), c, hc, ?_⟩
  rw [mem_copyEdges]
  exact ⟨a, b, hab, rfl⟩
variable {C}
lemma copyUnion_adj_roles (ρ : Fin n → Fin T.order) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a)
    {v w : Fin n} (h : (copyUnion C).Adj v w) :
    ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) := by
  rw [copyUnion_adj] at h
  obtain ⟨_, c, hc, he⟩ := h
  rw [mem_copyEdges] at he
  obtain ⟨a, b, hab, he⟩ := he
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab⟩
  · subst h1 h2
    rw [hρ c hc, hρ c hc]
    exact ⟨c, hc, rfl, rfl, hab.symm⟩
lemma copy_eq_of_edge (hdis : EdgeDisjoint C) {c c' : Appearance T G} (hc : c ∈ C) (hc' : c' ∈ C)
    {a b a' b' : Fin T.order} (hab : T.graph.Adj a b) (hab' : T.graph.Adj a' b')
    (he : s(c a, c b) = s(c' a', c' b')) : c = c' := by
  by_contra hne
  have hd := hdis c hc c' hc' hne
  have h1 : s(c a, c b) ∈ copyEdges c := (mem_copyEdges c _).2 ⟨a, b, hab, rfl⟩
  have h2 : s(c a, c b) ∈ copyEdges c' := (mem_copyEdges c' _).2 ⟨a', b', hab', he⟩
  exact Finset.disjoint_left.1 hd h1 h2
open Classical in
lemma deg_le_role (hdis : EdgeDisjoint C) (ρ : Fin n → Fin T.order)
    (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk : (edges T.graph).card ≤ k) (v : Fin n)
    (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    deg (copyUnion C) v ≤
      k * (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b).card := by
  classical
  set Wb := (Finset.univ.filter fun w => (copyUnion C).Adj v w ∧ ρ w = b)
  set NT := (Finset.univ.filter fun b' => T.graph.Adj (ρ v) b')
  have hNT : NT.card ≤ k := by
    refine le_trans ?_ hk
    unfold edges
    refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
    · intro b' hb'
      simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hb'
    · intro x _ y _ hxy
      simp only at hxy
      rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
  have hcw : ∀ w, (copyUnion C).Adj v w →
      ∃ c ∈ C, v = c (ρ v) ∧ w = c (ρ w) ∧ T.graph.Adj (ρ v) (ρ w) :=
    fun w h => copyUnion_adj_roles ρ hρ h
  let f : Fin n → Fin n × Fin T.order := fun w =>
    if h : (copyUnion C).Adj v w then ((hcw w h).choose b, ρ w) else (v, ρ v)
  have hf : ∀ w (h : (copyUnion C).Adj v w), f w = ((hcw w h).choose b, ρ w) :=
    fun w h => dif_pos h
  have key : deg (copyUnion C) v ≤ (Wb ×ˢ NT).card := by
    unfold deg
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
      obtain ⟨hC, hv, _, hwa⟩ := (hcw w hw).choose_spec
      rw [hf w hw]
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Wb, NT, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨⟨?_, hρ _ hC b⟩, hwa⟩
      have := copyUnion_adj_of C _ hC (ρ v) b hb
      rwa [← hv] at this
    · intro w hw w' hw' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
      rw [hf w hw, hf w' hw'] at he
      obtain ⟨hC, hv, hww, _⟩ := (hcw w hw).choose_spec
      obtain ⟨hC', hv', hww', _⟩ := (hcw w' hw').choose_spec
      simp only [Prod.mk.injEq] at he
      have hc : (hcw w hw).choose = (hcw w' hw').choose := by
        refine copy_eq_of_edge hdis hC hC' hb hb ?_
        rw [← hv, ← hv', he.1]
      rw [hww, hww', hc, he.2]
  rw [Finset.card_product] at key
  calc deg (copyUnion C) v ≤ Wb.card * NT.card := key
    _ ≤ Wb.card * k := Nat.mul_le_mul_left _ hNT
    _ = k * Wb.card := Nat.mul_comm _ _
end Count
lemma two_thirds_of (P : ℝ≥0∞) (h : 1 - P ≤ 1/3) (hP : P ≤ 1) : 2/3 ≤ P := by
  have h1 : (1:ℝ≥0∞) ≤ 1/3 + P := tsub_le_iff_right.mp h
  have hP' : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) hP']
  have := (ENNReal.toReal_le_toReal (by norm_num) (by simp [hP'])).2 h1
  rw [ENNReal.toReal_add (by norm_num) hP'] at this
  norm_num at this ⊢
  linarith
lemma one_sub_eq_ofReal (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ≥0∞) - (k:ℝ≥0∞)⁻¹ * 2⁻¹ = ENNReal.ofReal (1 - 1/(2*k)) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num)]
  simp [ENNReal.mul_inv, mul_comm]
lemma real_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := 1 - 1/(2*k) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]; have : 1/(2*(k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hx1 : x ≤ 1 := by rw [hx]; have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
                         linarith
  have hy : (2:ℝ) ≤ (1 + 1/(2*k)) ^ (2 * k) := by
    have := one_add_mul_le_pow (a := 1/(2*(k:ℝ))) (by
      have : 0 ≤ 1/(2*(k:ℝ)) := by positivity
      linarith) (2 * k)
    have e : ((2 * k : ℕ) : ℝ) * (1 / (2 * k)) = 1 := by push_cast; field_simp
    linarith
  have hxy : x * (1 + 1/(2*k)) ≤ 1 := by
    rw [hx]; ring_nf; have : 0 ≤ ((k:ℝ)⁻¹)^2 := by positivity
    nlinarith
  have h2k : x ^ (2 * k) ≤ 1/2 := by
    have hp : x ^ (2 * k) * (1 + 1/(2*k)) ^ (2 * k) ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) hxy
    have hpos : (0:ℝ) < (1 + 1/(2*k)) ^ (2 * k) := by positivity
    have : x ^ (2 * k) * 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hy (by positivity)) hp
    linarith
  have hpow : x ^ (2 * k * (k + 2)) ≤ (1/2) ^ (k + 2) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2k _
  have hk2 : (k:ℝ) ≤ 2 ^ k := by
    have := (Nat.lt_two_pow_self (n := k)).le
    exact_mod_cast this
  calc (k:ℝ) * x ^ (2 * k * (k + 2)) ≤ k * (1/2) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (k / 2 ^ k) / 4 := by rw [pow_add, div_pow, div_pow, one_pow, one_pow]; ring
    _ ≤ 1 / 4 := by
        have : (k:ℝ) / 2 ^ k ≤ 1 := by rw [div_le_one (by positivity)]; exact hk2
        linarith
    _ ≤ 1/3 := by norm_num
lemma ennreal_bound (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * (1 - (k:ℝ≥0∞)⁻¹ * 2⁻¹) ^ (2 * k * (k + 2)) ≤ 1/3 := by
  rw [one_sub_eq_ofReal k hk, ← ENNReal.ofReal_pow (by
    have : 1/(2*(k:ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  calc ENNReal.ofReal ((k:ℝ) * (1 - 1/(2*k)) ^ (2 * k * (k + 2))) ≤ ENNReal.ofReal (1/3) :=
        ENNReal.ofReal_le_ofReal (real_bound k hk)
    _ = 1/3 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
lemma prob_exists_finset_le {X ι : Type} (μ : PMF X) (s : Finset ι) (P : ι → X → Prop) :
    prob μ (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob μ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty, nonpos_iff_eq_zero]
      unfold prob; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      calc prob μ (fun x => ∃ i ∈ insert a s, P i x)
          ≤ prob μ (fun x => P a x ∨ ∃ i ∈ s, P i x) := by
            apply prob_mono; intro x ⟨i, hi, hp⟩
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact Or.inl hp
            · exact Or.inr ⟨i, hi, hp⟩
        _ ≤ prob μ (P a) + prob μ (fun x => ∃ i ∈ s, P i x) := prob_or_le _ _ _
        _ ≤ _ := add_le_add le_rfl ih
lemma prob_true {X : Type} (μ : PMF X) : prob μ (fun _ => True) = 1 := by
  unfold prob
  exact (μ.toOuterMeasure_apply_eq_one_iff _).2 (fun x _ => trivial)
section Prog
variable {n : ℕ}
def round (ex : Fin n → Prog (Query n) (Reply n) Unit) (v : Fin n) :
    Prog (Query n) (Reply n) Unit :=
  Prog.ask (Query.randomNeighbor v) fun r =>
    match r with
    | Reply.neighbor w => ex w
    | _ => Prog.ret ()
def explore (s : ℕ) : ℕ → Fin n → Prog (Query n) (Reply n) Unit
  | 0, _ => Prog.ret ()
  | j + 1, v => Prog.rep (round (explore s j) v) s
def B (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => s * (B s j + 1)
lemma explore_bounded (s : ℕ) : ∀ (j : ℕ) (v : Fin n), (explore s j v).Bounded (B s j)
  | 0, _ => Prog.Bounded.ret _ _
  | j + 1, v => by
      show (Prog.rep (round (explore s j) v) s).Bounded (s * (B s j + 1))
      refine Prog.Bounded.rep ?_ s
      refine Prog.Bounded.ask _ _ _ fun r => ?_
      cases r with
      | neighbor w => exact explore_bounded s j w
      | _ => exact Prog.Bounded.ret _ _
def prog (s depth : ℕ) (n : ℕ) : Prog (Query n) (Reply n) Unit :=
  Prog.ask Query.randomEdge fun r =>
    match r with
    | Reply.edge u _ => explore s depth u
    | _ => Prog.ret ()
lemma prog_bounded (s depth n : ℕ) : (prog s depth n).Bounded (B s depth + 1) := by
  refine Prog.Bounded.ask _ _ _ fun r => ?_
  cases r with
  | edge u w => exact explore_bounded s depth u
  | _ => exact Prog.Bounded.ret _ _
end Prog
lemma observedEdges_sub_cons {n : ℕ} (x : Query n × Reply n) (t : List (Query n × Reply n)) :
    observedEdges t ⊆ observedEdges (x :: t) := by
  intro e ⟨a, r, hmem, h⟩
  exact ⟨a, r, List.mem_cons_of_mem _ hmem, h⟩
lemma observed_nbr_adj {n : ℕ} (v w : Fin n) (hvw : v ≠ w) (t : List (Query n × Reply n)) :
    (observedGraph ((Query.randomNeighbor v, Reply.neighbor w) :: t)).Adj v w := by
  unfold observedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨Query.randomNeighbor v, Reply.neighbor w, List.mem_cons_self, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩, hvw⟩
section Analysis
variable {n : ℕ} {T : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance T G))
  (ρ : Fin n → Fin T.order)
def Eb (j : ℕ) (v : Fin n) (b : Fin T.order) (t : List (Query n × Reply n)) : Prop :=
  ∃ w, (observedGraph t).Adj v w ∧ ρ w = b ∧ Ful T.graph ρ (observedGraph t) j w
lemma Eb_mono (j : ℕ) (v : Fin n) (b : Fin T.order) : Prog.MonoEvent (Eb ρ j v b) := by
  intro t₁ t₂ h
  have hle1 : observedGraph t₁ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_left)
  have hle2 : observedGraph t₂ ≤ observedGraph (t₁ ++ t₂) :=
    observedGraph_mono (by rw [observedEdges_append]; exact Set.subset_union_right)
  rcases h with ⟨w, h1, h2, h3⟩ | ⟨w, h1, h2, h3⟩
  · exact ⟨w, hle1 h1, h2, Ful_mono _ _ hle1 j w h3⟩
  · exact ⟨w, hle2 h1, h2, Ful_mono _ _ hle2 j w h3⟩
variable {C ρ}
lemma deg_pos_of_adj {H : SimpleGraph (Fin n)} {v w : Fin n} (h : H.Adj v w) : 0 < deg H v := by
  classical
  unfold deg
  exact Finset.card_pos.2 ⟨w, by simp [h]⟩
lemma round_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : (edges T.graph).card ≤ k) (s j : ℕ)
    (IH : ∀ w, 0 < deg (copyUnion C) w →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore s j w))
        (fun o => Ful T.graph ρ (observedGraph o.2) j w))
    (v : Fin n) (hv : 0 < deg (copyUnion C) v) (b : Fin T.order) (hb : T.graph.Adj (ρ v) b) :
    (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ prob (Prog.run (oracle (copyUnion C)) (round (explore s j) v))
      (fun o => Eb ρ j v b o.2) := by
  classical
  set G' := copyUnion C
  set Wb := (Finset.univ.filter fun w => G'.Adj v w ∧ ρ w = b)
  have hcount : deg G' v ≤ k * Wb.card := deg_le_role hdis ρ hρ k hk v b hb
  have hWb : 0 < Wb.card := by
    by_contra h0; push Not at h0; simp at h0; rw [h0] at hcount; simp at hcount; omega
  unfold round
  rw [Prog.run_ask, prob_bind]
  have hterm : ∀ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) ≤
      oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := by
    intro w hw
    simp only [Wb, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [oracle_neighbor_apply, if_pos hw.1, prob_map]
    gcongr
    refine le_trans (IH w (deg_pos_of_adj hw.1.symm)) (prob_mono _ fun o ho => ?_)
    refine ⟨w, observed_nbr_adj v w hw.1.ne _, hw.2, ?_⟩
    exact Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) j w ho
  calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ Wb.card * ((deg G' v : ℝ≥0∞)⁻¹ * (2/3)) := by
        have h1 : (k:ℝ≥0∞)⁻¹ ≤ Wb.card * (deg G' v : ℝ≥0∞)⁻¹ := by
          rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp; omega) (by simp)]
          calc (k:ℝ≥0∞)⁻¹ * deg G' v ≤ (k:ℝ≥0∞)⁻¹ * (k * Wb.card) := by
                gcongr; exact_mod_cast hcount
            _ = Wb.card := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp; omega) (by simp), one_mul]
        have h2 : (2:ℝ≥0∞)⁻¹ ≤ 2/3 := by
          rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
          rw [← ENNReal.toReal_le_toReal (by simp) (by simp [ENNReal.mul_eq_top, ENNReal.div_eq_top])]
          rw [ENNReal.toReal_mul]; norm_num
        calc (k:ℝ≥0∞)⁻¹ * 2⁻¹ ≤ (Wb.card * (deg G' v : ℝ≥0∞)⁻¹) * (2/3) := by gcongr
          _ = _ := by ring
    _ = ∑ w ∈ Wb, (deg G' v : ℝ≥0∞)⁻¹ * (2/3) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Wb, oracle G' (Query.randomNeighbor v) (Reply.neighbor w) *
        prob ((Prog.run (oracle G') (explore s j w)).map
          fun o => (o.1, (Query.randomNeighbor v, Reply.neighbor w) :: o.2))
          (fun o => Eb ρ j v b o.2) := Finset.sum_le_sum hterm
    _ = ∑ r ∈ Wb.map ⟨Reply.neighbor, fun a b h => by cases h; rfl⟩,
          oracle G' (Query.randomNeighbor v) r *
          prob ((Prog.run (oracle G') (match r with
              | Reply.neighbor w => explore s j w
              | _ => Prog.ret ())).map
            fun o => (o.1, (Query.randomNeighbor v, r) :: o.2)) (fun o => Eb ρ j v b o.2) := by
        rw [Finset.sum_map]; rfl
    _ ≤ _ := ENNReal.sum_le_tsum _
lemma explore_bound (hdis : EdgeDisjoint C) (hρ : ∀ c ∈ C, ∀ a, ρ (c a) = a) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : (edges T.graph).card ≤ k) :
    ∀ (j : ℕ) (v : Fin n), 0 < deg (copyUnion C) v →
      2/3 ≤ prob (Prog.run (oracle (copyUnion C)) (explore (2 * k * (k + 2)) j v))
        (fun o => Ful T.graph ρ (observedGraph o.2) j v)
  | 0, v, _ => by
      simp only [Ful]
      rw [prob_true]
      rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (by simp)]; norm_num
  | j + 1, v, hv => by
      classical
      set s := 2 * k * (k + 2)
      set G' := copyUnion C
      have IH := explore_bound hdis hρ k hk1 hk j
      set NT := (Finset.univ.filter fun b => T.graph.Adj (ρ v) b)
      have hNT : NT.card ≤ k := by
        refine le_trans ?_ hk
        unfold edges
        refine Finset.card_le_card_of_injOn (fun b' => s(ρ v, b')) ?_ ?_
        · intro b' hb'
          simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb'
          simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hb'
        · intro x _ y _ hxy
          simp only at hxy
          rcases Sym2.eq_iff.1 hxy with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h
          · rw [← h1, h2]
      set c : ℝ≥0∞ := (k:ℝ≥0∞)⁻¹ * 2⁻¹
      have hrep : ∀ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Eb ρ j v b o.2) ≤ (1 - c) ^ s := by
        intro b hb
        simp only [NT, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hr := round_bound hdis hρ k hk1 hk s j IH v hv b hb
        have := Prog.prob_rep (oracle G') (Eb ρ j v b) (Eb_mono ρ j v b)
          (round (explore s j) v) c hr s
        show prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s)) _ ≤ _
        rw [prob_not]
        have hle : (1 - c) ^ s ≤ 1 := pow_le_one₀ bot_le tsub_le_self
        calc 1 - prob (Prog.run (oracle G') (Prog.rep (round (explore s j) v) s))
              (fun o => Eb ρ j v b o.2) ≤ 1 - (1 - (1 - c) ^ s) := tsub_le_tsub_left this _
          _ = (1 - c) ^ s := ENNReal.sub_sub_cancel ENNReal.one_ne_top hle
      have hfail : prob (Prog.run (oracle G') (explore s (j + 1) v))
          (fun o => ¬ Ful T.graph ρ (observedGraph o.2) (j + 1) v) ≤ 1/3 := by
        calc _ ≤ prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ∃ b ∈ NT, ¬ Eb ρ j v b o.2) := by
              apply prob_mono; intro o ho
              simp only [Ful, not_forall] at ho
              obtain ⟨b, hb, hno⟩ := ho
              exact ⟨b, by simp [NT, hb], hno⟩
          _ ≤ ∑ b ∈ NT, prob (Prog.run (oracle G') (explore s (j + 1) v))
              (fun o => ¬ Eb ρ j v b o.2) := prob_exists_finset_le _ _ _
          _ ≤ ∑ b ∈ NT, (1 - c) ^ s := Finset.sum_le_sum hrep
          _ = NT.card * (1 - c) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ k * (1 - c) ^ s := by gcongr
          _ ≤ 1/3 := ennreal_bound k hk1
      rw [prob_not] at hfail
      exact two_thirds_of _ hfail (prob_le_one _ _)
end Analysis
theorem _root_.WeakGraphOracles.OneSided.W8.tree_discovery (k : ℕ) (hk : 1 ≤ k) :
    ∃ (p : ∀ n, Prog (Query n) (Reply n) Unit) (d : ℕ), (∀ n, (p n).Bounded d) ∧
      ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (p n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))) := by
  refine ⟨fun n => prog (2 * k * (k + 2)) k n, B (2 * k * (k + 2)) k + 1,
    fun n => prog_bounded _ _ _, ?_⟩
  intro n T hT hTk G C hC hdis hrp
  obtain ⟨ρ, hρ⟩ := hrp
  obtain ⟨c0, hc0⟩ := hC
  have hord : (edges T.graph).card + 1 = T.order := by
    classical
    unfold edges
    have := hT.card_edgeFinset
    simpa using this
  by_cases he : (edges T.graph).card = 0
  · have hall : ∀ o : Unit × List (Query n × Reply n),
        Nonempty (Appearance T (observedGraph o.2)) := by
      intro o
      refine ⟨⟨⟨fun a => c0 a, fun {a b} hab => ?_⟩, c0.injective⟩⟩
      exfalso
      have hm : s(a, b) ∈ edges T.graph := by
        classical
        unfold edges
        simp [hab]
      rw [Finset.card_eq_zero.1 he] at hm
      simp at hm
    calc (2 : ℝ≥0∞) / 3 ≤ 1 := by
          rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num
      _ = prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) (fun _ => True) :=
          (prob_true _).symm
      _ ≤ _ := prob_mono _ fun o _ => hall o
  · 
    have hedge : ∃ a b, T.graph.Adj a b := by
      classical
      obtain ⟨e, he'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero he)
      unfold edges at he'
      induction e using Sym2.ind with
      | h a b => exact ⟨a, b, by simpa using he'⟩
    obtain ⟨a0, b0, hab0⟩ := hedge
    have hG'adj := copyUnion_adj_of C c0 hc0 a0 b0 hab0
    show (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (prog (2 * k * (k + 2)) k n)) _
    unfold prog
    rw [Prog.run_ask]
    apply prob_bind_ge
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := oracle_support _ _ r hr
    cases r with
    | edge u w =>
        have hadj := (h1 u w rfl).2
        rw [prob_map]
        refine le_trans (explore_bound hdis hρ k hk hTk k u (deg_pos_of_adj hadj))
          (prob_mono _ fun o ho => ?_)
        exact appearance_of_Ful T.graph ρ _ hT k (by omega) u
          (Ful_mono _ _ (observedGraph_mono (observedEdges_sub_cons _ _)) k u ho)
    | noEdge =>
        exfalso
        have := (h4 rfl).2
        rw [this] at hG'adj
        exact hG'adj
    | isolated =>
        obtain ⟨v, hv, _⟩ := h3 rfl
        cases hv
    | neighbor w =>
        obtain ⟨v, hv, _⟩ := h2 w rfl
        cases hv
end Tree
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Case2
open scoped ENNReal
open Classical
section Avg
variable {L W : Type} [Fintype L] [Fintype W] [DecidableEq L] [DecidableEq W]
def Ext (π : L → Option W) : Finset (L ≃ W) :=
  Finset.univ.filter fun β => ∀ ℓ x, π ℓ = some x → β ℓ = x
noncomputable def avg (π : L → Option W) (f : (L ≃ W) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ β ∈ Ext π, f β) / (Ext π).card
lemma mem_Ext (π : L → Option W) (β : L ≃ W) : β ∈ Ext π ↔ ∀ ℓ x, π ℓ = some x → β ℓ = x := by
  simp [Ext]
def unusedW (π : L → Option W) : Finset W := Finset.univ.filter fun x => ∀ ℓ, π ℓ ≠ some x
def unusedL (π : L → Option W) : Finset L := Finset.univ.filter fun ℓ => π ℓ = none
lemma avg_partition {ι : Type} [DecidableEq ι] (S : Finset (L ≃ W)) (J : Finset ι)
    (φ : (L ≃ W) → ι) (hφ : ∀ β ∈ S, φ β ∈ J) (N : ℕ)
    (hN : ∀ i ∈ J, (S.filter fun β => φ β = i).card = N) (f : (L ≃ W) → ℝ≥0∞) :
    (∑ β ∈ S, f β) / S.card =
      ∑ i ∈ J, ((J.card : ℝ≥0∞))⁻¹ * ((∑ β ∈ S.filter (fun β => φ β = i), f β) / N) := by
  have hcard : S.card = J.card * N := by
    rw [Finset.card_eq_sum_card_fiberwise hφ, Finset.sum_congr rfl hN, Finset.sum_const,
      smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to hφ f, hcard, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring
lemma Ext_update (π : L → Option W) (ℓ : L) (hℓ : π ℓ = none) (x : W) :
    Ext (Function.update π ℓ (some x)) = (Ext π).filter fun β => β ℓ = x := by
  ext β
  simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun ℓ' y hy => ?_, h ℓ x (by simp)⟩
    by_cases hl : ℓ' = ℓ
    · subst hl; simp [hℓ] at hy
    · exact h ℓ' y (by rw [Function.update_of_ne hl]; exact hy)
  · rintro ⟨h1, h2⟩ ℓ' y hy
    by_cases hl : ℓ' = ℓ
    · subst hl; simp at hy; rw [← hy]; exact h2
    · rw [Function.update_of_ne hl] at hy; exact h1 ℓ' y hy
lemma avg_fresh (π : L → Option W) (ℓ : L) (hℓ : π ℓ = none) (f : (L ≃ W) → ℝ≥0∞) :
    avg π f = ∑ x ∈ unusedW π,
      (((unusedW π).card : ℝ≥0∞))⁻¹ * avg (Function.update π ℓ (some x)) f := by
  classical
  have hφ : ∀ β ∈ Ext π, β ℓ ∈ unusedW π := by
    intro β hβ
    simp only [unusedW, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ℓ' h'
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    have := hβ ℓ' _ h'
    have hl : ℓ' = ℓ := β.injective this
    subst hl; simp [hℓ] at h'
  by_cases hU : (unusedW π).Nonempty
  · obtain ⟨x0, hx0⟩ := hU
    have hN : ∀ x ∈ unusedW π, ((Ext π).filter fun β => β ℓ = x).card =
        ((Ext π).filter fun β => β ℓ = x0).card := by
      intro x hx
      simp only [unusedW, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx0
      refine Finset.card_nbij' (fun β => β.trans (Equiv.swap x x0))
        (fun β => β.trans (Equiv.swap x x0)) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_coe, Finset.mem_filter, mem_Ext] at hβ ⊢
        refine ⟨fun ℓ' y hy => ?_, ?_⟩
        · rw [Equiv.trans_apply, hβ.1 ℓ' y hy, Equiv.swap_apply_of_ne_of_ne]
          · rintro rfl; exact hx ℓ' hy
          · rintro rfl; exact hx0 ℓ' hy
        · rw [Equiv.trans_apply, hβ.2, Equiv.swap_apply_left]
      · intro β hβ
        rw [Finset.mem_coe, Finset.mem_filter, mem_Ext] at hβ ⊢
        refine ⟨fun ℓ' y hy => ?_, ?_⟩
        · rw [Equiv.trans_apply, hβ.1 ℓ' y hy, Equiv.swap_apply_of_ne_of_ne]
          · rintro rfl; exact hx ℓ' hy
          · rintro rfl; exact hx0 ℓ' hy
        · rw [Equiv.trans_apply, hβ.2, Equiv.swap_apply_right]
      · intro β _
        ext a; simp [Equiv.swap_apply_self]
      · intro β _
        ext a; simp [Equiv.swap_apply_self]
    unfold avg
    rw [avg_partition (Ext π) (unusedW π) (fun β => β ℓ) hφ _ hN f]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Ext_update π ℓ hℓ x, hN x hx]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    have : Ext π = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro β hβ
      have := hφ β hβ
      rw [hU] at this; simp at this
    simp [avg, this, hU]
lemma Ext_update_symm (π : L → Option W) (ℓ' : L) (hℓ : π ℓ' = none) (y : W) :
    Ext (Function.update π ℓ' (some y)) = (Ext π).filter fun β => β.symm y = ℓ' := by
  rw [Ext_update π ℓ' hℓ y]
  ext β
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; simp⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; simp⟩
lemma avg_reply (π : L → Option W) (y : W) (hy : ∀ ℓ, π ℓ ≠ some y)
    (g : (L ≃ W) → L → ℝ≥0∞) :
    avg π (fun β => g β (β.symm y)) = ∑ ℓ' ∈ unusedL π,
      (((unusedL π).card : ℝ≥0∞))⁻¹ * avg (Function.update π ℓ' (some y)) (fun β => g β ℓ') := by
  classical
  have hφ : ∀ β ∈ Ext π, β.symm y ∈ unusedL π := by
    intro β hβ
    simp only [unusedL, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Ext, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    rcases h : π (β.symm y) with _ | z
    · rfl
    · have := hβ _ _ h
      simp at this
      rw [← this] at h
      exact absurd h (hy _)
  by_cases hU : (unusedL π).Nonempty
  · obtain ⟨l0, hl0⟩ := hU
    have hN : ∀ l ∈ unusedL π, ((Ext π).filter fun β => β.symm y = l).card =
        ((Ext π).filter fun β => β.symm y = l0).card := by
      intro l hl
      simp only [unusedL, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl0
      refine Finset.card_nbij' (fun β => (Equiv.swap l l0).trans β)
        (fun β => (Equiv.swap l l0).trans β) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_coe, Finset.mem_filter, mem_Ext] at hβ ⊢
        refine ⟨fun ℓ z hz => ?_, ?_⟩
        · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, hβ.1 ℓ z hz]
          · rintro rfl; simp [hl] at hz
          · rintro rfl; simp [hl0] at hz
        · rw [Equiv.symm_trans_apply, hβ.2, Equiv.symm_swap, Equiv.swap_apply_left]
      · intro β hβ
        rw [Finset.mem_coe, Finset.mem_filter, mem_Ext] at hβ ⊢
        refine ⟨fun ℓ z hz => ?_, ?_⟩
        · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, hβ.1 ℓ z hz]
          · rintro rfl; simp [hl] at hz
          · rintro rfl; simp [hl0] at hz
        · rw [Equiv.symm_trans_apply, hβ.2, Equiv.symm_swap, Equiv.swap_apply_right]
      · intro β _
        ext a; simp [Equiv.swap_apply_self]
      · intro β _
        ext a; simp [Equiv.swap_apply_self]
    unfold avg
    rw [avg_partition (Ext π) (unusedL π) (fun β => β.symm y) hφ _ hN]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : π l = none := by
      simpa [unusedL] using hl
    rw [Ext_update_symm π l hl' y, hN l hl]
    congr 2
    refine Finset.sum_congr rfl fun β hβ => ?_
    simp only [Finset.mem_filter] at hβ
    rw [hβ.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    have : Ext π = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro β hβ
      have := hφ β hβ
      rw [hU] at this; simp at this
    simp [avg, this, hU]
lemma avg_const_le (π : L → Option W) (c : ℝ≥0∞) : avg π (fun _ => c) ≤ c := by
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases h : (Ext π).card = 0
  · simp [h]
  · rw [mul_comm, mul_div_assoc]
    rw [ENNReal.div_self (by exact_mod_cast h) (ENNReal.natCast_ne_top _), mul_one]
lemma avg_mono (π : L → Option W) {f g : (L ≃ W) → ℝ≥0∞}
    (h : ∀ β ∈ Ext π, f β ≤ g β) : avg π f ≤ avg π g := by
  unfold avg
  gcongr with β hβ
  exact h β hβ
lemma avg_add (π : L → Option W) (f g : (L ≃ W) → ℝ≥0∞) :
    avg π (fun β => f β + g β) = avg π f + avg π g := by
  unfold avg
  rw [Finset.sum_add_distrib, ENNReal.add_div]
lemma avg_sum {ι : Type} (s : Finset ι) (π : L → Option W) (f : ι → (L ≃ W) → ℝ≥0∞) :
    avg π (fun β => ∑ i ∈ s, f i β) = ∑ i ∈ s, avg π (f i) := by
  unfold avg
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]; simp only [div_eq_mul_inv]
lemma avg_mul_left (π : L → Option W) (c : ℝ≥0∞) (f : (L ≃ W) → ℝ≥0∞) :
    avg π (fun β => c * f β) = c * avg π f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]
lemma avg_congr (π : L → Option W) {f g : (L ≃ W) → ℝ≥0∞}
    (h : ∀ β ∈ Ext π, f β = g β) : avg π f = avg π g := by
  unfold avg
  rw [Finset.sum_congr rfl h]
lemma card_unusedW (π : L → Option W) :
    Fintype.card W - (Finset.univ.filter fun ℓ => π ℓ ≠ none).card ≤ (unusedW π).card := by
  classical
  set U := (Finset.univ.filter fun ℓ => π ℓ ≠ none).biUnion (fun ℓ => (π ℓ).toFinset) with hU
  have h1 : unusedW π = Finset.univ \ U := by
    ext x
    simp only [unusedW, hU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def, not_exists, not_and]
    constructor
    · intro h ℓ _ e; exact h ℓ e
    · intro h ℓ e; exact h ℓ (by rw [e]; simp) e
  have h2 : U.card ≤ (Finset.univ.filter fun ℓ => π ℓ ≠ none).card := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [Finset.card_eq_sum_ones (Finset.univ.filter fun ℓ => π ℓ ≠ none)]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    cases π ℓ <;> simp
  rw [h1, Finset.card_univ_sdiff]; omega
lemma tsum_finset_comm {X ι : Type} (s : Finset ι) (f : X → ι → ℝ≥0∞) :
    ∑' x, ∑ i ∈ s, f x i = ∑ i ∈ s, ∑' x, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]
lemma tsum_avg {X : Type} (μ : X → ℝ≥0∞) (π : L → Option W) (T : X → (L ≃ W) → ℝ≥0∞) :
    ∑' x, μ x * avg π (T x) = avg π (fun β => ∑' x, μ x * T x β) := by
  unfold avg
  simp only [div_eq_mul_inv]
  rw [← tsum_finset_comm]
  simp only [← mul_assoc, Finset.mul_sum]
  rw [ENNReal.tsum_mul_right]
lemma avg_const_eq (π : L → Option W) (hne : (Ext π).Nonempty) (c : ℝ≥0∞) :
    avg π (fun _ => c) = c := by
  unfold avg
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc,
    ENNReal.div_self (by exact_mod_cast (Finset.card_pos.2 hne).ne') (ENNReal.natCast_ne_top _),
    mul_one]
end Avg
section OracleSums
variable {n : ℕ}
lemma oracle_rn_zero_of_not_nbr (G0 : SimpleGraph (Fin n)) (v : Fin n) (hv : ∃ w, G0.Adj v w)
    (r : Reply n) (hr : ∀ w, r ≠ Reply.neighbor w) : oracle G0 (Query.randomNeighbor v) r = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hs
  have h := oracle_support G0 _ r hs
  rcases r with _ | _ | w | ⟨a, b⟩
  · have := (h.2.2.2 rfl).1; cases this
  · obtain ⟨v', hv', hn⟩ := h.2.2.1 rfl
    cases hv'
    obtain ⟨w, hw⟩ := hv
    exact hn w hw
  · exact hr w rfl
  · have := (h.1 a b rfl).1; cases this
lemma tsum_oracle_rn (G0 : SimpleGraph (Fin n)) (v : Fin n) (hv : ∃ w, G0.Adj v w)
    (h : Reply n → ℝ≥0∞) :
    ∑' r, oracle G0 (Query.randomNeighbor v) r * h r =
      ∑ w, if G0.Adj v w then ((deg G0 v : ℝ≥0∞))⁻¹ * h (Reply.neighbor w) else 0 := by
  classical
  have hinj : Function.Injective (Reply.neighbor : Fin n → Reply n) := by
    intro a b hab; cases hab; rfl
  rw [← hinj.tsum_eq, tsum_fintype]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [oracle_neighbor_apply]
    split_ifs <;> simp
  · intro r hr
    by_contra hc
    apply hr
    have : oracle G0 (Query.randomNeighbor v) r = 0 :=
      oracle_rn_zero_of_not_nbr G0 v hv r (fun w hw => hc ⟨w, hw.symm⟩)
    simp [this]
lemma tsum_oracle_rn_iso (G0 : SimpleGraph (Fin n)) (v : Fin n) (hv : ∀ w, ¬ G0.Adj v w)
    (h : Reply n → ℝ≥0∞) :
    ∑' r, oracle G0 (Query.randomNeighbor v) r * h r = h Reply.isolated := by
  classical
  have hdeg : deg G0 v = 0 := by
    unfold deg; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, hv]
  have h1 : oracle G0 (Query.randomNeighbor v) Reply.isolated = 1 := by
    rw [oracle_isolated_apply, if_pos hdeg]
  rw [tsum_eq_single Reply.isolated, h1, one_mul]
  intro r hr
  have hs : (oracle G0 (Query.randomNeighbor v)).support = {Reply.isolated} :=
    (PMF.apply_eq_one_iff _ _).1 h1
  have : oracle G0 (Query.randomNeighbor v) r = 0 := by
    rw [PMF.apply_eq_zero_iff, hs]; simpa using hr
  simp [this]
lemma tsum_oracle_re (G0 : SimpleGraph (Fin n)) (hG : ∃ a b, G0.Adj a b)
    (h : Reply n → ℝ≥0∞) :
    ∑' r, oracle G0 Query.randomEdge r * h r =
      ∑ e : Fin n × Fin n, if G0.Adj e.1 e.2 then
        (((orientedEdges G0).card : ℝ≥0∞))⁻¹ * h (Reply.edge e.1 e.2) else 0 := by
  classical
  have hinj : Function.Injective (fun e : Fin n × Fin n => (Reply.edge e.1 e.2 : Reply n)) := by
    intro a b hab; simp only [Reply.edge.injEq] at hab; exact Prod.ext hab.1 hab.2
  rw [← hinj.tsum_eq, tsum_fintype]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [oracle_edge_apply]
    split_ifs <;> simp
  · intro r hr
    by_contra hc
    apply hr
    have : oracle G0 Query.randomEdge r = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hs
      have h' := oracle_support G0 _ r hs
      rcases r with _ | _ | w | ⟨a, b⟩
      · have := (h'.2.2.2 rfl).2
        obtain ⟨a, b, hab⟩ := hG
        rw [this] at hab; exact hab
      · obtain ⟨v', hv', _⟩ := h'.2.2.1 rfl; cases hv'
      · obtain ⟨v', hv', _⟩ := h'.2.1 w rfl; cases hv'
      · exact hc ⟨(a, b), rfl⟩
    simp [this]
end OracleSums
section Blow
variable {n : ℕ} (G2 : SimpleGraph (Fin n))
noncomputable def V2 : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ w, G2.Adj v w
lemma mem_V2 {v : Fin n} : v ∈ V2 G2 ↔ ∃ w, G2.Adj v w := by
  classical
  unfold V2
  simp
lemma mem_V2_of_adj {v w : Fin n} (h : G2.Adj v w) : w ∈ V2 G2 :=
  (mem_V2 G2).2 ⟨v, h.symm⟩
lemma mem_V2_of_adj' {v w : Fin n} (h : G2.Adj v w) : v ∈ V2 G2 :=
  (mem_V2 G2).2 ⟨w, h⟩
abbrev V2s := {v : Fin n // v ∈ V2 G2}
noncomputable def Mc : ℕ := n / (V2 G2).card
noncomputable def Pc : ℕ := n - Mc G2 * (V2 G2).card
abbrev Wt := (Fin (Mc G2) × V2s G2) ⊕ Fin (Pc G2)
def GwAdj : Wt G2 → Wt G2 → Prop
  | Sum.inl (j, v), Sum.inl (j', w) => j = j' ∧ G2.Adj v.1 w.1
  | _, _ => False
def Gw : SimpleGraph (Wt G2) where
  Adj := GwAdj G2
  symm := ⟨by
    intro x y h
    rcases x with ⟨j, v⟩ | p <;> rcases y with ⟨j', w⟩ | p' <;> simp only [GwAdj] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases x with ⟨j, v⟩ | p <;> simp only [GwAdj] at h
    exact h.2.ne rfl⟩
lemma Gw_adj_inl (j j' : Fin (Mc G2)) (v w : V2s G2) :
    (Gw G2).Adj (Sum.inl (j, v)) (Sum.inl (j', w)) ↔ j = j' ∧ G2.Adj v.1 w.1 := Iff.rfl
lemma Gw_not_adj_inr (p : Fin (Pc G2)) (y : Wt G2) : ¬ (Gw G2).Adj (Sum.inr p) y := by
  rcases y with ⟨j, v⟩ | p' <;> exact id
lemma card_Wt : Fintype.card (Wt G2) = n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
  simp only [Mc, Pc]
  have : n / (V2 G2).card * (V2 G2).card ≤ n := Nat.div_mul_le_self _ _
  omega
def Gb (β : Fin n ≃ Wt G2) : SimpleGraph (Fin n) := (Gw G2).comap β
lemma Gb_adj (β : Fin n ≃ Wt G2) (a b : Fin n) : (Gb G2 β).Adj a b ↔ (Gw G2).Adj (β a) (β b) :=
  Iff.rfl
lemma sum_Gw_nbr (j : Fin (Mc G2)) (v : V2s G2) (g : Wt G2 → ℝ≥0∞) :
    (∑ y : Wt G2, if (Gw G2).Adj (Sum.inl (j, v)) y then g y else 0) =
      ∑ w : Fin n, if h : G2.Adj v.1 w then g (Sum.inl (j, ⟨w, mem_V2_of_adj G2 h⟩)) else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  have h2 : (∑ p : Fin (Pc G2), if (Gw G2).Adj (Sum.inl (j, v)) (Sum.inr p) then g (Sum.inr p)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg]; exact id
  rw [h2, add_zero, Fintype.sum_prod_type]
  simp only [Gw_adj_inl, ite_and]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hsub : (∑ w : Fin n, if h : G2.Adj v.1 w then g (Sum.inl (j, ⟨w, mem_V2_of_adj G2 h⟩))
      else 0) = ∑ w ∈ V2 G2, if h : G2.Adj v.1 w then
        g (Sum.inl (j, ⟨w, mem_V2_of_adj G2 h⟩)) else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    rw [dif_neg]
    intro h; exact hw (mem_V2_of_adj G2 h)
  rw [hsub, ← Finset.sum_coe_sort (V2 G2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G2.Adj v.1 w.1
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]
lemma deg_Gb (β : Fin n ≃ Wt G2) (ℓ : Fin n) (j : Fin (Mc G2)) (v : V2s G2)
    (hβ : β ℓ = Sum.inl (j, v)) : deg (Gb G2 β) ℓ = deg G2 v.1 := by
  classical
  have key : ((deg (Gb G2 β) ℓ : ℕ) : ℝ≥0∞) = deg G2 v.1 := by
    unfold deg
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Equiv.sum_comp β.symm]
    simp only [Gb_adj, Equiv.apply_symm_apply, hβ]
    rw [sum_Gw_nbr G2 j v (fun _ => 1)]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : G2.Adj v.1 w
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  exact_mod_cast key
lemma Gb_nbr_sum (β : Fin n ≃ Wt G2) (ℓ : Fin n) (j : Fin (Mc G2)) (v : V2s G2)
    (hβ : β ℓ = Sum.inl (j, v)) (h : Reply n → ℝ≥0∞) :
    ∑' r, oracle (Gb G2 β) (Query.randomNeighbor ℓ) r * h r =
      ∑ w : Fin n, if hw : G2.Adj v.1 w then ((deg G2 v.1 : ℝ≥0∞))⁻¹ *
        h (Reply.neighbor (β.symm (Sum.inl (j, ⟨w, mem_V2_of_adj G2 hw⟩)))) else 0 := by
  classical
  obtain ⟨w0, hw0⟩ := (mem_V2 G2).1 v.2
  have hv : ∃ w, (Gb G2 β).Adj ℓ w := by
    refine ⟨β.symm (Sum.inl (j, ⟨w0, mem_V2_of_adj G2 hw0⟩)), ?_⟩
    rw [Gb_adj, hβ, Equiv.apply_symm_apply]
    exact ⟨rfl, hw0⟩
  rw [tsum_oracle_rn _ ℓ hv, deg_Gb G2 β ℓ j v hβ, ← Equiv.sum_comp β.symm]
  simp only [Gb_adj, Equiv.apply_symm_apply, hβ]
  rw [sum_Gw_nbr G2 j v (fun y => ((deg G2 v.1 : ℝ≥0∞))⁻¹ * h (Reply.neighbor (β.symm y)))]
lemma Gb_iso_sum (β : Fin n ≃ Wt G2) (ℓ : Fin n) (p : Fin (Pc G2))
    (hβ : β ℓ = Sum.inr p) (h : Reply n → ℝ≥0∞) :
    ∑' r, oracle (Gb G2 β) (Query.randomNeighbor ℓ) r * h r = h Reply.isolated := by
  refine tsum_oracle_rn_iso _ ℓ (fun w hw => ?_) h
  rw [Gb_adj, hβ] at hw
  exact Gw_not_adj_inr G2 p _ hw
end Blow
section Sim
variable {n : ℕ}
abbrev VS (n : ℕ) := (ℕ × Fin n) ⊕ ℕ
structure St (n : ℕ) where
  π : Fin n → Option (VS n)
  nc : ℕ
  np : ℕ
abbrev Pg (n : ℕ) := Prog (Query n) (Reply n) Unit
noncomputable def findL (π : Fin n → Option (VS n)) (y : VS n) : Option (Fin n) :=
  if h : ∃ ℓ, π ℓ = some y then some (Classical.choose h) else none
def unusedS (π : Fin n → Option (VS n)) : Finset (Fin n) :=
  Finset.univ.filter fun ℓ => π ℓ = none
noncomputable def newLabel (rec : Reply n → St n → Pg n) (st : St n) (y : VS n) : Pg n :=
  match findL st.π y with
  | some ℓ' => rec (Reply.neighbor ℓ') st
  | none => if h : (unusedS st.π).Nonempty then
      Prog.rand (Fin n) (PMF.uniformOfFinset _ h) fun ℓ' =>
        rec (Reply.neighbor ℓ') ⟨Function.update st.π ℓ' (some y), st.nc, st.np⟩
    else Prog.ret ()
noncomputable def stepAt (rec : Reply n → St n → Pg n) (x : VS n) (st : St n) : Pg n :=
  match x with
  | Sum.inr _ => rec Reply.isolated st
  | Sum.inl (js, v) => Prog.ask (Query.randomNeighbor v) fun r =>
      match r with
      | Reply.neighbor w => newLabel rec st (Sum.inl (js, w))
      | _ => Prog.ret ()
noncomputable def edgeThen (k : Fin n → Pg n) : Pg n :=
  Prog.ask Query.randomEdge fun r =>
    match r with
    | Reply.edge a _ => k a
    | _ => Prog.ret ()
noncomputable def freshStep (rec : Reply n → St n → Pg n) (ℓ : Fin n) (st : St n) : Pg n :=
  Prog.rand (Fin 3) (PMF.uniformOfFintype (Fin 3)) fun i =>
    if i = 0 then
      stepAt rec (Sum.inr st.np) ⟨Function.update st.π ℓ (some (Sum.inr st.np)), st.nc, st.np + 1⟩
    else if i = 1 then
      edgeThen fun a => stepAt rec (Sum.inl (st.nc, a))
        ⟨Function.update st.π ℓ (some (Sum.inl (st.nc, a))), st.nc + 1, st.np⟩
    else if h : 0 < st.nc then
      Prog.rand ℕ (PMF.uniformOfFinset (Finset.range st.nc) ⟨0, by simpa using h⟩) fun js =>
        edgeThen fun a => if findL st.π (Sum.inl (js, a)) = none then
          stepAt rec (Sum.inl (js, a)) ⟨Function.update st.π ℓ (some (Sum.inl (js, a))), st.nc, st.np⟩
          else Prog.ret ()
    else Prog.ret ()
noncomputable def simTree : {d : ℕ} → QueryTree (Query n) (Reply n) d → St n → Pg n
  | _, QueryTree.stop _, _ => Prog.ret ()
  | _, QueryTree.ask Query.randomEdge _, _ => Prog.ret ()
  | _, QueryTree.ask (Query.randomNeighbor ℓ) next, st =>
      match st.π ℓ with
      | some x => stepAt (fun r st' => simTree (next r) st') x st
      | none => freshStep (fun r st' => simTree (next r) st') ℓ st
lemma newLabel_bounded (rec : Reply n → St n → Pg n) (d : ℕ) (h : ∀ r st, (rec r st).Bounded d)
    (st : St n) (y : VS n) : (newLabel rec st y).Bounded d := by
  unfold newLabel
  split
  · exact h _ _
  · split_ifs
    · exact Prog.Bounded.rand _ _ _ _ fun _ => h _ _
    · exact Prog.Bounded.ret _ _
lemma stepAt_bounded (rec : Reply n → St n → Pg n) (d : ℕ) (h : ∀ r st, (rec r st).Bounded d)
    (x : VS n) (st : St n) : (stepAt rec x st).Bounded (d + 1) := by
  unfold stepAt
  rcases x with ⟨js, v⟩ | ps
  · refine Prog.Bounded.ask _ _ _ fun r => ?_
    rcases r with _ | _ | w | ⟨a, b⟩
    · exact Prog.Bounded.ret _ _
    · exact Prog.Bounded.ret _ _
    · exact newLabel_bounded rec d h st _
    · exact Prog.Bounded.ret _ _
  · exact (h _ _).mono (Nat.le_succ d)
lemma edgeThen_bounded (k : Fin n → Pg n) (e : ℕ) (h : ∀ a, (k a).Bounded e) :
    (edgeThen k).Bounded (e + 1) := by
  unfold edgeThen
  refine Prog.Bounded.ask _ _ _ fun r => ?_
  rcases r with _ | _ | w | ⟨a, b⟩
  · exact Prog.Bounded.ret _ _
  · exact Prog.Bounded.ret _ _
  · exact Prog.Bounded.ret _ _
  · exact h a
lemma freshStep_bounded (rec : Reply n → St n → Pg n) (d : ℕ) (h : ∀ r st, (rec r st).Bounded d)
    (ℓ : Fin n) (st : St n) : (freshStep rec ℓ st).Bounded (d + 2) := by
  unfold freshStep
  refine Prog.Bounded.rand _ _ _ _ fun i => ?_
  split_ifs
  · exact (stepAt_bounded rec d h _ _).mono (by omega)
  · exact edgeThen_bounded _ _ fun a => stepAt_bounded rec d h _ _
  · refine Prog.Bounded.rand _ _ _ _ fun js => edgeThen_bounded _ _ fun a => ?_
    split_ifs
    · exact stepAt_bounded rec d h _ _
    · exact Prog.Bounded.ret _ _
  · exact Prog.Bounded.ret _ _
lemma simTree_bounded : ∀ {d : ℕ} (τ : QueryTree (Query n) (Reply n) d) (st : St n),
    (simTree τ st).Bounded (2 * d)
  | _, QueryTree.stop _, _ => Prog.Bounded.ret _ _
  | _, QueryTree.ask Query.randomEdge _, _ => Prog.Bounded.ret _ _
  | d + 1, QueryTree.ask (Query.randomNeighbor ℓ) next, st => by
      have h : ∀ r st', (simTree (next r) st').Bounded (2 * d) := fun r st' =>
        simTree_bounded (next r) st'
      simp only [simTree]
      split
      · exact (stepAt_bounded _ _ h _ _).mono (by omega)
      · have := freshStep_bounded _ _ h ℓ st
        exact this.mono (by omega)
end Sim
section Values
variable {n : ℕ} (F : Finset Pattern)
noncomputable def Sv (G2 : SimpleGraph (Fin n)) (p : Pg n) (pre : List (Query n × Reply n)) :
    ℝ≥0∞ :=
  prob (Prog.run (oracle G2) p) (fun o => Disc F (observedGraph (pre ++ o.2)))
lemma Sv_ret (G2 : SimpleGraph (Fin n)) (pre : List (Query n × Reply n)) :
    Sv F G2 (Prog.ret ()) pre = if Disc F (observedGraph pre) then 1 else 0 := by
  unfold Sv
  rw [Prog.run_ret, prob_pure]
  simp
lemma Sv_ask (G2 : SimpleGraph (Fin n)) (q : Query n) (k : Reply n → Pg n)
    (pre : List (Query n × Reply n)) :
    Sv F G2 (Prog.ask q k) pre = ∑' r, oracle G2 q r * Sv F G2 (k r) (pre ++ [(q, r)]) := by
  unfold Sv
  rw [Prog.run_ask, prob_bind]
  congr 1; ext r; congr 1
  rw [prob_map]
  simp
lemma Sv_rand (G2 : SimpleGraph (Fin n)) (B : Type) (μ : PMF B) (k : B → Pg n)
    (pre : List (Query n × Reply n)) :
    Sv F G2 (Prog.rand B μ k) pre = ∑' b, μ b * Sv F G2 (k b) pre := by
  unfold Sv
  rw [Prog.run_rand, prob_bind]
noncomputable def Tv (K : Query n → PMF (Reply n)) {d : ℕ} (τ : QueryTree (Query n) (Reply n) d)
    (pre : List (Query n × Reply n)) : ℝ≥0∞ :=
  prob (executeTree K τ) (fun o => Disc F (observedGraph (pre ++ o.2)))
lemma Tv_stop (K : Query n → PMF (Reply n)) {d : ℕ} (b : Bool) (pre : List (Query n × Reply n)) :
    Tv F K (QueryTree.stop (q := d) b) pre = if Disc F (observedGraph pre) then 1 else 0 := by
  unfold Tv
  simp only [executeTree]
  rw [prob_pure]
  simp
lemma Tv_ask (K : Query n → PMF (Reply n)) {d : ℕ} (a : Query n)
    (next : Reply n → QueryTree (Query n) (Reply n) d) (pre : List (Query n × Reply n)) :
    Tv F K (QueryTree.ask a next) pre = ∑' r, K a r * Tv F K (next r) (pre ++ [(a, r)]) := by
  unfold Tv
  simp only [executeTree]
  rw [prob_bind]
  congr 1; ext r; congr 1
  rw [prob_map]
  simp
end Values
section Rel
variable {n : ℕ} (G2 : SimpleGraph (Fin n))
def relOpt (κc κp : ℕ → ℕ) : Option (VS n) → Option (Wt G2) → Prop
  | none, none => True
  | some (Sum.inl (js, v)), some (Sum.inl (j, w)) => κc js = j.val ∧ v = w.val
  | some (Sum.inr ps), some (Sum.inr pt) => κp ps = pt.val
  | _, _ => False
def dsz (st : St n) : ℕ := (Finset.univ.filter fun ℓ => st.π ℓ ≠ none).card
structure RelK (κc κp : ℕ → ℕ) (st : St n) (π : Fin n → Option (Wt G2))
    (preS preL : List (Query n × Reply n)) : Prop where
  r1 : ∀ ℓ, relOpt G2 κc κp (st.π ℓ) (π ℓ)
  r2c : ∀ a b, a < st.nc → b < st.nc → κc a = κc b → a = b
  r2p : ∀ a b, a < st.np → b < st.np → κp a = κp b → a = b
  r3c : ∀ ℓ js v, st.π ℓ = some (Sum.inl (js, v)) → js < st.nc
  r3p : ∀ ℓ ps, st.π ℓ = some (Sum.inr ps) → ps < st.np
  r4c : ∀ js < st.nc, ∃ ℓ v, st.π ℓ = some (Sum.inl (js, v))
  r4p : ∀ ps < st.np, ∃ ℓ, st.π ℓ = some (Sum.inr ps)
  r5 : ∀ ℓ ℓ' y, st.π ℓ = some y → st.π ℓ' = some y → ℓ = ℓ'
  r7 : ∀ e ∈ observedEdges preL, ∃ ℓ1 ℓ2 j v1 v2, e = s(ℓ1, ℓ2) ∧
    π ℓ1 = some (Sum.inl (j, v1)) ∧ π ℓ2 = some (Sum.inl (j, v2)) ∧
    s(v1.val, v2.val) ∈ observedEdges preS
  r8 : st.nc + st.np ≤ dsz st
variable {G2}
lemma RelK.none_iff {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL) (ℓ : Fin n) :
    st.π ℓ = none ↔ π ℓ = none := by
  have := R.r1 ℓ
  constructor
  · intro h; rw [h] at this
    rcases hπ : π ℓ with _ | x
    · rfl
    · rw [hπ] at this; exact this.elim
  · intro h; rw [h] at this
    rcases hs : st.π ℓ with _ | y
    · rfl
    · rw [hs] at this; rcases y with ⟨_, _⟩ | _ <;> exact this.elim
lemma RelK.inj {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL)
    (ℓ ℓ' : Fin n) (x : Wt G2) (h : π ℓ = some x) (h' : π ℓ' = some x) : ℓ = ℓ' := by
  have r := R.r1 ℓ
  have r' := R.r1 ℓ'
  rw [h] at r; rw [h'] at r'
  rcases hs : st.π ℓ with _ | y <;> rw [hs] at r
  · exact r.elim
  rcases hs' : st.π ℓ' with _ | y' <;> rw [hs'] at r'
  · exact r'.elim
  refine R.r5 ℓ ℓ' y hs ?_
  rw [hs']
  rcases x with ⟨j, w⟩ | pt
  · rcases y with ⟨js, v⟩ | ps <;> simp only [relOpt] at r
    rcases y' with ⟨js', v'⟩ | ps' <;> simp only [relOpt] at r'
    have := R.r2c js' js (R.r3c ℓ' js' v' hs') (R.r3c ℓ js v hs) (by rw [r.1, r'.1])
    rw [this, r.2, r'.2]
  · rcases y with ⟨js, v⟩ | ps <;> simp only [relOpt] at r
    rcases y' with ⟨js', v'⟩ | ps' <;> simp only [relOpt] at r'
    have := R.r2p ps' ps (R.r3p ℓ' ps' hs') (R.r3p ℓ ps hs) (by rw [r, r'])
    rw [this]
lemma exists_adj_of_eligible (H : Pattern) (hH : EligiblePattern H) (a : Fin H.order) :
    ∃ b, H.graph.Adj a b := by
  classical
  obtain ⟨hc, he⟩ := hH
  obtain ⟨e, he⟩ := Finset.card_pos.1 he
  have he' : e ∈ H.graph.edgeSet := by
    unfold edges at he; simpa using he
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hax : a = x
    · subst hax; exact ⟨y, he'⟩
    · obtain ⟨p⟩ := hc.preconnected a x
      cases p with
      | nil => exact absurd rfl hax
      | cons h _ => exact ⟨_, h⟩
lemma RelK.disc {F : Finset Pattern} (hF : ∀ H ∈ F, EligiblePattern H)
    {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL)
    (hd : Disc F (observedGraph preL)) : Disc F (observedGraph preS) := by
  obtain ⟨H, hH, ⟨c⟩⟩ := hd
  have hcopy : ∀ a b, H.graph.Adj a b → ∃ j v1 v2, π (c a) = some (Sum.inl (j, v1)) ∧
      π (c b) = some (Sum.inl (j, v2)) ∧ s(v1.val, v2.val) ∈ observedEdges preS := by
    intro a b hab
    have hadj := c.toHom.map_adj hab
    have hmem : s(c a, c b) ∈ observedEdges preL := by
      have := hadj
      simp only [observedGraph, SimpleGraph.fromEdgeSet_adj] at this
      exact this.1
    obtain ⟨ℓ1, ℓ2, j, v1, v2, he, h1, h2, hs⟩ := R.r7 _ hmem
    rcases Sym2.eq_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨j, v1, v2, e1 ▸ h1, e2 ▸ h2, hs⟩
    · refine ⟨j, v2, v1, e1 ▸ h2, e2 ▸ h1, ?_⟩
      rw [Sym2.eq_swap]; exact hs
  let fj : Fin H.order → ℕ := fun a => match π (c a) with
    | some (Sum.inl (j, _)) => j.val
    | _ => 0
  let fv : Fin H.order → Fin n := fun a => match π (c a) with
    | some (Sum.inl (_, v)) => v.val
    | _ => c a
  have hfj : ∀ a j v, π (c a) = some (Sum.inl (j, v)) → fj a = j.val ∧ fv a = v.val := by
    intro a j v h
    simp only [fj, fv, h, and_self]
  have hadjj : ∀ a b, H.graph.Adj a b → fj a = fj b ∧ s(fv a, fv b) ∈ observedEdges preS := by
    intro a b hab
    obtain ⟨j, v1, v2, h1, h2, hs⟩ := hcopy a b hab
    rw [(hfj a j v1 h1).1, (hfj b j v2 h2).1, (hfj a j v1 h1).2, (hfj b j v2 h2).2]
    exact ⟨rfl, hs⟩
  have hconst : ∀ a b, fj a = fj b := by
    intro a b
    obtain ⟨p⟩ := (hF H hH).1.preconnected a b
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadjj _ _ h).1.trans ih
  have hsome : ∀ a, ∃ j v, π (c a) = some (Sum.inl (j, v)) := by
    intro a
    obtain ⟨b, hb⟩ := exists_adj_of_eligible H (hF H hH) a
    obtain ⟨j, v1, _, h1, _, _⟩ := hcopy a b hb
    exact ⟨j, v1, h1⟩
  have hinj : Function.Injective fv := by
    intro a b hab
    obtain ⟨j, v, h1⟩ := hsome a
    obtain ⟨j', v', h2⟩ := hsome b
    have e1 := hfj a j v h1
    have e2 := hfj b j' v' h2
    have hj : j = j' := Fin.ext (by rw [← e1.1, ← e2.1]; exact hconst a b)
    have hv : v = v' := Subtype.ext (by rw [← e1.2, ← e2.2]; exact hab)
    subst hj hv
    exact c.injective (R.inj _ _ _ h1 h2)
  refine ⟨H, hH, ⟨⟨⟨fv, fun {a b} hab => ?_⟩, hinj⟩⟩⟩
  simp only [observedGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨(hadjj a b hab).2, fun h => hab.ne (hinj h)⟩
end Rel
section RelUpd
variable {n : ℕ} {G2 : SimpleGraph (Fin n)}
lemma obs_iso (a : Query n) : observedEdges [(a, (Reply.isolated : Reply n))] = ∅ := by
  ext e
  simp [observedEdges]
lemma obs_nbr_mem (v w : Fin n) :
    s(v, w) ∈ observedEdges [(Query.randomNeighbor v, (Reply.neighbor w : Reply n))] := by
  simp only [observedEdges, List.mem_singleton, Set.mem_setOf_eq]
  exact ⟨_, _, rfl, Or.inr ⟨v, w, rfl, rfl, rfl⟩⟩
lemma obs_sub_append (t t' : List (Query n × Reply n)) :
    observedEdges t ⊆ observedEdges (t ++ t') := by
  rw [observedEdges_append]; exact Set.subset_union_left
lemma obs_sub_append' (t t' : List (Query n × Reply n)) :
    observedEdges t' ⊆ observedEdges (t ++ t') := by
  rw [observedEdges_append]; exact Set.subset_union_right
lemma dsz_update (st : St n) (ℓ : Fin n) (hℓ : st.π ℓ = none) (y : VS n) (nc np : ℕ) :
    dsz (⟨Function.update st.π ℓ (some y), nc, np⟩ : St n) = dsz st + 1 := by
  unfold dsz
  have : (Finset.univ.filter fun ℓ' => Function.update st.π ℓ (some y) ℓ' ≠ none) =
      insert ℓ (Finset.univ.filter fun ℓ' => st.π ℓ' ≠ none) := by
    ext ℓ'
    by_cases h : ℓ' = ℓ
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  rw [this, Finset.card_insert_of_notMem]
  simp [hℓ]
lemma RelK.pre {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL preS' preL' : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL)
    (hS : observedEdges preS ⊆ observedEdges preS')
    (hL : ∀ e ∈ observedEdges preL', e ∈ observedEdges preL ∨ ∃ ℓ1 ℓ2 j v1 v2, e = s(ℓ1, ℓ2) ∧
      π ℓ1 = some (Sum.inl (j, v1)) ∧ π ℓ2 = some (Sum.inl (j, v2)) ∧
      s(v1.val, v2.val) ∈ observedEdges preS') :
    RelK G2 κc κp st π preS' preL' where
  r1 := R.r1
  r2c := R.r2c
  r2p := R.r2p
  r3c := R.r3c
  r3p := R.r3p
  r4c := R.r4c
  r4p := R.r4p
  r5 := R.r5
  r7 := by
    intro e he
    rcases hL e he with h | h
    · obtain ⟨ℓ1, ℓ2, j, v1, v2, h1, h2, h3, h4⟩ := R.r7 e h
      exact ⟨ℓ1, ℓ2, j, v1, v2, h1, h2, h3, hS h4⟩
    · exact h
  r8 := R.r8
lemma RelK.some_ne {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL) {ℓ ℓ' : Fin n}
    (hℓ : st.π ℓ = none) {x : Wt G2} (h : π ℓ' = some x) : ℓ' ≠ ℓ := by
  rintro rfl
  rw [(R.none_iff ℓ').1 hℓ] at h; cases h
lemma RelK.some_ne' {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} {ℓ ℓ' : Fin n}
    (hℓ : st.π ℓ = none) {y : VS n} (h : st.π ℓ' = some y) : ℓ' ≠ ℓ := by
  rintro rfl
  rw [hℓ] at h; cases h
lemma RelK.assign {κc κp κc' κp' : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL)
    (ℓ : Fin n) (hℓ : st.π ℓ = none) (ys : VS n) (x : Wt G2) (nc np : ℕ)
    (hnew : relOpt G2 κc' κp' (some ys) (some x))
    (hold : ∀ ℓ' y, st.π ℓ' = some y → relOpt G2 κc' κp' (st.π ℓ') (π ℓ'))
    (h2c : ∀ a b, a < nc → b < nc → κc' a = κc' b → a = b)
    (h2p : ∀ a b, a < np → b < np → κp' a = κp' b → a = b)
    (h3c : ∀ js v, ys = Sum.inl (js, v) → js < nc) (h3p : ∀ ps, ys = Sum.inr ps → ps < np)
    (hnc : st.nc ≤ nc) (hnp : st.np ≤ np)
    (h4c : ∀ js < nc, st.nc ≤ js → ∃ v, ys = Sum.inl (js, v))
    (h4p : ∀ ps < np, st.np ≤ ps → ys = Sum.inr ps)
    (hfree : ∀ ℓ', st.π ℓ' ≠ some ys) (hcnt : nc + np ≤ st.nc + st.np + 1) :
    RelK G2 κc' κp' ⟨Function.update st.π ℓ (some ys), nc, np⟩
      (Function.update π ℓ (some x)) preS preL where
  r1 := by
    intro ℓ'
    by_cases h : ℓ' = ℓ
    · subst h; simpa using hnew
    · simp only [Function.update_of_ne h]
      rcases hs : st.π ℓ' with _ | y
      · have := (R.none_iff ℓ').1 hs
        rw [this]; trivial
      · have := hold ℓ' y hs
        rw [hs] at this; exact this
  r2c := h2c
  r2p := h2p
  r3c := by
    intro ℓ' js v h
    dsimp only at h ⊢
    by_cases hl : ℓ' = ℓ
    · subst hl; simp at h; exact h3c js v h
    · rw [Function.update_of_ne hl] at h; exact lt_of_lt_of_le (R.r3c ℓ' js v h) hnc
  r3p := by
    intro ℓ' ps h
    dsimp only at h ⊢
    by_cases hl : ℓ' = ℓ
    · subst hl; simp at h; exact h3p ps h
    · rw [Function.update_of_ne hl] at h; exact lt_of_lt_of_le (R.r3p ℓ' ps h) hnp
  r4c := by
    intro js hjs
    dsimp only at hjs ⊢
    by_cases hlt : js < st.nc
    · obtain ⟨ℓ', v, h⟩ := R.r4c js hlt
      exact ⟨ℓ', v, by rw [Function.update_of_ne (RelK.some_ne' (G2 := G2) (preS := preS)
        (preL := preL) (κc := κc) (κp := κp) (π := π) hℓ h)]; exact h⟩
    · obtain ⟨v, hv⟩ := h4c js hjs (by omega)
      exact ⟨ℓ, v, by simp [hv]⟩
  r4p := by
    intro ps hps
    dsimp only at hps ⊢
    by_cases hlt : ps < st.np
    · obtain ⟨ℓ', h⟩ := R.r4p ps hlt
      exact ⟨ℓ', by rw [Function.update_of_ne (RelK.some_ne' (G2 := G2) (preS := preS)
        (preL := preL) (κc := κc) (κp := κp) (π := π) hℓ h)]; exact h⟩
    · exact ⟨ℓ, by simp [h4p ps hps (by omega)]⟩
  r5 := by
    intro ℓ1 ℓ2 y h1 h2
    dsimp only at h1 h2
    by_cases e1 : ℓ1 = ℓ <;> by_cases e2 : ℓ2 = ℓ
    · rw [e1, e2]
    · subst e1; simp at h1; rw [Function.update_of_ne e2, ← h1] at h2; exact absurd h2 (hfree _)
    · subst e2; simp at h2; rw [Function.update_of_ne e1, ← h2] at h1; exact absurd h1 (hfree _)
    · rw [Function.update_of_ne e1] at h1; rw [Function.update_of_ne e2] at h2
      exact R.r5 ℓ1 ℓ2 y h1 h2
  r7 := by
    intro e he
    obtain ⟨ℓ1, ℓ2, j, v1, v2, h1, h2, h3, h4⟩ := R.r7 e he
    refine ⟨ℓ1, ℓ2, j, v1, v2, h1, ?_, ?_, h4⟩
    · rw [Function.update_of_ne (R.some_ne hℓ h2)]; exact h2
    · rw [Function.update_of_ne (R.some_ne hℓ h3)]; exact h3
  r8 := by
    show nc + np ≤ _
    rw [dsz_update st ℓ hℓ]
    have := R.r8
    omega
end RelUpd
section Main
variable {n : ℕ} (F : Finset Pattern) (G2 : SimpleGraph (Fin n)) (h0 q : ℕ)
noncomputable def c1 (h0 q : ℕ) : ℝ≥0∞ := (((48 * (q + 1) ^ 2 * (h0 + 1) : ℕ) : ℝ≥0∞))⁻¹
def IHP (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d) : Prop :=
  ∀ r (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n)),
    AllowedTree false (next r) → (∃ κc κp, RelK G2 κc κp st π preS preL) →
    dsz st + 2 * d ≤ 2 * q →
    c1 h0 q ^ d * avg π (fun β => Tv F (oracle (Gb G2 β)) (next r) preL) ≤
      Sv F G2 (simTree (next r) st) preS
lemma findL_some (π : Fin n → Option (VS n)) (ℓ : Fin n) (y : VS n) (h : π ℓ = some y)
    (h5 : ∀ ℓ ℓ' y, π ℓ = some y → π ℓ' = some y → ℓ = ℓ') : findL π y = some ℓ := by
  unfold findL
  have hex : ∃ ℓ, π ℓ = some y := ⟨ℓ, h⟩
  rw [dif_pos hex]
  congr 1
  exact h5 _ _ _ (Classical.choose_spec hex) h
lemma findL_none (π : Fin n → Option (VS n)) (y : VS n) (h : ∀ ℓ, π ℓ ≠ some y) :
    findL π y = none := by
  unfold findL
  rw [dif_neg]
  rintro ⟨ℓ, hℓ⟩; exact h ℓ hℓ
lemma obs_nbr_eq {v w : Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ observedEdges [(Query.randomNeighbor v, (Reply.neighbor w : Reply n))]) :
    e = s(v, w) := by
  simp only [observedEdges, List.mem_singleton, Set.mem_setOf_eq] at he
  obtain ⟨a, r, hx, h⟩ := he
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  rcases h with ⟨u, u', hr, _⟩ | ⟨v', w', ha, hr, he⟩
  · cases hr
  · cases ha; cases hr; exact he
lemma unusedS_eq {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL) :
    unusedS st.π = unusedL π := by
  ext ℓ
  simp only [unusedS, unusedL, Finset.mem_filter, Finset.mem_univ, true_and]
  exact R.none_iff ℓ
lemma c1_pow_le (d : ℕ) : c1 h0 q ^ d ≤ 1 := by
  apply pow_le_one₀ (by positivity)
  unfold c1
  apply ENNReal.inv_le_one.2
  have : (1 : ℕ) ≤ 48 * (q + 1) ^ 2 * (h0 + 1) := Nat.succ_le_of_lt (by positivity)
  exact_mod_cast this
lemma NL (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 1 + 2 * d ≤ 2 * q) (ℓ : Fin n) (j : Fin (Mc G2)) (w : V2s G2)
    (hπ : π ℓ = some (Sum.inl (j, w))) (js : ℕ) (hjs : js < st.nc) (hκ : κc js = j.val)
    (w' : Fin n) (hw' : G2.Adj w.val w') :
    c1 h0 q ^ d * avg π (fun β => Tv F (oracle (Gb G2 β))
        (next (Reply.neighbor (β.symm (Sum.inl (j, ⟨w', mem_V2_of_adj G2 hw'⟩)))))
        (preL ++ [(Query.randomNeighbor ℓ,
          Reply.neighbor (β.symm (Sum.inl (j, ⟨w', mem_V2_of_adj G2 hw'⟩))))])) ≤
      Sv F G2 (newLabel (fun r st' => simTree (next r) st') st (Sum.inl (js, w')))
        (preS ++ [(Query.randomNeighbor w.val, Reply.neighbor w')]) := by
  set y : Wt G2 := Sum.inl (j, ⟨w', mem_V2_of_adj G2 hw'⟩) with hy
  have hsS : s(w.val, w') ∈ observedEdges
      (preS ++ [(Query.randomNeighbor w.val, (Reply.neighbor w' : Reply n))]) :=
    obs_sub_append' _ _ (obs_nbr_mem _ _)
  have hjsC : ∀ ℓ', st.π ℓ' = some (Sum.inl (js, w')) → π ℓ' = some y := by
    intro ℓ' h
    have r := R.r1 ℓ'
    rw [h] at r
    rcases hx : π ℓ' with _ | x <;> rw [hx] at r
    · exact r.elim
    rcases x with ⟨j', w''⟩ | pt <;> simp only [relOpt] at r
    · have : j' = j := Fin.ext (by rw [← r.1, hκ])
      subst this
      have : w'' = ⟨w', mem_V2_of_adj G2 hw'⟩ := Subtype.ext r.2.symm
      rw [this]
  by_cases hused : ∃ ℓ', π ℓ' = some y
  · obtain ⟨ℓ', hℓ'⟩ := hused
    have r := R.r1 ℓ'
    rw [hℓ'] at r
    rcases hs : st.π ℓ' with _ | ys <;> rw [hs] at r
    · exact r.elim
    rcases ys with ⟨js', v''⟩ | ps <;> simp only [relOpt, hy] at r
    have hjs' : js' = js := R.r2c _ _ (R.r3c ℓ' js' v'' hs) hjs (by rw [r.1, hκ])
    have hv : v'' = w' := r.2
    rw [hjs', hv] at hs
    have hfind : findL st.π (Sum.inl (js, w')) = some ℓ' := findL_some _ _ _ hs R.r5
    simp only [newLabel, hfind]
    have hcongr : avg π (fun β => Tv F (oracle (Gb G2 β)) (next (Reply.neighbor (β.symm y)))
        (preL ++ [(Query.randomNeighbor ℓ, Reply.neighbor (β.symm y))])) =
        avg π (fun β => Tv F (oracle (Gb G2 β)) (next (Reply.neighbor ℓ'))
        (preL ++ [(Query.randomNeighbor ℓ, Reply.neighbor ℓ')])) := by
      refine avg_congr π fun β hβ => ?_
      have := (mem_Ext π β).1 hβ ℓ' y hℓ'
      rw [← this, Equiv.symm_apply_apply]
    rw [hcongr]
    refine IH _ st π _ _ (hall _) ⟨κc, κp, R.pre (obs_sub_append _ _) ?_⟩ (by omega)
    intro e he
    rw [observedEdges_append] at he
    rcases he with he | he
    · exact Or.inl he
    · right
      rw [obs_nbr_eq he]
      exact ⟨ℓ, ℓ', j, w, ⟨w', mem_V2_of_adj G2 hw'⟩, rfl, hπ, hℓ', hsS⟩
  · push Not at hused
    have hy' : ∀ ℓ', π ℓ' ≠ some y := hused
    rw [avg_reply π y hy' (fun β ℓ'' => Tv F (oracle (Gb G2 β)) (next (Reply.neighbor ℓ''))
        (preL ++ [(Query.randomNeighbor ℓ, Reply.neighbor ℓ'')]))]
    have hfree : ∀ ℓ', st.π ℓ' ≠ some (Sum.inl (js, w')) := fun ℓ' h => hy' ℓ' (hjsC ℓ' h)
    have hfind : findL st.π (Sum.inl (js, w')) = none := findL_none _ _ hfree
    simp only [newLabel, hfind]
    by_cases hne : (unusedS st.π).Nonempty
    · rw [dif_pos hne, Sv_rand, tsum_fintype]
      have hsum : (∑ ℓ'' : Fin n, (PMF.uniformOfFinset (unusedS st.π) hne) ℓ'' *
          Sv F G2 (simTree (next (Reply.neighbor ℓ''))
            ⟨Function.update st.π ℓ'' (some (Sum.inl (js, w'))), st.nc, st.np⟩)
            (preS ++ [(Query.randomNeighbor w.val, Reply.neighbor w')])) =
          ∑ ℓ'' ∈ unusedL π, (((unusedL π).card : ℝ≥0∞))⁻¹ *
          Sv F G2 (simTree (next (Reply.neighbor ℓ''))
            ⟨Function.update st.π ℓ'' (some (Sum.inl (js, w'))), st.nc, st.np⟩)
            (preS ++ [(Query.randomNeighbor w.val, Reply.neighbor w')]) := by
        rw [← Finset.sum_subset (Finset.subset_univ (unusedL π))]
        · refine Finset.sum_congr rfl fun ℓ'' hℓ'' => ?_
          rw [PMF.uniformOfFinset_apply, unusedS_eq G2 R, if_pos hℓ'']
        · intro ℓ'' _ hn
          rw [PMF.uniformOfFinset_apply, unusedS_eq G2 R, if_neg hn, zero_mul]
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ'' hℓ'' => ?_
      rw [mul_left_comm]
      gcongr
      have hn'' : π ℓ'' = none := by simpa [unusedL] using hℓ''
      have hns : st.π ℓ'' = none := (R.none_iff ℓ'').2 hn''
      have hne'' : ℓ ≠ ℓ'' := by rintro rfl; rw [hπ] at hn''; cases hn''
      have R2 := R.assign ℓ'' hns (Sum.inl (js, w')) y st.nc st.np
        (κc' := κc) (κp' := κp)
        (by simp only [relOpt, hy]; exact ⟨hκ, by first | trivial | rfl⟩)
        (fun ℓ' _ _ => R.r1 ℓ') R.r2c R.r2p
        (fun js₀ v h => by cases h; exact hjs) (fun ps h => by cases h) le_rfl le_rfl
        (fun js₀ h1 h2 => by omega) (fun ps h1 h2 => by omega) hfree (by omega)
      refine IH _ _ _ _ _ (hall _) ⟨κc, κp, R2.pre (obs_sub_append _ _) ?_⟩ ?_
      · intro e he
        rw [observedEdges_append] at he
        rcases he with he | he
        · exact Or.inl he
        · right
          rw [obs_nbr_eq he]
          refine ⟨ℓ, ℓ'', j, w, ⟨w', mem_V2_of_adj G2 hw'⟩, rfl, ?_, by simp [hy], hsS⟩
          rw [Function.update_of_ne hne'']; exact hπ
      · rw [dsz_update st ℓ'' hns]; omega
    · rw [dif_neg hne]
      have : unusedL π = ∅ := by
        rw [← unusedS_eq G2 R]; exact Finset.not_nonempty_iff_eq_empty.1 hne
      rw [this]; simp
lemma AC (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 1 + 2 * d ≤ 2 * q) (ℓ : Fin n) (xs : VS n) (hxs : st.π ℓ = some xs) :
    c1 h0 q ^ d * avg π (fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) ≤
      Sv F G2 (stepAt (fun r st' => simTree (next r) st') xs st) preS := by
  have r := R.r1 ℓ
  rw [hxs] at r
  rcases hx : π ℓ with _ | x <;> rw [hx] at r
  · rcases xs with ⟨_, _⟩ | _ <;> exact r.elim
  rcases xs with ⟨js, v⟩ | ps <;> rcases x with ⟨j, w⟩ | pt <;> simp only [relOpt] at r
  · 
    obtain ⟨hκ, hv⟩ := r
    subst hv
    have hcg : avg π (fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) =
        avg π (fun β => ∑ w' : Fin n, if hw : G2.Adj w.val w' then ((deg G2 w.val : ℝ≥0∞))⁻¹ *
          Tv F (oracle (Gb G2 β))
          (next (Reply.neighbor (β.symm (Sum.inl (j, ⟨w', mem_V2_of_adj G2 hw⟩)))))
          (preL ++ [(Query.randomNeighbor ℓ,
            Reply.neighbor (β.symm (Sum.inl (j, ⟨w', mem_V2_of_adj G2 hw⟩))))]) else 0) := by
      refine avg_congr π fun β hβ => ?_
      rw [Tv_ask]
      exact Gb_nbr_sum G2 β ℓ j w ((mem_Ext π β).1 hβ ℓ _ hx) _
    rw [hcg, avg_sum, Finset.mul_sum]
    have hjs : js < st.nc := R.r3c ℓ js w.val hxs
    obtain ⟨w0, hw0⟩ := (mem_V2 G2).1 w.2
    simp only [stepAt]
    rw [Sv_ask, tsum_oracle_rn G2 w.val ⟨w0, hw0⟩]
    refine Finset.sum_le_sum fun w' _ => ?_
    by_cases hw' : G2.Adj w.val w'
    · simp only [dif_pos hw', if_pos hw']
      rw [avg_mul_left, mul_left_comm]
      gcongr
      exact NL F G2 h0 q d next IH hall st π preS preL κc κp R hsz ℓ j w hx js hjs hκ w' hw'
    · simp only [dif_neg hw', if_neg hw']
      calc c1 h0 q ^ d * avg π (fun _ => 0) ≤ c1 h0 q ^ d * 0 := by gcongr; exact avg_const_le _ _
        _ = 0 := mul_zero _
  · 
    simp only [stepAt]
    have hcg : avg π (fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) =
        avg π (fun β => Tv F (oracle (Gb G2 β)) (next Reply.isolated)
          (preL ++ [(Query.randomNeighbor ℓ, Reply.isolated)])) := by
      refine avg_congr π fun β hβ => ?_
      rw [Tv_ask]
      exact Gb_iso_sum G2 β ℓ pt ((mem_Ext π β).1 hβ ℓ _ hx) _
    rw [hcg]
    refine IH _ st π _ _ (hall _) ⟨κc, κp, R.pre subset_rfl ?_⟩ (by omega)
    intro e he
    rw [observedEdges_append, obs_iso, Set.union_empty] at he
    exact Or.inl he
lemma inj_update (κ : ℕ → ℕ) (N val : ℕ) (hinj : ∀ a b, a < N → b < N → κ a = κ b → a = b)
    (hnot : ∀ a < N, κ a ≠ val) :
    ∀ a b, a < N + 1 → b < N + 1 → Function.update κ N val a = Function.update κ N val b →
      a = b := by
  intro a b ha hb h
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl <;>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h
    exact hinj a b ha hb h
  · rw [Function.update_of_ne (by omega), Function.update_self] at h; exact absurd h (hnot a ha)
  · rw [Function.update_self, Function.update_of_ne (by omega)] at h
    exact absurd h.symm (hnot b hb)
  · rfl
lemma RelK.hold {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL)
    (κc' κp' : ℕ → ℕ) (hc : ∀ a < st.nc, κc' a = κc a) (hp : ∀ a < st.np, κp' a = κp a) :
    ∀ ℓ' y, st.π ℓ' = some y → relOpt G2 κc' κp' (st.π ℓ') (π ℓ') := by
  intro ℓ' y hy
  have r := R.r1 ℓ'
  rw [hy] at r ⊢
  rcases y with ⟨js, v⟩ | ps
  · have e := hc js (R.r3c ℓ' js v hy)
    rcases hx : π ℓ' with _ | (⟨j, w⟩ | pt) <;> rw [hx] at r
    · exact r
    · simp only [relOpt] at r ⊢; rw [e]; exact r
    · exact r
  · have e := hp ps (R.r3p ℓ' ps hy)
    rcases hx : π ℓ' with _ | (⟨j, w⟩ | pt) <;> rw [hx] at r
    · exact r
    · exact r
    · simp only [relOpt] at r ⊢; rw [e]; exact r
lemma FC_pad (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 2 + 2 * d ≤ 2 * q) (ℓ : Fin n) (hℓ : st.π ℓ = none)
    (p : Fin (Pc G2)) (hp : Sum.inr p ∈ unusedW π) :
    c1 h0 q ^ d * avg (Function.update π ℓ (some (Sum.inr p))) (fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) ≤
      Sv F G2 (stepAt (fun r st' => simTree (next r) st') (Sum.inr st.np)
        ⟨Function.update st.π ℓ (some (Sum.inr st.np)), st.nc, st.np + 1⟩) preS := by
  have hu : ∀ ℓ', π ℓ' ≠ some (Sum.inr p) := by simpa [unusedW] using hp
  have hnot : ∀ a < st.np, κp a ≠ p.val := by
    intro a ha he
    obtain ⟨ℓ', h'⟩ := R.r4p a ha
    have r := R.r1 ℓ'
    rw [h'] at r
    rcases hx : π ℓ' with _ | x <;> rw [hx] at r
    · exact r.elim
    rcases x with ⟨_, _⟩ | pt <;> simp only [relOpt] at r
    have : pt = p := Fin.ext (by rw [← r, he])
    subst this
    exact hu ℓ' hx
  have R' := R.assign ℓ hℓ (Sum.inr st.np) (Sum.inr p) st.nc (st.np + 1)
    (κc' := κc) (κp' := Function.update κp st.np p.val) (by simp [relOpt])
    (R.hold G2 _ _ (fun a _ => rfl) (fun a ha => Function.update_of_ne (by omega) _ _)) R.r2c
    (inj_update κp st.np p.val R.r2p hnot) (fun js v h => by cases h)
    (fun ps h => by simp only [Sum.inr.injEq] at h; omega) le_rfl (by omega)
    (fun js h1 h2 => by omega) (fun ps h1 h2 => by rw [show ps = st.np by omega])
    (fun ℓ' h => by have := R.r3p ℓ' _ h; omega) (by omega)
  refine AC F G2 h0 q d next IH hall _ _ preS preL _ _ R' ?_ ℓ _ (by simp)
  rw [dsz_update st ℓ hℓ]; omega
lemma FC_new (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 2 + 2 * d ≤ 2 * q) (ℓ : Fin n) (hℓ : st.π ℓ = none)
    (j : Fin (Mc G2)) (hunt : ∀ a < st.nc, κc a ≠ j.val) (v : V2s G2) (b : Fin n) :
    c1 h0 q ^ d * avg (Function.update π ℓ (some (Sum.inl (j, v)))) (fun β => Tv F
        (oracle (Gb G2 β)) (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) ≤
      Sv F G2 (stepAt (fun r st' => simTree (next r) st') (Sum.inl (st.nc, v.val))
        ⟨Function.update st.π ℓ (some (Sum.inl (st.nc, v.val))), st.nc + 1, st.np⟩)
        (preS ++ [(Query.randomEdge, Reply.edge v.val b)]) := by
  have R' := R.assign ℓ hℓ (Sum.inl (st.nc, v.val)) (Sum.inl (j, v)) (st.nc + 1) st.np
    (κc' := Function.update κc st.nc j.val) (κp' := κp) (by simp [relOpt])
    (R.hold G2 _ _ (fun a ha => Function.update_of_ne (by omega) _ _) (fun _ _ => rfl))
    (inj_update κc st.nc j.val R.r2c hunt) R.r2p
    (fun js v' h => by simp only [Sum.inl.injEq, Prod.mk.injEq] at h; omega)
    (fun ps h => by cases h) (by omega) le_rfl
    (fun js h1 h2 => ⟨v.val, by rw [show js = st.nc by omega]⟩) (fun ps h1 h2 => by omega)
    (fun ℓ' h => by have := R.r3c ℓ' _ _ h; omega) (by omega)
  refine AC F G2 h0 q d next IH hall _ _ _ preL _ _
    (R'.pre (obs_sub_append _ _) (fun e he => Or.inl he)) ?_ ℓ _ (by simp)
  rw [dsz_update st ℓ hℓ]; omega
lemma FC_old (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 2 + 2 * d ≤ 2 * q) (ℓ : Fin n) (hℓ : st.π ℓ = none)
    (j : Fin (Mc G2)) (js : ℕ) (hjs : js < st.nc) (hκ : κc js = j.val) (v : V2s G2)
    (hv : Sum.inl (j, v) ∈ unusedW π) (b : Fin n) :
    c1 h0 q ^ d * avg (Function.update π ℓ (some (Sum.inl (j, v)))) (fun β => Tv F
        (oracle (Gb G2 β)) (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) ≤
      Sv F G2 (if findL st.π (Sum.inl (js, v.val)) = none then
          stepAt (fun r st' => simTree (next r) st') (Sum.inl (js, v.val))
            ⟨Function.update st.π ℓ (some (Sum.inl (js, v.val))), st.nc, st.np⟩
          else Prog.ret ())
        (preS ++ [(Query.randomEdge, Reply.edge v.val b)]) := by
  have hu : ∀ ℓ', π ℓ' ≠ some (Sum.inl (j, v)) := by simpa [unusedW] using hv
  have hfree : ∀ ℓ', st.π ℓ' ≠ some (Sum.inl (js, v.val)) := by
    intro ℓ' h
    have r := R.r1 ℓ'
    rw [h] at r
    rcases hx : π ℓ' with _ | x <;> rw [hx] at r
    · exact r.elim
    rcases x with ⟨j', w⟩ | pt <;> simp only [relOpt] at r
    have e1 : j' = j := Fin.ext (by rw [← r.1, hκ])
    have e2 : w = v := Subtype.ext r.2.symm
    subst e1; subst e2
    exact hu ℓ' hx
  rw [findL_none _ _ hfree, if_pos rfl]
  have R' := R.assign ℓ hℓ (Sum.inl (js, v.val)) (Sum.inl (j, v)) st.nc st.np
    (κc' := κc) (κp' := κp) (by simp [relOpt, hκ])
    (R.hold G2 _ _ (fun _ _ => rfl) (fun _ _ => rfl)) R.r2c R.r2p
    (fun js' v' h => by simp only [Sum.inl.injEq, Prod.mk.injEq] at h; omega)
    (fun ps h => by cases h) le_rfl le_rfl
    (fun js' h1 h2 => by omega) (fun ps h1 h2 => by omega) hfree (by omega)
  refine AC F G2 h0 q d next IH hall _ _ _ preL _ _
    (R'.pre (obs_sub_append _ _) (fun e he => Or.inl he)) ?_ ℓ _ (by simp)
  rw [dsz_update st ℓ hℓ]; omega
lemma orientedEdges_card_ne_zero (hG : ∃ a b, G2.Adj a b) :
    (((orientedEdges G2).card : ℝ≥0∞)) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hG
  have : (a, b) ∈ orientedEdges G2 := by
    unfold orientedEdges; simp [hab]
  have : 0 < (orientedEdges G2).card := Finset.card_pos.2 ⟨_, this⟩
  exact_mod_cast this.ne'
lemma Sv_edgeThen (hG : ∃ a b, G2.Adj a b) (k : Fin n → Pg n)
    (pre : List (Query n × Reply n)) :
    Sv F G2 (edgeThen k) pre = ∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then
      (((orientedEdges G2).card : ℝ≥0∞))⁻¹ *
        Sv F G2 (k e.1) (pre ++ [(Query.randomEdge, Reply.edge e.1 e.2)]) else 0 := by
  unfold edgeThen
  rw [Sv_ask, tsum_oracle_re G2 hG]
lemma sum_edgeThen (hG : ∃ a b, G2.Adj a b) (k : Fin n → Pg n)
    (pre : List (Query n × Reply n)) :
    (∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then
        Sv F G2 (k e.1) (pre ++ [(Query.randomEdge, Reply.edge e.1 e.2)]) else 0) =
      ((orientedEdges G2).card : ℝ≥0∞) * Sv F G2 (edgeThen k) pre := by
  rw [Sv_edgeThen F G2 hG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · rw [← mul_assoc, ENNReal.mul_inv_cancel (orientedEdges_card_ne_zero G2 hG)
      (ENNReal.natCast_ne_top _), one_mul]
  · rw [mul_zero]
lemma Sv_rand_range (B : ℕ → Pg n) (N : ℕ) (hN : (Finset.range N).Nonempty)
    (pre : List (Query n × Reply n)) :
    Sv F G2 (Prog.rand ℕ (PMF.uniformOfFinset (Finset.range N) hN) B) pre =
      ∑ js ∈ Finset.range N, ((N : ℝ≥0∞))⁻¹ * Sv F G2 (B js) pre := by
  rw [Sv_rand, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun js hjs => ?_
    rw [PMF.uniformOfFinset_apply_of_mem hN hjs, Finset.card_range]
  · intro js hjs
    rw [PMF.uniformOfFinset_apply_of_notMem hN hjs, zero_mul]
lemma Sv_freshStep (rec : Reply n → St n → Pg n) (ℓ : Fin n) (st : St n)
    (pre : List (Query n × Reply n)) :
    Sv F G2 (freshStep rec ℓ st) pre =
      3⁻¹ * Sv F G2 (stepAt rec (Sum.inr st.np)
        ⟨Function.update st.π ℓ (some (Sum.inr st.np)), st.nc, st.np + 1⟩) pre +
      3⁻¹ * Sv F G2 (edgeThen fun a => stepAt rec (Sum.inl (st.nc, a))
        ⟨Function.update st.π ℓ (some (Sum.inl (st.nc, a))), st.nc + 1, st.np⟩) pre +
      3⁻¹ * Sv F G2 (if h : 0 < st.nc then
      Prog.rand ℕ (PMF.uniformOfFinset (Finset.range st.nc) ⟨0, by simpa using h⟩) fun js =>
        edgeThen fun a => if findL st.π (Sum.inl (js, a)) = none then
          stepAt rec (Sum.inl (js, a)) ⟨Function.update st.π ℓ (some (Sum.inl (js, a))), st.nc, st.np⟩
          else Prog.ret ()
    else Prog.ret ()) pre := by
  unfold freshStep
  rw [Sv_rand, tsum_fintype, Fin.sum_univ_three]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
  norm_num
noncomputable def PhiF (B0 : ℝ≥0∞) (S1 : Fin n × Fin n → ℝ≥0∞) (S2 : ℕ → Fin n × Fin n → ℝ≥0∞)
    (κc : ℕ → ℕ) (nc : ℕ) : Wt G2 → ℝ≥0∞
  | Sum.inr _ => B0
  | Sum.inl (j, v) => (∑ b, if G2.Adj v.val b then S1 (v.val, b) else 0) +
      ∑ js ∈ Finset.range nc, if κc js = j.val then
        (∑ b, if G2.Adj v.val b then S2 js (v.val, b) else 0) else 0
lemma sum_ite_kappa (a : ℕ) (T : ℝ≥0∞) :
    (∑ j : Fin (Mc G2), if a = j.val then T else 0) ≤ T := by
  by_cases h : a < Mc G2
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
    · simp
  · rw [Finset.sum_eq_zero]
    · exact bot_le
    · intro j _; rw [if_neg]; intro e; exact h (e ▸ j.2)
lemma sum_V2s_le (g : Fin n → ℝ≥0∞) : (∑ v : V2s G2, g v.val) ≤ ∑ a, g a := by
  rw [Finset.sum_coe_sort (V2 G2) g]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
lemma sum_PhiF (B0 : ℝ≥0∞) (S1 : Fin n × Fin n → ℝ≥0∞) (S2 : ℕ → Fin n × Fin n → ℝ≥0∞)
    (κc : ℕ → ℕ) (nc : ℕ) :
    (∑ x, PhiF G2 B0 S1 S2 κc nc x) ≤ (Pc G2 : ℝ≥0∞) * B0 +
      (Mc G2 : ℝ≥0∞) * (∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then S1 e else 0) +
      ∑ js ∈ Finset.range nc, ∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then S2 js e else 0 := by
  rw [Fintype.sum_sum_type, add_comm]
  simp only [PhiF]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_assoc]
  gcongr
  rw [Finset.sum_add_distrib]
  gcongr
  · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    gcongr
    refine le_trans (sum_V2s_le G2 (fun a => ∑ b, if G2.Adj a b then S1 (a, b) else 0)) ?_
    exact le_rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun js _ => ?_
    rw [Fintype.sum_prod_type_right]
    dsimp only
    refine le_trans (Finset.sum_le_sum (g := fun v : V2s G2 => ∑ b, if G2.Adj v.val b then
      S2 js (v.val, b) else 0) fun v _ => sum_ite_kappa G2 (κc js) _) ?_
    refine le_trans (sum_V2s_le G2 (fun a => ∑ b, if G2.Adj a b then S2 js (a, b) else 0)) ?_
    rw [Fintype.sum_prod_type]
lemma coef (K u : ℕ) (hu : 1 ≤ u) (h : 3 * K ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1))) :
    c1 h0 q * (u : ℝ≥0∞)⁻¹ * K ≤ 3⁻¹ := by
  unfold c1
  rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm, ← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have : K * 3 ≤ 48 * (q + 1) ^ 2 * (h0 + 1) * u := by linarith
  exact_mod_cast this
lemma dsz_lt (st : St n) (ℓ : Fin n) (hℓ : st.π ℓ = none) : dsz st < n := by
  unfold dsz
  calc _ < Fintype.card (Fin n) := Finset.card_lt_univ_of_notMem (x := ℓ) (by simp [hℓ])
    _ = n := Fintype.card_fin n
lemma unused_ge {κc κp : ℕ → ℕ} {st : St n} {π : Fin n → Option (Wt G2)}
    {preS preL : List (Query n × Reply n)} (R : RelK G2 κc κp st π preS preL) :
    n - dsz st ≤ (unusedW π).card := by
  have h := card_unusedW π
  rw [card_Wt] at h
  have : dsz st = (Finset.univ.filter fun ℓ => π ℓ ≠ none).card := by
    unfold dsz
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [R.none_iff ℓ]
  omega
lemma nat_bounds (n u D nc V Mc Pc O h0 q : ℕ) (hu : 1 ≤ u) (hnu : n ≤ u + D) (hD : D ≤ 2 * q)
    (hnc : nc ≤ D) (hO : O ≤ 2 * h0 * V) (hV : V ≤ n) (hMV : Mc * V ≤ n) (hP : Pc ≤ n) :
    3 * Pc ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) ∧
    3 * (Mc * O) ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) ∧
    3 * (nc * O) ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) := by
  have hn : n ≤ (2 * q + 1) * u := by nlinarith
  have hMO : Mc * O ≤ 2 * h0 * n := by
    calc Mc * O ≤ Mc * (2 * h0 * V) := Nat.mul_le_mul_left _ hO
      _ = 2 * h0 * (Mc * V) := by ring
      _ ≤ 2 * h0 * n := Nat.mul_le_mul_left _ hMV
  have hncO : nc * O ≤ 2 * q * (2 * h0 * n) := by
    calc nc * O ≤ (2 * q) * (2 * h0 * V) := Nat.mul_le_mul (hnc.trans hD) hO
      _ ≤ 2 * q * (2 * h0 * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hV)
  have hq : 0 ≤ q := Nat.zero_le _
  have hh : 0 ≤ h0 := Nat.zero_le _
  refine ⟨?_, ?_, ?_⟩
  · calc 3 * Pc ≤ 3 * ((2 * q + 1) * u) := Nat.mul_le_mul_left _ (hP.trans hn)
      _ ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) := by nlinarith [Nat.zero_le (q * h0 * u)]
  · calc 3 * (Mc * O) ≤ 3 * (2 * h0 * ((2 * q + 1) * u)) :=
          Nat.mul_le_mul_left _ (hMO.trans (Nat.mul_le_mul_left _ hn))
      _ ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) := by
          nlinarith [Nat.zero_le (q * h0 * u), Nat.zero_le (q * q * u), Nat.zero_le (q * q * h0 * u)]
  · calc 3 * (nc * O) ≤ 3 * (2 * q * (2 * h0 * ((2 * q + 1) * u))) :=
          Nat.mul_le_mul_left _ (hncO.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)))
      _ ≤ u * (48 * (q + 1) ^ 2 * (h0 + 1)) := by
          nlinarith [Nat.zero_le (q * h0 * u), Nat.zero_le (q * q * u), Nat.zero_le (q * q * h0 * u)]
lemma FC (hG : ∃ a b, G2.Adj a b) (hO : (orientedEdges G2).card ≤ 2 * h0 * (V2 G2).card)
    (d : ℕ) (next : Reply n → QueryTree (Query n) (Reply n) d)
    (IH : IHP F G2 h0 q d next) (hall : ∀ r, AllowedTree false (next r))
    (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n))
    (κc κp : ℕ → ℕ) (R : RelK G2 κc κp st π preS preL)
    (hsz : dsz st + 2 + 2 * d ≤ 2 * q) (ℓ : Fin n) (hℓ : st.π ℓ = none) :
    c1 h0 q ^ (d + 1) * avg π (fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) ≤
      Sv F G2 (freshStep (fun r st' => simTree (next r) st') ℓ st) preS := by
  have hπℓ : π ℓ = none := (R.none_iff ℓ).1 hℓ
  rw [avg_fresh π ℓ hπℓ, Sv_freshStep]
  set f : (Fin n ≃ Wt G2) → ℝ≥0∞ := fun β => Tv F (oracle (Gb G2 β))
        (QueryTree.ask (Query.randomNeighbor ℓ) next) preL with hf
  set rec : Reply n → St n → Pg n := fun r st' => simTree (next r) st' with hrec
  set B0 := Sv F G2 (stepAt rec (Sum.inr st.np)
        ⟨Function.update st.π ℓ (some (Sum.inr st.np)), st.nc, st.np + 1⟩) preS with hB0
  set k1 : Fin n → Pg n := fun a => stepAt rec (Sum.inl (st.nc, a))
        ⟨Function.update st.π ℓ (some (Sum.inl (st.nc, a))), st.nc + 1, st.np⟩ with hk1
  set k2 : ℕ → Fin n → Pg n := fun js a => if findL st.π (Sum.inl (js, a)) = none then
          stepAt rec (Sum.inl (js, a)) ⟨Function.update st.π ℓ (some (Sum.inl (js, a))), st.nc, st.np⟩
          else Prog.ret () with hk2
  set B1 := Sv F G2 (edgeThen k1) preS with hB1
  set B2 := Sv F G2 (if h : 0 < st.nc then
      Prog.rand ℕ (PMF.uniformOfFinset (Finset.range st.nc) ⟨0, by simpa using h⟩) fun js =>
        edgeThen (k2 js) else Prog.ret ()) preS with hB2
  set S1 : Fin n × Fin n → ℝ≥0∞ := fun e =>
    Sv F G2 (k1 e.1) (preS ++ [(Query.randomEdge, Reply.edge e.1 e.2)]) with hS1
  set S2 : ℕ → Fin n × Fin n → ℝ≥0∞ := fun js e =>
    Sv F G2 (k2 js e.1) (preS ++ [(Query.randomEdge, Reply.edge e.1 e.2)]) with hS2
  set u := (unusedW π).card with hu_def
  have hu1 := unused_ge G2 R
  have hdlt := dsz_lt st ℓ hℓ
  have hu : 1 ≤ u := by omega
  have hterm : ∀ x ∈ unusedW π, c1 h0 q ^ d * avg (Function.update π ℓ (some x)) f ≤
      PhiF G2 B0 S1 S2 κc st.nc x := by
    intro x hx
    rcases x with ⟨j, v⟩ | p
    · obtain ⟨b, hb⟩ := (mem_V2 G2).1 v.2
      simp only [PhiF]
      by_cases ht : ∃ js < st.nc, κc js = j.val
      · obtain ⟨js, hjs, hκ⟩ := ht
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (Finset.single_le_sum (f := fun js' => if κc js' = j.val then
          (∑ b, if G2.Adj v.val b then S2 js' (v.val, b) else 0) else 0)
          (fun _ _ => bot_le) (Finset.mem_range.2 hjs))
        simp only [if_pos hκ]
        refine le_trans ?_ (Finset.single_le_sum (f := fun b => if G2.Adj v.val b then
          S2 js (v.val, b) else 0) (fun _ _ => bot_le) (Finset.mem_univ b))
        simp only [if_pos hb]
        exact FC_old F G2 h0 q d next IH hall st π preS preL κc κp R hsz ℓ hℓ j js hjs hκ v hx b
      · push Not at ht
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (Finset.single_le_sum (f := fun b => if G2.Adj v.val b then
          S1 (v.val, b) else 0) (fun _ _ => bot_le) (Finset.mem_univ b))
        simp only [if_pos hb]
        exact FC_new F G2 h0 q d next IH hall st π preS preL κc κp R hsz ℓ hℓ j ht v b
    · exact FC_pad F G2 h0 q d next IH hall st π preS preL κc κp R hsz ℓ hℓ p hx
  have hB2le : (∑ js ∈ Finset.range st.nc, Sv F G2 (edgeThen (k2 js)) preS) ≤
      (st.nc : ℝ≥0∞) * B2 := by
    by_cases hnc : 0 < st.nc
    · rw [hB2, dif_pos hnc]
      have e := Sv_rand_range F G2 (fun js => edgeThen (k2 js)) st.nc ⟨0, by simpa using hnc⟩ preS
      refine le_of_eq ?_
      refine Eq.trans ?_ (congrArg (fun x => (st.nc : ℝ≥0∞) * x) e.symm)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun js _ => ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hnc.ne')
        (ENNReal.natCast_ne_top _), one_mul]
    · have : st.nc = 0 := by omega
      rw [this]; simp
  have hsum : (∑ x, PhiF G2 B0 S1 S2 κc st.nc x) ≤ (Pc G2 : ℝ≥0∞) * B0 +
      ((Mc G2 * (orientedEdges G2).card : ℕ) : ℝ≥0∞) * B1 +
      ((st.nc * (orientedEdges G2).card : ℕ) : ℝ≥0∞) * B2 := by
    refine le_trans (sum_PhiF G2 B0 S1 S2 κc st.nc) ?_
    have e1 : (∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then S1 e else 0) =
        ((orientedEdges G2).card : ℝ≥0∞) * B1 := sum_edgeThen F G2 hG k1 preS
    have e2 : ∀ js, (∑ e : Fin n × Fin n, if G2.Adj e.1 e.2 then S2 js e else 0) =
        ((orientedEdges G2).card : ℝ≥0∞) * Sv F G2 (edgeThen (k2 js)) preS :=
      fun js => sum_edgeThen F G2 hG (k2 js) preS
    rw [e1]
    simp only [e2]
    rw [← Finset.mul_sum]
    push_cast
    have h3 : ((orientedEdges G2).card : ℝ≥0∞) *
        ∑ js ∈ Finset.range st.nc, Sv F G2 (edgeThen (k2 js)) preS ≤
        ((orientedEdges G2).card : ℝ≥0∞) * ((st.nc : ℝ≥0∞) * B2) := by gcongr
    calc _ ≤ (Pc G2 : ℝ≥0∞) * B0 + (Mc G2 : ℝ≥0∞) * (((orientedEdges G2).card : ℝ≥0∞) * B1) +
          ((orientedEdges G2).card : ℝ≥0∞) * ((st.nc : ℝ≥0∞) * B2) := add_le_add_right h3 _
      _ = _ := by ring
  have hV : (V2 G2).card ≤ n := by
    calc (V2 G2).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  obtain ⟨k0, k1', k2'⟩ := nat_bounds n u (dsz st) st.nc (V2 G2).card (Mc G2) (Pc G2)
    (orientedEdges G2).card h0 q hu (by omega) (by omega) (by have := R.r8; omega) hO hV
    (Nat.div_mul_le_self _ _) (by unfold Pc; omega)
  calc c1 h0 q ^ (d + 1) * ∑ x ∈ unusedW π, ((u : ℝ≥0∞))⁻¹ * avg (Function.update π ℓ (some x)) f
      = c1 h0 q * (u : ℝ≥0∞)⁻¹ *
          ∑ x ∈ unusedW π, c1 h0 q ^ d * avg (Function.update π ℓ (some x)) f := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ ≤ c1 h0 q * (u : ℝ≥0∞)⁻¹ * ∑ x ∈ unusedW π, PhiF G2 B0 S1 S2 κc st.nc x := by
        gcongr with x hx
        exact hterm x hx
    _ ≤ c1 h0 q * (u : ℝ≥0∞)⁻¹ * ∑ x, PhiF G2 B0 S1 S2 κc st.nc x := by
        gcongr
        exact Finset.subset_univ _
    _ ≤ c1 h0 q * (u : ℝ≥0∞)⁻¹ * ((Pc G2 : ℝ≥0∞) * B0 +
          ((Mc G2 * (orientedEdges G2).card : ℕ) : ℝ≥0∞) * B1 +
          ((st.nc * (orientedEdges G2).card : ℕ) : ℝ≥0∞) * B2) := by gcongr
    _ = (c1 h0 q * (u : ℝ≥0∞)⁻¹ * (Pc G2 : ℕ)) * B0 +
          (c1 h0 q * (u : ℝ≥0∞)⁻¹ * ((Mc G2 * (orientedEdges G2).card : ℕ) : ℝ≥0∞)) * B1 +
          (c1 h0 q * (u : ℝ≥0∞)⁻¹ * ((st.nc * (orientedEdges G2).card : ℕ) : ℝ≥0∞)) * B2 := by
        ring
    _ ≤ 3⁻¹ * B0 + 3⁻¹ * B1 + 3⁻¹ * B2 := by
        gcongr
        · exact coef h0 q _ u hu k0
        · exact coef h0 q _ u hu k1'
        · exact coef h0 q _ u hu k2'
theorem claim (hF : ∀ H ∈ F, EligiblePattern H) (hG : ∃ a b, G2.Adj a b)
    (hO : (orientedEdges G2).card ≤ 2 * h0 * (V2 G2).card) {d : ℕ}
    (τ : QueryTree (Query n) (Reply n) d) :
    ∀ (st : St n) (π : Fin n → Option (Wt G2)) (preS preL : List (Query n × Reply n)),
      AllowedTree false τ → (∃ κc κp, RelK G2 κc κp st π preS preL) →
      dsz st + 2 * d ≤ 2 * q →
      c1 h0 q ^ d * avg π (fun β => Tv F (oracle (Gb G2 β)) τ preL) ≤
        Sv F G2 (simTree τ st) preS := by
  induction τ with
  | stop b =>
    intro st π preS preL _ hR _
    obtain ⟨κc, κp, R⟩ := hR
    simp only [simTree]
    rw [Sv_ret]
    simp only [Tv_stop]
    by_cases hD : Disc F (observedGraph preL)
    · rw [if_pos (R.disc hF hD)]
      simp only [if_pos hD]
      calc _ ≤ 1 * 1 := mul_le_mul' (c1_pow_le h0 q _) (avg_const_le _ _)
        _ = 1 := one_mul 1
    · simp only [if_neg hD]
      calc c1 h0 q ^ _ * avg π (fun _ => 0) ≤ c1 h0 q ^ _ * 0 := by
            gcongr; exact avg_const_le _ _
        _ = 0 := mul_zero _
        _ ≤ _ := bot_le
  | @ask d a next ih =>
    intro st π preS preL hA hR hsz
    obtain ⟨κc, κp, R⟩ := hR
    rcases a with _ | ℓ
    · exact absurd (hA.1 rfl) (by simp)
    · have hall : ∀ r, AllowedTree false (next r) := hA.2
      have IH : IHP F G2 h0 q d next := fun r st π preS preL h1 h2 h3 =>
        ih r st π preS preL h1 h2 h3
      simp only [simTree]
      split
      · rename_i xs hxs
        have hc : c1 h0 q ≤ 1 := by simpa using c1_pow_le h0 q 1
        calc c1 h0 q ^ (d + 1) * avg π (fun β => Tv F (oracle (Gb G2 β))
              (QueryTree.ask (Query.randomNeighbor ℓ) next) preL)
            ≤ c1 h0 q ^ d * avg π (fun β => Tv F (oracle (Gb G2 β))
              (QueryTree.ask (Query.randomNeighbor ℓ) next) preL) := by
              refine mul_le_mul' ?_ le_rfl
              rw [pow_succ]
              exact mul_le_of_le_one_right bot_le hc
          _ ≤ _ := AC F G2 h0 q d next IH hall st π preS preL κc κp R (by omega) ℓ xs hxs
      · rename_i hxs
        exact FC F G2 h0 q hG hO d next IH hall st π preS preL κc κp R (by omega) ℓ hxs
end Main
section OneSidedSub
variable {n : ℕ}
lemma obs_single_adj (G : SimpleGraph (Fin n)) (a : Query n) (r : Reply n)
    (hr : r ∈ (oracle G a).support) (x y : Fin n) (h : s(x, y) ∈ observedEdges [(a, r)]) :
    G.Adj x y := by
  simp only [observedEdges, List.mem_singleton, Set.mem_setOf_eq] at h
  obtain ⟨a', r', hx, h⟩ := h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have hs := oracle_support G a' r' hr
  rcases h with ⟨u, v, hr', he⟩ | ⟨v, w, ha, hr', he⟩
  · have hadj := (hs.1 u v hr').2
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · obtain ⟨v', hv', hadj⟩ := hs.2.1 w hr'
    rw [ha] at hv'; cases hv'
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
lemma observedGraph_adj (t : List (Query n × Reply n)) (x y : Fin n) :
    (observedGraph t).Adj x y ↔ s(x, y) ∈ observedEdges t ∧ x ≠ y := by
  unfold observedGraph
  rw [SimpleGraph.fromEdgeSet_adj]
lemma exec_obs_le (G : SimpleGraph (Fin n)) {d : ℕ} (τ : QueryTree (Query n) (Reply n) d) :
    ∀ out ∈ (executeTree (oracle G) τ).support, ∀ x y,
      s(x, y) ∈ observedEdges out.2 → G.Adj x y := by
  induction τ with
  | stop b =>
    intro out hout x y h
    simp only [executeTree, PMF.support_pure, Set.mem_singleton_iff] at hout
    subst hout
    simp [observedEdges] at h
  | ask a next ih =>
    intro out hout x y h
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hout
    obtain ⟨r, hr, out', hout', rfl⟩ := hout
    simp only at h
    rw [observedEdges_cons] at h
    rcases h with h | h
    · exact obs_single_adj G a r hr x y h
    · exact ih r out' hout' x y h
lemma oracle_pos_transfer (G G0 : SimpleGraph (Fin n)) (hle : G0 ≤ G) (a : Query n)
    (r : Reply n) (hr : r ∈ (oracle G a).support)
    (hobs : ∀ x y, s(x, y) ∈ observedEdges [(a, r)] → G0.Adj x y) :
    r ∈ (oracle G0 a).support := by
  classical
  have hs := oracle_support G a r hr
  rw [PMF.mem_support_iff]
  rcases r with _ | _ | w | ⟨u, w⟩
  · 
    obtain ⟨rfl, hG⟩ := hs.2.2.2 rfl
    rw [oracle_noEdge_apply, if_pos]
    · exact one_ne_zero
    · have : G0 = ⊥ := le_bot_iff.1 (hG ▸ hle)
      subst this
      unfold edges; simp
  · 
    obtain ⟨v, rfl, hv⟩ := hs.2.2.1 rfl
    rw [oracle_isolated_apply, if_pos]
    · exact one_ne_zero
    · unfold deg
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
      intro w hw; exact hv w (hle hw)
  · 
    obtain ⟨v, rfl, hv⟩ := hs.2.1 w rfl
    have h0 : G0.Adj v w := hobs v w (obs_nbr_mem v w)
    rw [oracle_neighbor_apply, if_pos h0]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  · 
    obtain ⟨rfl, hv⟩ := hs.1 u w rfl
    have h0 : G0.Adj u w := hobs u w (by
      simp only [observedEdges, List.mem_singleton, Set.mem_setOf_eq]
      exact ⟨_, _, rfl, Or.inl ⟨u, w, rfl, rfl⟩⟩)
    rw [oracle_edge_apply, if_pos h0]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
lemma exec_transfer (G G0 : SimpleGraph (Fin n)) (hle : G0 ≤ G) {d : ℕ}
    (τ : QueryTree (Query n) (Reply n) d) :
    ∀ out ∈ (executeTree (oracle G) τ).support,
      (∀ x y, s(x, y) ∈ observedEdges out.2 → G0.Adj x y) →
      out ∈ (executeTree (oracle G0) τ).support := by
  induction τ with
  | stop b =>
    intro out hout _
    simpa [executeTree] using hout
  | ask a next ih =>
    intro out hout hobs
    simp only [executeTree, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hout ⊢
    obtain ⟨r, hr, out', hout', rfl⟩ := hout
    refine ⟨r, oracle_pos_transfer G G0 hle a r hr (fun x y h => hobs x y (by
        show s(x, y) ∈ observedEdges ((a, r) :: out'.2)
        rw [observedEdges_cons]; exact Or.inl h)),
      out', ih r out' hout' (fun x y h => hobs x y (by
        show s(x, y) ∈ observedEdges ((a, r) :: out'.2)
        rw [observedEdges_cons]; exact Or.inr h)), rfl⟩
theorem reject_le_disc_sub {q : ℕ} (F : Finset Pattern) (A : Policy n q)
    (G : SimpleGraph (Fin n))
    (hfree : ∀ G' : SimpleGraph (Fin n), G' ≤ G → Free F G' → acceptProbability A G' = 1) :
    1 - acceptProbability A G ≤
      (prob (run A G) (fun out => Disc F (observedGraph out.2))).toReal := by
  unfold acceptProbability
  rw [eventProbability_eq]
  have key : prob (run A G) (fun out => ¬ out.1 = true) ≤
      prob (run A G) (fun out => Disc F (observedGraph out.2)) := by
    refine prob_mono_support _ fun out hout hrej => ?_
    by_contra hnd
    unfold run executePolicy at hout
    rw [PMF.mem_support_bind_iff] at hout
    obtain ⟨τ, hτ, hout⟩ := hout
    set G0 := observedGraph out.2 with hG0
    have hle : G0 ≤ G := by
      intro x y hxy
      rw [hG0, observedGraph_adj] at hxy
      exact exec_obs_le G τ out hout x y hxy.1
    have hacc := hfree G0 hle ((free_iff_not_disc F G0).2 hnd)
    unfold acceptProbability at hacc
    rw [eventProbability_eq] at hacc
    have h1 : prob (run A G0) (fun out => out.1 = true) = 1 := by
      have hne := prob_ne_top (run A G0) (fun out => out.1 = true)
      have := (ENNReal.toReal_eq_one_iff _).1 hacc
      exact this
    have hin : out ∈ (run A G0).support := by
      unfold run executePolicy
      rw [PMF.mem_support_bind_iff]
      refine ⟨τ, hτ, exec_transfer G G0 hle τ out hout fun x y h => ?_⟩
      rw [hG0, observedGraph_adj]
      exact ⟨h, (exec_obs_le G τ out hout x y h).ne⟩
    have h2 := prob_not (run A G0) (fun out => out.1 = true)
    rw [h1, tsub_self] at h2
    have h3 : (run A G0) out = 0 := by
      have : (run A G0) out ≤ prob (run A G0) (fun out => ¬ out.1 = true) := by
        unfold prob
        rw [PMF.toOuterMeasure_apply]
        refine le_trans ?_ (ENNReal.le_tsum out)
        simp [Set.indicator, hrej]
      rw [h2] at this
      exact le_antisymm this bot_le
    exact (PMF.mem_support_iff _ _).1 hin h3
  have hnot := prob_not (run A G) (fun out => out.1 = true)
  rw [hnot] at key
  have hle1 := prob_le_one (run A G) (fun out => out.1 = true)
  rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top]
  exact ENNReal.toReal_mono (prob_ne_top _ _) key
end OneSidedSub
section GraphFacts
variable {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
lemma copyUnion_adj_of (C : Finset (Appearance H G)) (c : Appearance H G) (hc : c ∈ C)
    {a b : Fin H.order} (h : H.graph.Adj a b) : (copyUnion C).Adj (c a) (c b) := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨c, hc, (mem_copyEdges c _).2 ⟨a, b, h, rfl⟩⟩, fun e => h.ne (c.injective e)⟩
lemma copyUnion_adj_imp (C : Finset (Appearance H G)) {x y : Fin n}
    (h : (copyUnion C).Adj x y) :
    ∃ c ∈ C, ∃ a b, H.graph.Adj a b ∧ s(x, y) = s(c a, c b) := by
  unfold copyUnion at h
  rw [SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨c, hc, he⟩, _⟩ := h
  obtain ⟨a, b, hab, he⟩ := (mem_copyEdges c _).1 he
  exact ⟨c, hc, a, b, hab, he⟩
lemma card_V2_le (C : Finset (Appearance H G)) :
    (V2 (copyUnion C)).card ≤ C.card * H.order := by
  classical
  have hsub : V2 (copyUnion C) ⊆ C.biUnion (fun c => Finset.univ.image c) := by
    intro v hv
    obtain ⟨w, hw⟩ := (mem_V2 _).1 hv
    obtain ⟨c, hc, a, b, _, he⟩ := copyUnion_adj_imp C hw
    rw [Finset.mem_biUnion]
    refine ⟨c, hc, ?_⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    · rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  calc (V2 (copyUnion C)).card ≤ (C.biUnion (fun c => Finset.univ.image c)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, (Finset.univ.image c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, H.order := by
        refine Finset.sum_le_sum fun c _ => ?_
        calc (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin H.order)).card :=
              Finset.card_image_le
          _ = H.order := by simp
    _ = C.card * H.order := by rw [Finset.sum_const, smul_eq_mul]
lemma order_le (hH : EligiblePattern H) : H.order ≤ (edges H.graph).card + 1 := by
  classical
  have := hH.1.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  convert this using 2
  unfold edges
  rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
lemma exists_adj_copyUnion (C : Finset (Appearance H G)) (hne : C.Nonempty)
    (hH : EligiblePattern H) : ∃ a b, (copyUnion C).Adj a b := by
  obtain ⟨c, hc⟩ := hne
  have hpos : 0 < H.order := by
    rcases Nat.eq_zero_or_pos H.order with h | h
    · have := order_le hH
      exfalso
      obtain ⟨e, he⟩ := Finset.card_pos.1 hH.2
      induction e using Sym2.ind with
      | _ x y => exact absurd x.2 (by omega)
    · exact h
  obtain ⟨b, hb⟩ := exists_adj_of_eligible H hH ⟨0, hpos⟩
  exact ⟨_, _, copyUnion_adj_of C c hc hb⟩
lemma mem_V2_copy (C : Finset (Appearance H G)) (hH : EligiblePattern H) (c : Appearance H G)
    (hc : c ∈ C) (a : Fin H.order) : c a ∈ V2 (copyUnion C) := by
  obtain ⟨b, hb⟩ := exists_adj_of_eligible H hH a
  exact mem_V2_of_adj' _ (copyUnion_adj_of C c hc hb)
lemma Gb_degenerate (G2 : SimpleGraph (Fin n)) (h0 : ℕ) (hdeg : HadwigerConj.IsDegenerate G2 h0)
    (β : Fin n ≃ Wt G2) : HadwigerConj.IsDegenerate (Gb G2 β) h0 := by
  intro S hS
  by_cases hp : ∃ ℓ ∈ S, ∃ p, β ℓ = Sum.inr p
  · obtain ⟨ℓ, hℓ, p, hβ⟩ := hp
    refine ⟨ℓ, hℓ, ?_⟩
    have : (Gb G2 β).neighborSet ℓ ∩ S = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h
      rw [Gb_adj, hβ] at h
      exact absurd h (Gw_not_adj_inr G2 p _)
    rw [this, Set.ncard_empty]; exact Nat.zero_le _
  · push Not at hp
    obtain ⟨ℓ0, hℓ0⟩ := hS
    obtain ⟨⟨j, v0⟩, hj⟩ : ∃ jv, β ℓ0 = Sum.inl jv := by
      rcases h : β ℓ0 with jv | p
      · exact ⟨jv, rfl⟩
      · exact absurd h (hp ℓ0 hℓ0 p)
    set T : Set (Fin n) := {v | ∃ hv : v ∈ V2 G2, β.symm (Sum.inl (j, ⟨v, hv⟩)) ∈ S} with hTdef
    have hT : T.Nonempty := ⟨v0.val, v0.2, by rw [← hj, Equiv.symm_apply_apply]; exact hℓ0⟩
    obtain ⟨v, ⟨hv, hvS⟩, hdeg'⟩ := hdeg T hT
    refine ⟨_, hvS, ?_⟩
    let proj : Fin n → Fin n := fun x =>
      Sum.elim (fun jw : Fin (Mc G2) × V2s G2 => jw.2.val) (fun _ => v) (β x)
    have hadj : ∀ x, (Gb G2 β).Adj (β.symm (Sum.inl (j, ⟨v, hv⟩))) x →
        ∃ w : V2s G2, β x = Sum.inl (j, w) ∧ G2.Adj v w.val := by
      intro x hx
      rw [Gb_adj, Equiv.apply_symm_apply] at hx
      rcases hb : β x with ⟨j', w⟩ | p
      · rw [hb, Gw_adj_inl] at hx
        obtain ⟨rfl, h2⟩ := hx
        exact ⟨w, rfl, h2⟩
      · rw [hb] at hx; exact hx.elim
    refine le_trans (Set.ncard_le_ncard_of_injOn proj ?_ ?_ (Set.toFinite _)) hdeg'
    · rintro x ⟨hx, hxS⟩
      obtain ⟨w, hw, hvw⟩ := hadj x hx
      simp only [proj, hw, Sum.elim_inl]
      refine ⟨hvw, w.2, ?_⟩
      rw [← hw, Equiv.symm_apply_apply]; exact hxS
    · rintro x1 ⟨hx1, _⟩ x2 ⟨hx2, _⟩ he
      obtain ⟨w1, hw1, _⟩ := hadj x1 hx1
      obtain ⟨w2, hw2, _⟩ := hadj x2 hx2
      simp only [proj, hw1, hw2, Sum.elim_inl] at he
      have : w1 = w2 := Subtype.ext he
      subst this
      exact β.injective (hw1.trans hw2.symm)
lemma order_pos (hH : EligiblePattern H) : 0 < H.order := by
  rcases Nat.eq_zero_or_pos H.order with h | h
  · exfalso
    obtain ⟨e, he⟩ := Finset.card_pos.1 hH.2
    induction e using Sym2.ind with
    | _ x y => exact absurd x.2 (by omega)
  · exact h
noncomputable def blowCopy (C : Finset (Appearance H G)) (hH : EligiblePattern H)
    (β : Fin n ≃ Wt (copyUnion C)) (x : {c // c ∈ C} × Fin (Mc (copyUnion C))) :
    Appearance H (Gb (copyUnion C) β) :=
  ⟨⟨fun a => β.symm (Sum.inl (x.2, ⟨x.1.1 a, mem_V2_copy C hH x.1.1 x.1.2 a⟩)), fun {a b} h => by
    rw [Gb_adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Gw_adj_inl]
    exact ⟨rfl, copyUnion_adj_of C _ x.1.2 h⟩⟩, fun a b h => by
    have h' := β.symm.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq, true_and] at h'
    exact x.1.1.injective h'⟩
lemma blowCopy_apply (C : Finset (Appearance H G)) (hH : EligiblePattern H)
    (β : Fin n ≃ Wt (copyUnion C)) (x : {c // c ∈ C} × Fin (Mc (copyUnion C))) (a : Fin H.order) :
    blowCopy C hH β x a =
      β.symm (Sum.inl (x.2, ⟨x.1.1 a, mem_V2_copy C hH x.1.1 x.1.2 a⟩)) := rfl
lemma blow_disjoint (C : Finset (Appearance H G)) (hH : EligiblePattern H) (hdis : EdgeDisjoint C)
    (β : Fin n ≃ Wt (copyUnion C)) (x y : {c // c ∈ C} × Fin (Mc (copyUnion C)))
    (hxy : x ≠ y) :
    Disjoint (copyEdges (blowCopy C hH β x)) (copyEdges (blowCopy C hH β y)) := by
  rw [Finset.disjoint_left]
  intro e hex hey
  obtain ⟨a, b, hab, rfl⟩ := (mem_copyEdges _ _).1 hex
  obtain ⟨a', b', hab', he⟩ := (mem_copyEdges _ _).1 hey
  simp only [blowCopy_apply] at he
  have key : x.2 = y.2 ∧ s(x.1.1 a, x.1.1 b) = s(y.1.1 a', y.1.1 b') := by
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := β.symm.injective h1
      have h2' := β.symm.injective h2
      simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h1' h2'
      exact ⟨h1'.1, by rw [h1'.2, h2'.2]⟩
    · have h1' := β.symm.injective h1
      have h2' := β.symm.injective h2
      simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h1' h2'
      exact ⟨h1'.1, by rw [h1'.2, h2'.2, Sym2.eq_swap]⟩
  have hc : x.1.1 ≠ y.1.1 := by
    intro hc
    exact hxy (Prod.ext (Subtype.ext hc) key.1)
  have := hdis x.1.1 x.1.2 y.1.1 y.1.2 hc
  rw [Finset.disjoint_left] at this
  exact this ((mem_copyEdges _ _).2 ⟨a, b, hab, rfl⟩)
    ((mem_copyEdges _ _).2 ⟨a', b', hab', key.2⟩)
lemma blow_nonempty (C : Finset (Appearance H G)) (hH : EligiblePattern H)
    (β : Fin n ≃ Wt (copyUnion C)) (x : {c // c ∈ C} × Fin (Mc (copyUnion C))) :
    (copyEdges (blowCopy C hH β x)).Nonempty := by
  obtain ⟨b, hb⟩ := exists_adj_of_eligible H hH ⟨0, order_pos hH⟩
  exact ⟨_, (mem_copyEdges _ _).2 ⟨_, b, hb, rfl⟩⟩
lemma Gb_far (F : Finset Pattern) (k : ℕ) (hHk : AdmissiblePattern H k) (hHF : H ∈ F)
    (C : Finset (Appearance H G)) (hne : C.Nonempty) (hdis : EdgeDisjoint C)
    (β : Fin n ≃ Wt (copyUnion C)) :
    VertexFar F (1 / (2 * ((k : ℝ) + 1))) (Gb (copyUnion C) β) := by
  classical
  have hH := hHk.1
  set Cb : Finset (Appearance H (Gb (copyUnion C) β)) := Finset.univ.image (blowCopy C hH β) with hCb
  have hinj : Function.Injective (blowCopy C hH β) := by
    intro x y h
    by_contra hxy
    have hd := blow_disjoint C hH hdis β x y hxy
    rw [h, disjoint_self, Finset.bot_eq_empty] at hd
    have := blow_nonempty C hH β y
    rw [hd] at this
    exact Finset.not_nonempty_empty this
  have hcard : Cb.card = C.card * Mc (copyUnion C) := by
    rw [hCb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin]
  have hdisb : EdgeDisjoint Cb := by
    intro c1 hc1 c2 hc2 hne12
    rw [hCb, Finset.mem_image] at hc1 hc2
    obtain ⟨x, _, rfl⟩ := hc1
    obtain ⟨y, _, rfl⟩ := hc2
    exact blow_disjoint C hH hdis β x y (fun h => hne12 (by rw [h]))
  have hdd := le_deletionDistance F (Gb (copyUnion C) β) H hHF Cb hdisb
  unfold VertexFar
  refine lt_of_lt_of_le ?_ hdd
  rw [hcard]
  obtain ⟨a0, b0, hab0⟩ := exists_adj_copyUnion C hne hH
  have hV1 : 1 ≤ (V2 (copyUnion C)).card := Finset.card_pos.2 ⟨a0, (mem_V2 _).2 ⟨b0, hab0⟩⟩
  have hVn : (V2 (copyUnion C)).card ≤ n := by
    calc (V2 (copyUnion C)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hM1 : 1 ≤ Mc (copyUnion C) := Nat.div_pos hVn hV1
  have hlt : n < 2 * Mc (copyUnion C) * (V2 (copyUnion C)).card := by
    have h1 := Nat.div_add_mod n (V2 (copyUnion C)).card
    have h2 := Nat.mod_lt n (show 0 < (V2 (copyUnion C)).card by omega)
    have h3 : (V2 (copyUnion C)).card ≤ Mc (copyUnion C) * (V2 (copyUnion C)).card := Nat.le_mul_of_pos_left _ hM1
    unfold Mc
    unfold Mc at h3
    nlinarith
  have hVC : (V2 (copyUnion C)).card ≤ C.card * (k + 1) := by
    calc (V2 (copyUnion C)).card ≤ C.card * H.order := card_V2_le C
      _ ≤ C.card * (k + 1) := Nat.mul_le_mul_left _ ((order_le hH).trans (by
          have := hHk.2; omega))
  have hnat : n < 2 * (k + 1) * (C.card * Mc (copyUnion C)) := by
    calc n < 2 * Mc (copyUnion C) * (V2 (copyUnion C)).card := hlt
      _ ≤ 2 * Mc (copyUnion C) * (C.card * (k + 1)) := Nat.mul_le_mul_left _ hVC
      _ = 2 * (k + 1) * (C.card * Mc (copyUnion C)) := by ring
  have hreal : 1 / (2 * ((k : ℝ) + 1)) * n < (C.card * Mc (copyUnion C) : ℕ) := by
    have hk : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hk]
    have : (n : ℝ) < ((2 * (k + 1) * (C.card * Mc (copyUnion C)) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this ⊢
    linarith
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hreal
end GraphFacts
section Final
lemma degenerate_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h0 : ℕ)
    (hG : HadwigerConj.IsDegenerate G h0) (hle : G' ≤ G) : HadwigerConj.IsDegenerate G' h0 := by
  intro S hS
  obtain ⟨v, hv, hd⟩ := hG S hS
  refine ⟨v, hv, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hd⟩
  intro x ⟨hx, hxS⟩
  exact ⟨hle hx, hxS⟩
lemma relK_init {n : ℕ} (G2 : SimpleGraph (Fin n)) :
    RelK G2 id id ⟨fun _ => none, 0, 0⟩ (fun _ => none) [] [] where
  r1 := fun _ => trivial
  r2c := fun _ _ ha _ _ => absurd ha (Nat.not_lt_zero _)
  r2p := fun _ _ ha _ _ => absurd ha (Nat.not_lt_zero _)
  r3c := fun _ _ _ h => by cases h
  r3p := fun _ _ h => by cases h
  r4c := fun _ h => absurd h (Nat.not_lt_zero _)
  r4p := fun _ h => absurd h (Nat.not_lt_zero _)
  r5 := fun _ _ _ h => by cases h
  r7 := fun e he => by simp [observedEdges] at he
  r8 := Nat.zero_le _
theorem _root_.WeakGraphOracles.OneSided.W8.case2 (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (h0 : ℕ)
    (hRN : RNTestable F h0) :
    ∃ (p : ∀ n, Prog (Query n) (Reply n) Unit) (d : ℕ) (c : ℝ≥0∞), 0 < c ∧
      (∀ n, (p n).Bounded d) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Pattern), H ∈ F →
        ∀ (C : Finset (Appearance H G)), C.Nonempty → EdgeDisjoint C →
          HadwigerConj.IsDegenerate (copyUnion C) h0 →
          c ≤ prob (Prog.run (oracle (copyUnion C)) (p n))
            (fun o => Disc F (observedGraph o.2)) := by
  have hε : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨q, hq⟩ := hRN _ hε
  choose A hA using hq
  refine ⟨fun n => Prog.rand _ (A n) (fun τ => simTree τ ⟨fun _ => none, 0, 0⟩), 2 * q,
    c1 h0 q ^ q * ENNReal.ofReal (2 / 3), ?_, ?_, ?_⟩
  · refine ENNReal.mul_pos (pow_ne_zero _ ?_) ?_
    · unfold c1; exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    · exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · intro n
    exact Prog.Bounded.rand _ _ _ _ fun τ => simTree_bounded τ _
  · intro n G H hH C hne hdis hdeg
    have hHe : ∀ H' ∈ F, EligiblePattern H' := fun H' h => (hF H' h).1
    have hG := exists_adj_copyUnion C hne (hHe H hH)
    have hO : (orientedEdges (copyUnion C)).card ≤ 2 * h0 * (V2 (copyUnion C)).card := by
      rw [card_orientedEdges]
      have := degenerate_card_edges (copyUnion C) h0 hdeg (V2 (copyUnion C))
        (fun v w h => mem_V2_of_adj' _ h)
      calc 2 * (edges (copyUnion C)).card ≤ 2 * (h0 * (V2 (copyUnion C)).card) :=
            Nat.mul_le_mul_left _ this
        _ = 2 * h0 * (V2 (copyUnion C)).card := by ring
    have hprob : ∀ p : Pg n, prob (Prog.run (oracle (copyUnion C)) p)
        (fun o => Disc F (observedGraph o.2)) = Sv F (copyUnion C) p [] := by
      intro p; unfold Sv; simp only [List.nil_append]
    rw [hprob, Sv_rand]
    set π0 : Fin n → Option (Wt (copyUnion C)) := fun _ => none with hπ0
    have hExt : (Ext π0).Nonempty := by
      have e : Fin n ≃ Wt (copyUnion C) :=
        Fintype.equivOfCardEq (by rw [card_Wt, Fintype.card_fin])
      exact ⟨e, (mem_Ext π0 e).2 fun ℓ x h => by cases h⟩
    have hτ : ∀ τ ∈ (A n).support, c1 h0 q ^ q * avg π0
        (fun β => Tv F (oracle (Gb (copyUnion C) β)) τ []) ≤
        Sv F (copyUnion C) (simTree τ ⟨fun _ => none, 0, 0⟩) [] := by
      intro τ hτ
      refine claim F (copyUnion C) h0 q hHe hG hO τ _ π0 [] [] ((hA n).1 τ hτ)
        ⟨id, id, relK_init _⟩ ?_
      have : dsz (⟨fun _ => none, 0, 0⟩ : St n) = 0 := by unfold dsz; simp
      omega
    have hβ : ∀ β : Fin n ≃ Wt (copyUnion C), ENNReal.ofReal (2 / 3) ≤
        ∑' τ, (A n) τ * Tv F (oracle (Gb (copyUnion C) β)) τ [] := by
      intro β
      have hdegb := Gb_degenerate (copyUnion C) h0 hdeg β
      have hcorr := (hA n).2 (Gb (copyUnion C) β) hdegb
      have hfar := hcorr.2 (Gb_far F k (hF H hH) hH C hne hdis β)
      have hrej := reject_le_disc_sub F (A n) (Gb (copyUnion C) β)
        (fun G' hle hfree => ((hA n).2 G' (degenerate_mono h0 hdegb hle)).1 hfree)
      have heq : prob (run (A n) (Gb (copyUnion C) β)) (fun out => Disc F (observedGraph out.2)) =
          ∑' τ, (A n) τ * Tv F (oracle (Gb (copyUnion C) β)) τ [] := by
        unfold run executePolicy Tv
        rw [prob_bind]
        simp only [List.nil_append]
      rw [← heq]
      exact ENNReal.ofReal_le_of_le_toReal (by linarith)
    calc c1 h0 q ^ q * ENNReal.ofReal (2 / 3)
        = c1 h0 q ^ q * avg π0 (fun _ => ENNReal.ofReal (2 / 3)) := by
          rw [avg_const_eq π0 hExt]
      _ ≤ c1 h0 q ^ q * avg π0 (fun β =>
            ∑' τ, (A n) τ * Tv F (oracle (Gb (copyUnion C) β)) τ []) := by
          gcongr
          exact avg_mono π0 fun β _ => hβ β
      _ = ∑' τ, (A n) τ * (c1 h0 q ^ q * avg π0
            (fun β => Tv F (oracle (Gb (copyUnion C) β)) τ [])) := by
          rw [← tsum_avg, ← ENNReal.tsum_mul_left]
          congr 1; ext τ; ring
      _ ≤ ∑' τ, (A n) τ * Sv F (copyUnion C) (simTree τ ⟨fun _ => none, 0, 0⟩) [] := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          by_cases h : τ ∈ (A n).support
          · gcongr; exact hτ τ h
          · rw [(PMF.apply_eq_zero_iff _ _).2 h, zero_mul, zero_mul]
end Final
end Case2
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace OnlyIfRN
open scoped ENNReal
variable {n : ℕ}
def feed (vb : Fin n × Bool) : Reply n → Reply n
  | Reply.neighbor w => if vb.2 then Reply.edge vb.1 w else Reply.edge w vb.1
  | _ => Reply.noEdge
noncomputable def simTree (hn : 0 < n) :
    {q : ℕ} → QueryTree (Query n) (Reply n) q → Prog (Query n) (Reply n) Unit
  | _, QueryTree.stop _ => Prog.ret ()
  | _, QueryTree.ask (Query.randomNeighbor v) next =>
      Prog.ask (Query.randomNeighbor v) (fun r => simTree hn (next r))
  | _, QueryTree.ask Query.randomEdge next =>
      Prog.rand (Fin n × Bool) (@PMF.uniformOfFintype _ _ ⟨(⟨0, hn⟩, true)⟩)
        (fun vb => Prog.ask (Query.randomNeighbor vb.1) (fun r => simTree hn (next (feed vb r))))
theorem simTree_bounded (hn : 0 < n) :
    ∀ {q : ℕ} (τ : QueryTree (Query n) (Reply n) q), (simTree hn τ).Bounded q := by
  intro q τ
  induction τ with
  | stop b => exact Prog.Bounded.ret _ _
  | ask a next ih =>
    cases a with
    | randomEdge =>
      exact Prog.Bounded.rand _ _ _ _ fun vb => Prog.Bounded.ask _ _ _ fun r => ih _
    | randomNeighbor v => exact Prog.Bounded.ask _ _ _ fun r => ih r
theorem simTree_queries (hn : 0 < n) :
    ∀ {q : ℕ} (τ : QueryTree (Query n) (Reply n) q),
      (simTree hn τ).QueriesIn (fun a => a ≠ Query.randomEdge) := by
  intro q τ
  induction τ with
  | stop b => exact Prog.QueriesIn.ret _
  | ask a next ih =>
    cases a with
    | randomEdge =>
      exact Prog.QueriesIn.rand _ _ _ fun vb =>
        Prog.QueriesIn.ask _ _ (by simp) fun r => ih _
    | randomNeighbor v => exact Prog.QueriesIn.ask _ _ (by simp) fun r => ih r
lemma oracle_randomEdge_eq (G : SimpleGraph (Fin n)) (hO : (orientedEdges G).Nonempty) :
    oracle G Query.randomEdge =
      (PMF.uniformOfFinset (orientedEdges G) hO).map (fun e => Reply.edge e.1 e.2) := by
  unfold oracle orientedEdges at *
  simp only
  rw [dif_pos hO]
def IsHigh (G : SimpleGraph (Fin n)) (D : ℕ) : Reply n → Prop
  | Reply.edge u w => D < deg G u ∧ D < deg G w
  | _ => False
def Bad (G : SimpleGraph (Fin n)) (D : ℕ) (t : List (Query n × Reply n)) : Prop :=
  ∃ x ∈ t, IsHigh G D x.2
def Ev (F : Finset Pattern) (S : Set (Sym2 (Fin n))) (t : List (Query n × Reply n)) : Prop :=
  Disc F (SimpleGraph.fromEdgeSet (S ∪ observedEdges t))
lemma ev_cons (F : Finset Pattern) (S : Set (Sym2 (Fin n))) (x : Query n × Reply n)
    (t : List (Query n × Reply n)) :
    Ev F S (x :: t) ↔ Ev F (S ∪ observedEdges [x]) t := by
  unfold Ev
  rw [observedEdges_cons, Set.union_assoc]
lemma bad_cons (G : SimpleGraph (Fin n)) (D : ℕ) (x : Query n × Reply n)
    (t : List (Query n × Reply n)) : Bad G D (x :: t) ↔ IsHigh G D x.2 ∨ Bad G D t := by
  unfold Bad
  simp
lemma exec_ask {Q R : Type} (K : Q → PMF R) {q : ℕ} (a : Q) (next : R → QueryTree Q R q) :
    executeTree K (QueryTree.ask a next) =
      (K a).bind fun r => (executeTree K (next r)).map fun out => (out.1, (a, r) :: out.2) := rfl
lemma exec_stop {Q R : Type} (K : Q → PMF R) {q : ℕ} (b : Bool) :
    executeTree K (QueryTree.stop (q := q) b) = PMF.pure (b, []) := rfl
lemma prob_const {X : Type} (μ : PMF X) (P : Prop) [Decidable P] :
    prob μ (fun _ => P) = if P then 1 else 0 := by
  unfold prob
  split_ifs with h
  · simp only [h, Set.ofPred_true]
    exact (μ.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)
  · simp [h]
lemma prob_eq_tsum {X : Type} (μ : PMF X) (P : X → Prop) [DecidablePred P] :
    prob μ P = ∑' x, μ x * (if P x then 1 else 0) := by
  unfold prob
  rw [PMF.toOuterMeasure_apply]
  congr 1; ext x
  by_cases h : P x <;> simp [Set.indicator, h]
theorem bad_le (G : SimpleGraph (Fin n)) (D : ℕ) (β : ℝ≥0∞)
    (hβ : ∀ a, prob (oracle G a) (IsHigh G D) ≤ β) :
    ∀ {q : ℕ} (τ : QueryTree (Query n) (Reply n) q),
      prob (executeTree (oracle G) τ) (fun o => Bad G D o.2) ≤ q * β := by
  classical
  intro q τ
  induction τ with
  | stop b =>
    rw [exec_stop, prob_pure]
    simp [Bad]
  | @ask q a next ih =>
    rw [exec_ask, prob_bind]
    calc ∑' r, oracle G a r * prob ((executeTree (oracle G) (next r)).map
            fun out => (out.1, (a, r) :: out.2)) (fun o => Bad G D o.2)
        ≤ ∑' r, (oracle G a r * (if IsHigh G D r then 1 else 0) + oracle G a r * (q * β)) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          rw [← mul_add, prob_map]
          gcongr
          calc prob (executeTree (oracle G) (next r)) (fun o => Bad G D ((a, r) :: o.2))
              ≤ prob (executeTree (oracle G) (next r)) (fun o => IsHigh G D r ∨ Bad G D o.2) :=
                prob_mono _ fun o h => by simpa [bad_cons] using h
            _ ≤ prob (executeTree (oracle G) (next r)) (fun _ => IsHigh G D r) +
                prob (executeTree (oracle G) (next r)) (fun o => Bad G D o.2) := prob_or_le _ _ _
            _ ≤ (if IsHigh G D r then 1 else 0) + q * β := by
                rw [prob_const]; gcongr; exact ih r
      _ = prob (oracle G a) (IsHigh G D) + q * β := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, (oracle G a).tsum_coe, one_mul,
            prob_eq_tsum]
      _ ≤ β + q * β := by gcongr; exact hβ a
      _ = ((q + 1 : ℕ) : ℝ≥0∞) * β := by push_cast; ring
lemma obs_nbr (v w : Fin n) :
    observedEdges [(Query.randomNeighbor v, Reply.neighbor w)] = {s(v, w)} := by
  ext e; simp [observedEdges]
lemma obs_edge (u w : Fin n) :
    observedEdges [(Query.randomEdge, Reply.edge u w)] = {s(u, w)} := by
  ext e; simp [observedEdges]
lemma simTree_nbr (hn : 0 < n) {q : ℕ} (v : Fin n) (next : Reply n → QueryTree (Query n) (Reply n) q) :
    simTree hn (QueryTree.ask (Query.randomNeighbor v) next) =
      Prog.ask (Query.randomNeighbor v) (fun r => simTree hn (next r)) := rfl
lemma simTree_edge (hn : 0 < n) {q : ℕ} (next : Reply n → QueryTree (Query n) (Reply n) q) :
    simTree hn (QueryTree.ask Query.randomEdge next) =
      Prog.rand (Fin n × Bool) (@PMF.uniformOfFintype _ _ ⟨(⟨0, hn⟩, true)⟩)
        (fun vb => Prog.ask (Query.randomNeighbor vb.1) (fun r => simTree hn (next (feed vb r)))) := rfl
noncomputable def phi (G : SimpleGraph (Fin n)) (D : ℕ) (e : Fin n × Fin n) :
    (Fin n × Bool) × Reply n :=
  if deg G e.1 ≤ D then ((e.1, true), Reply.neighbor e.2) else ((e.2, false), Reply.neighbor e.1)
lemma phi_injective (G : SimpleGraph (Fin n)) (D : ℕ) : Function.Injective (phi G D) := by
  intro e e' h
  unfold phi at h
  split_ifs at h <;> simp_all [Prod.ext_iff]
lemma step_aux (c0 cq A X U K B : ℝ≥0∞) (h1 : c0 * A ≤ U * K) (h2 : cq * X ≤ B) :
    cq * c0 * (A * X) ≤ U * (K * B) := by
  calc cq * c0 * (A * X) = (c0 * A) * (cq * X) := by ring
    _ ≤ (U * K) * B := mul_le_mul' h1 h2
    _ = U * (K * B) := by ring
theorem sim_ge (F : Finset Pattern) (hn : 0 < n) (G : SimpleGraph (Fin n)) (D : ℕ)
    (c0 : ℝ≥0∞) (hc0 : c0 ≤ 1) (hO : (orientedEdges G).Nonempty)
    (hc : ∀ v w, G.Adj v w → deg G v ≤ D →
        c0 * ((orientedEdges G).card : ℝ≥0∞)⁻¹ ≤
          ((Fintype.card (Fin n × Bool) : ℝ≥0∞))⁻¹ * ((deg G v : ℝ≥0∞))⁻¹) :
    ∀ {q : ℕ} (τ : QueryTree (Query n) (Reply n) q) (S : Set (Sym2 (Fin n))),
      c0 ^ q * prob (executeTree (oracle G) τ) (fun o => Ev F S o.2 ∧ ¬ Bad G D o.2) ≤
        prob (Prog.run (oracle G) (simTree hn τ)) (fun o => Ev F S o.2) := by
  classical
  intro q τ
  induction τ with
  | stop b =>
    intro S
    rw [exec_stop, prob_pure]
    simp only [simTree, Prog.run_ret, prob_pure]
    split_ifs with h1 h2
    · rw [mul_one]; exact pow_le_one₀ (zero_le) hc0
    · exact absurd h1.1 h2
    · simp
    · simp
  | @ask q a next ih =>
    intro S
    have hpow : c0 ^ (q + 1) ≤ c0 ^ q := by
      rw [pow_succ]; calc c0 ^ q * c0 ≤ c0 ^ q * 1 := by gcongr
        _ = c0 ^ q := mul_one _
    cases a with
    | randomNeighbor v =>
      rw [exec_ask, prob_bind, simTree_nbr, Prog.run_ask, prob_bind, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [prob_map, prob_map, mul_left_comm]
      gcongr
      calc c0 ^ (q + 1) * prob (executeTree (oracle G) (next r))
            (fun o => Ev F S ((Query.randomNeighbor v, r) :: o.2) ∧
              ¬ Bad G D ((Query.randomNeighbor v, r) :: o.2))
          ≤ c0 ^ q * prob (executeTree (oracle G) (next r))
            (fun o => Ev F (S ∪ observedEdges [(Query.randomNeighbor v, r)]) o.2 ∧ ¬ Bad G D o.2) := by
            refine mul_le_mul' hpow ?_
            · refine prob_mono _ fun o ho => ⟨(ev_cons F S _ _).1 ho.1, fun hb => ho.2 ?_⟩
              exact (bad_cons G D _ _).2 (Or.inr hb)
        _ ≤ prob (Prog.run (oracle G) (simTree hn (next r)))
            (fun o => Ev F (S ∪ observedEdges [(Query.randomNeighbor v, r)]) o.2) := ih r _
        _ = prob (Prog.run (oracle G) (simTree hn (next r)))
            (fun o => Ev F S ((Query.randomNeighbor v, r) :: o.2)) := by
            congr 1; ext o; exact (ev_cons F S _ _).symm
    | randomEdge =>
      rw [exec_ask, oracle_randomEdge_eq G hO, PMF.bind_map, prob_bind, simTree_edge,
        Prog.run_rand, prob_bind]
      simp only [Prog.run_ask, prob_bind, Function.comp_apply, prob_map]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [← ENNReal.tsum_prod (f := fun vb r =>
        (@PMF.uniformOfFintype _ _ ⟨(⟨0, hn⟩, true)⟩) vb * (oracle G (Query.randomNeighbor vb.1) r *
          prob (Prog.run (oracle G) (simTree hn (next (feed vb r))))
            (fun o => Ev F S ((Query.randomNeighbor vb.1, r) :: o.2))))]
      refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (phi_injective G D) _)
      refine ENNReal.tsum_le_tsum fun e => ?_
      obtain ⟨u, w⟩ := e
      by_cases hadj : G.Adj u w
      swap
      · have : (PMF.uniformOfFinset (orientedEdges G) hO) (u, w) = 0 := by
          rw [PMF.uniformOfFinset_apply]
          simp [orientedEdges, hadj]
        simp [this]
      by_cases hhigh : D < deg G u ∧ D < deg G w
      · have : prob (executeTree (oracle G) (next (Reply.edge u w)))
            (fun o => Ev F S ((Query.randomEdge, Reply.edge u w) :: o.2) ∧
              ¬ Bad G D ((Query.randomEdge, Reply.edge u w) :: o.2)) = 0 := by
          refine le_antisymm (le_trans (prob_mono _ (P' := fun _ => False) fun o ho => ?_) ?_)
            (zero_le)
          · exact ho.2 ((bad_cons G D _ _).2 (Or.inl hhigh))
          · rw [prob_const]; simp
        simp [this]
      have hUO : (PMF.uniformOfFinset (orientedEdges G) hO) (u, w) =
          ((orientedEdges G).card : ℝ≥0∞)⁻¹ := by
        rw [PMF.uniformOfFinset_apply]
        simp [orientedEdges, hadj]
      have : Nonempty (Fin n × Bool) := ⟨(⟨0, hn⟩, true)⟩
      rw [hUO, PMF.uniformOfFintype_apply]
      have key : ∀ (x : Query n × Reply n), observedEdges [x] = {s(u, w)} →
          c0 ^ q * prob (executeTree (oracle G) (next (Reply.edge u w)))
            (fun o => Ev F S ((Query.randomEdge, Reply.edge u w) :: o.2) ∧
              ¬ Bad G D ((Query.randomEdge, Reply.edge u w) :: o.2)) ≤
          prob (Prog.run (oracle G) (simTree hn (next (Reply.edge u w))))
            (fun o => Ev F S (x :: o.2)) := by
        intro x hx
        calc _ ≤ c0 ^ q * prob (executeTree (oracle G) (next (Reply.edge u w)))
              (fun o => Ev F (S ∪ observedEdges [(Query.randomEdge, Reply.edge u w)]) o.2 ∧
                ¬ Bad G D o.2) := by
              gcongr
              refine prob_mono _ fun o ho => ⟨(ev_cons F S _ _).1 ho.1, fun hb => ho.2 ?_⟩
              exact (bad_cons G D _ _).2 (Or.inr hb)
          _ ≤ _ := ih _ _
          _ = _ := by
              congr 1; ext o
              simp only [ev_cons]
              rw [hx, obs_edge]
      unfold phi
      split_ifs with hdu
      · simp only at hdu
        simp only [feed, if_true]
        rw [oracle_neighbor_apply, if_pos hadj, pow_succ]
        exact step_aux _ _ _ _ _ _ _ (hc u w hadj hdu) (key _ (obs_nbr u w))
      · simp only at hdu
        have hdw : deg G w ≤ D := by
          by_contra hw; exact hhigh ⟨by omega, by omega⟩
        simp only [feed, Bool.false_eq_true, if_false]
        rw [oracle_neighbor_apply, if_pos hadj.symm, pow_succ]
        exact step_aux _ _ _ _ _ _ _ (hc w u hadj.symm hdw)
          (key _ (by rw [obs_nbr, Sym2.eq_swap]))
lemma one_le_deg {G : SimpleGraph (Fin n)} {v w : Fin n} (h : G.Adj v w) : 1 ≤ deg G v := by
  classical
  unfold deg
  exact Finset.card_pos.2 ⟨w, by simp [h]⟩
lemma sum_deg (G : SimpleGraph (Fin n)) : ∑ v, deg G v = (orientedEdges G).card := by
  classical
  unfold deg orientedEdges
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.card_filter]
lemma isDegenerate_mono {G G' : SimpleGraph (Fin n)} {h : ℕ}
    (hG : HadwigerConj.IsDegenerate G h) (hle : G' ≤ G) : HadwigerConj.IsDegenerate G' h := by
  intro S hS
  obtain ⟨v, hv, hcard⟩ := hG S hS
  refine ⟨v, hv, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hcard⟩
  intro w hw
  exact ⟨hle hw.1, hw.2⟩
def highGraph (G : SimpleGraph (Fin n)) (D : ℕ) : SimpleGraph (Fin n) where
  Adj u w := G.Adj u w ∧ D < deg G u ∧ D < deg G w
  symm := by constructor; intro u w h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by constructor; intro u h; exact G.irrefl h.1
lemma card_high_le (G : SimpleGraph (Fin n)) (h D : ℕ) (hdeg : HadwigerConj.IsDegenerate G h) :
    ((orientedEdges (highGraph G D)).card : ℝ) * (D + 1) ≤ 2 * h * (orientedEdges G).card := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun v => D < deg G v
  have hS : S.card * (D + 1) ≤ (orientedEdges G).card := by
    rw [← sum_deg]
    calc S.card * (D + 1) = S.card • (D + 1) := by simp
      _ ≤ ∑ v ∈ S, deg G v := Finset.card_nsmul_le_sum _ _ _ fun v hv => by
          simp only [S, Finset.mem_filter] at hv; omega
      _ ≤ ∑ v, deg G v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hE : (edges (highGraph G D)).card ≤ h * S.card :=
    degenerate_card_edges _ h (isDegenerate_mono hdeg fun u w (hh : (highGraph G D).Adj u w) => hh.1) S
      fun v w hvw => by simp [S, hvw.2.1]
  have h2 := card_orientedEdges (highGraph G D)
  have hS' : (S.card : ℝ) * (D + 1) ≤ (orientedEdges G).card := by exact_mod_cast hS
  have hE' : ((edges (highGraph G D)).card : ℝ) ≤ h * S.card := by exact_mod_cast hE
  rw [h2]; push_cast
  nlinarith [(by positivity : (0:ℝ) ≤ h)]
lemma prob_high_le (G : SimpleGraph (Fin n)) (h D : ℕ) (hdeg : HadwigerConj.IsDegenerate G h)
    (a : Query n) : prob (oracle G a) (IsHigh G D) ≤ ENNReal.ofReal (2 * h / (D + 1)) := by
  classical
  by_cases hO : (orientedEdges G).Nonempty
  swap
  · refine le_trans (prob_mono_support _ (P' := fun _ => False) fun r hr hh => ?_) (by simp [prob_const])
    cases r with
    | edge u w =>
      obtain ⟨-, hadj⟩ := (oracle_support G a _ hr).1 u w rfl
      exact hO ⟨(u, w), by simp [orientedEdges, hadj]⟩
    | _ => exact hh
  cases a with
  | randomNeighbor v =>
    refine le_trans (prob_mono_support _ (P' := fun _ => False) fun r hr hh => ?_) (by simp [prob_const])
    cases r with
    | edge u w => exact absurd ((oracle_support G _ _ hr).1 u w rfl).1 (by simp)
    | _ => exact hh
  | randomEdge =>
    rw [oracle_randomEdge_eq G hO, prob_map]
    unfold prob
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    refine ENNReal.div_le_of_le_mul ?_
    have hsub : {x ∈ orientedEdges G | x ∈ {x : Fin n × Fin n | IsHigh G D (Reply.edge x.1 x.2)}}
        ⊆ orientedEdges (highGraph G D) := by
      intro e he
      simp only [orientedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.1, he.2⟩
    have hc := card_high_le G h D hdeg
    have hpos : (0 : ℝ) < D + 1 := by positivity
    calc (({x ∈ orientedEdges G | x ∈ {x : Fin n × Fin n | IsHigh G D (Reply.edge x.1 x.2)}}.card : ℕ)
          : ℝ≥0∞) ≤ (orientedEdges (highGraph G D)).card := by exact_mod_cast Finset.card_le_card hsub
      _ = ENNReal.ofReal ((orientedEdges (highGraph G D)).card) := (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (2 * h / (D + 1) * (orientedEdges G).card) := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      _ = ENNReal.ofReal (2 * h / (D + 1)) * (orientedEdges G).card := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
lemma inv_nat_eq (m : ℕ) (hm : 0 < m) : ((m : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hm), ENNReal.ofReal_natCast]
theorem round_bound (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (h h' : ℕ) (hhh' : h ≤ h') (hh'1 : 1 ≤ h') (q : ℕ) (A : Policy n q)
    (hA : Correct F (ε / h') true (fun _ => True) EdgeFar A) (G : SimpleGraph (Fin n))
    (hdeg : HadwigerConj.IsDegenerate G h) (hfar : VertexFar F ε G) :
    ENNReal.ofReal ((min ε 1 / (((12 * h' * q : ℕ) : ℝ) + 1)) ^ q / 2) ≤
      prob (Prog.run (oracle G) (Prog.rand _ A (fun τ => simTree hn τ)))
        (fun o => Disc F (observedGraph o.2)) := by
  classical
  set D : ℕ := 12 * h' * q with hD
  set e1 : ℝ := min ε 1 with he1
  have he1p : 0 < e1 := lt_min hε one_pos
  have he1ε : e1 ≤ ε := min_le_left _ _
  have he11 : e1 ≤ 1 := min_le_right _ _
  have hDr : (D : ℝ) = 12 * h' * q := by rw [hD]; push_cast; ring
  have hdF := deletionDistance_le_card F k hF G
  have hEreal : ε * n < (edges G).card := by
    have h1 : ENNReal.ofReal (ε * n) < ((edges G).card : ℝ≥0∞) := lt_of_lt_of_le hfar hdF
    rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (by simp)] at h1
    simpa using h1
  have hEpos : 0 < (edges G).card := by
    have : (0:ℝ) < (edges G).card := lt_of_le_of_lt (by positivity) hEreal
    exact_mod_cast this
  have hO : (orientedEdges G).Nonempty := by
    rw [← Finset.card_pos, card_orientedEdges]; omega
  have hEhn : ((edges G).card : ℝ) ≤ h * n := by
    have := degenerate_card_edges G h hdeg Finset.univ (fun v w _ => Finset.mem_univ v)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hh' : (1:ℝ) ≤ h' := by exact_mod_cast hh'1
  have hhr : (h:ℝ) ≤ h' := by exact_mod_cast hhh'
  have hfar' : EdgeFar F (ε / h') G := by
    unfold EdgeFar
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hfar
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have a1 := mul_le_mul_of_nonneg_left hEhn hε.le
    have a2 : (h:ℝ) * n ≤ h' * n := mul_le_mul_of_nonneg_right hhr (by positivity)
    have a3 := mul_le_mul_of_nonneg_left a2 hε.le
    nlinarith
  have hrej := (hA.2 G trivial).2 hfar'
  have hfree : ∀ G' : SimpleGraph (Fin n), Free F G' → acceptProbability A G' = 1 :=
    fun G' hG' => (hA.2 G' trivial).1 hG'
  have hdisc := reject_le_disc F A hfree G
  have hevE : ∀ t : List (Query n × Reply n), Disc F (observedGraph t) ↔ Ev F ∅ t := by
    intro t; simp [Ev, observedGraph]
  set μ := A.bind (executeTree (oracle G)) with hμ
  have hP : ENNReal.ofReal (2/3) ≤ prob μ (fun o => Ev F ∅ o.2) := by
    apply ENNReal.ofReal_le_of_le_toReal
    have : run A G = μ := rfl
    rw [this] at hdisc
    simp only [hevE] at hdisc
    linarith
  have hβ := prob_high_le G h D hdeg
  have hBad : prob μ (fun o => Bad G D o.2) ≤ ENNReal.ofReal (1/6) := by
    refine prob_bind_le _ _ _ _ fun τ _ => le_trans (bad_le G D _ hβ τ) ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_div_assoc', div_le_iff₀ (by positivity), hDr]
    nlinarith [(by positivity : (0:ℝ) ≤ q), (by positivity : (0:ℝ) ≤ h)]
  have hP1 : ENNReal.ofReal (1/2) ≤ prob μ (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2) := by
    have h1 : prob μ (fun o => Ev F ∅ o.2) ≤
        prob μ (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2) + prob μ (fun o => Bad G D o.2) :=
      le_trans (prob_mono μ (P := fun o => Ev F ∅ o.2)
        (P' := fun o => (Ev F ∅ o.2 ∧ ¬ Bad G D o.2) ∨ Bad G D o.2)
        fun o ho => (em (Bad G D o.2)).elim Or.inr fun hb => Or.inl ⟨ho, hb⟩)
        (prob_or_le μ (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2) (fun o => Bad G D o.2))
    have h2 : ENNReal.ofReal (2/3) ≤ prob μ (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2) +
        ENNReal.ofReal (1/6) := le_trans hP (le_trans h1 (by gcongr))
    have h3 : ENNReal.ofReal (1/2) = ENNReal.ofReal (2/3) - ENNReal.ofReal (1/6) := by
      rw [← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    rw [h3]
    exact tsub_le_iff_right.2 h2
  set c0r : ℝ := e1 / ((D : ℝ) + 1) with hc0r
  have hc0p : 0 < c0r := by positivity
  have hc0le : c0r ≤ 1 := by rw [hc0r, div_le_one (by positivity)]; linarith [(by positivity : (0:ℝ) ≤ D)]
  have hc : ∀ v w, G.Adj v w → deg G v ≤ D →
      ENNReal.ofReal c0r * ((orientedEdges G).card : ℝ≥0∞)⁻¹ ≤
        ((Fintype.card (Fin n × Bool) : ℝ≥0∞))⁻¹ * ((deg G v : ℝ≥0∞))⁻¹ := by
    intro v w hadj hdv
    have hd1 := one_le_deg hadj
    rw [card_orientedEdges, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      inv_nat_eq _ (by omega), inv_nat_eq _ (by positivity), inv_nat_eq _ (by omega),
      ← ENNReal.ofReal_mul hc0p.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hdr : (1:ℝ) ≤ deg G v := by exact_mod_cast hd1
    have hdD : (deg G v : ℝ) ≤ D := by exact_mod_cast hdv
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    have k1 : e1 * n ≤ (edges G).card := by nlinarith
    have k2 : (e1 * n) * deg G v ≤ (edges G).card * ((D:ℝ) + 1) :=
      mul_le_mul k1 (by linarith) (by positivity) (by positivity)
    push_cast
    rw [hc0r, show e1 / ((D:ℝ) + 1) * (2 * ((edges G).card : ℝ))⁻¹ =
        e1 / (((D:ℝ) + 1) * (2 * (edges G).card)) by rw [← div_eq_mul_inv, div_div],
      show ((n:ℝ) * 2)⁻¹ * ((deg G v : ℝ))⁻¹ = 1 / ((n * 2) * (deg G v)) by rw [one_div]; simp only [mul_inv],
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc0one : ENNReal.ofReal c0r ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hc0le
  rw [Prog.run_rand, prob_bind]
  simp only [hevE]
  calc ENNReal.ofReal ((e1 / ((D : ℝ) + 1)) ^ q / 2)
      = ENNReal.ofReal c0r ^ q * ENNReal.ofReal (1/2) := by
        rw [← ENNReal.ofReal_pow hc0p.le, ← ENNReal.ofReal_mul (by positivity), hc0r]
        congr 1; ring
    _ ≤ ENNReal.ofReal c0r ^ q * prob μ (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2) := by gcongr
    _ = ∑' τ, A τ * (ENNReal.ofReal c0r ^ q *
          prob (executeTree (oracle G) τ) (fun o => Ev F ∅ o.2 ∧ ¬ Bad G D o.2)) := by
        rw [hμ, prob_bind, ← ENNReal.tsum_mul_left]
        congr 1; ext τ; ring
    _ ≤ _ := ENNReal.tsum_le_tsum fun τ => by gcongr; exact sim_ge F hn G D (ENNReal.ofReal c0r) hc0one hO hc τ ∅
theorem _root_.WeakGraphOracles.OneSided.W8.gen1_to_rn (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k)
    (hG : GEN1Testable F) (h : ℕ) : RNTestable F h := by
  classical
  intro ε hε
  set h' : ℕ := max h 1 with hh'
  have hh'1 : 1 ≤ h' := le_max_right h 1
  have hhh' : h ≤ h' := le_max_left h 1
  have hε' : 0 < ε / h' := div_pos hε (by exact_mod_cast hh'1)
  obtain ⟨q, hq⟩ := hG (ε / h') hε'
  set cr : ℝ := (min ε 1 / (((12 * h' * q : ℕ) : ℝ) + 1)) ^ q / 2 with hcr
  have he1p : 0 < min ε 1 := lt_min hε one_pos
  have hc0le : min ε 1 / (((12 * h' * q : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := min_le_right ε 1
    linarith [(by positivity : (0:ℝ) ≤ ((12 * h' * q : ℕ) : ℝ))]
  have hcrpos : 0 < cr := by positivity
  have hcrle : cr ≤ 1 / 2 := by
    have := pow_le_one₀ (n := q) (by positivity) hc0le
    rw [hcr]; linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/3 by norm_num)
    (show 1 - cr < 1 by linarith)
  refine ⟨m * q, fun n => ?_⟩
  by_cases hn : 0 < n
  swap
  · refine ⟨tester F (Prog.ret ()) (m * q), tester_valid_rn F _ _ (Prog.QueriesIn.ret _),
      fun G _ => ⟨tester_accept_free F _ _ (Prog.Bounded.ret _ _) G, fun hfar => ?_⟩⟩
    exfalso
    have hn0 : n = 0 := by omega
    subst hn0
    have hE : edges G = ∅ := by
      ext e
      induction e using Sym2.ind with
      | h a b => exact a.elim0
    have hdF := deletionDistance_le_card F k hF G
    rw [hE, Finset.card_empty, Nat.cast_zero] at hdF
    exact absurd (lt_of_lt_of_le hfar hdF) (not_lt.2 (zero_le))
  obtain ⟨A, hA⟩ := hq n
  set p : Prog (Query n) (Reply n) Unit := Prog.rand _ A (fun τ => simTree hn τ) with hp
  have hpb : p.Bounded q := Prog.Bounded.rand _ _ _ _ fun τ => simTree_bounded hn τ
  have hpq : p.QueriesIn (fun a => a ≠ Query.randomEdge) :=
    Prog.QueriesIn.rand _ _ _ fun τ => simTree_queries hn τ
  refine ⟨tester F (p.rep m) (m * q), tester_valid_rn F _ _ (hpq.rep m), fun G hdeg =>
    ⟨tester_accept_free F _ _ (hpb.rep m) G, fun hfar => ?_⟩⟩
  rw [tester_reject F _ _ (hpb.rep m) G]
  have hround := round_bound F k hF hn ε hε h h' hhh' hh'1 q A hA G hdeg hfar
  have hrep := Prog.prob_rep (oracle G) _ (monoEvent_disc F) p _ hround m
  have hsub : (1 : ℝ≥0∞) - (1 - ENNReal.ofReal cr) ^ m = ENNReal.ofReal (1 - (1 - cr) ^ m) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hcrpos.le,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  rw [hsub] at hrep
  unfold discProb
  have hle := ENNReal.toReal_mono (prob_ne_top _ _) hrep
  rw [ENNReal.toReal_ofReal (by linarith)] at hle
  linarith
end OnlyIfRN
end W8
end WeakGraphOracles.OneSided
namespace WeakGraphOracles.OneSided
namespace W8
namespace Glue
open scoped ENNReal
lemma copyEdges_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (c : Appearance H G) :
    copyEdges c ⊆ edges G := by
  classical
  unfold copyEdges
  convert Finset.filter_subset _ _
lemma mem_edges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  unfold edges
  simp
lemma copyUnion_le {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance H G)) :
    copyUnion C ≤ G := by
  intro u v huv
  unfold copyUnion at huv
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨⟨c, -, hc⟩, -⟩ := huv
  have := copyEdges_subset c hc
  rwa [mem_edges, SimpleGraph.mem_edgeSet] at this
lemma copyUnion_adj {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)} (C : Finset (Appearance H G))
    (u v : Fin n) : (copyUnion C).Adj u v ↔ ∃ c ∈ C, s(u, v) ∈ copyEdges c := by
  unfold copyUnion
  rw [SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro ⟨c, hc, he⟩
    refine ⟨⟨c, hc, he⟩, ?_⟩
    have := copyEdges_subset c he
    rw [mem_edges, SimpleGraph.mem_edgeSet] at this
    exact this.ne
lemma edges_card_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    (edges G).card ≤ (edges G').card := by
  classical
  apply Finset.card_le_card
  intro e he
  rw [mem_edges] at he ⊢
  exact SimpleGraph.edgeSet_mono h he
lemma edgeDisjoint_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {C C' : Finset (Appearance H G)} (h : C' ⊆ C) (hC : EdgeDisjoint C) : EdgeDisjoint C' :=
  fun c hc d hd hcd => hC c (h hc) d (h hd) hcd
lemma rolePreserving_subset {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    {C C' : Finset (Appearance H G)} (h : C' ⊆ C) (hC : RolePreserving C) : RolePreserving C' := by
  obtain ⟨ρ, hρ⟩ := hC
  exact ⟨ρ, fun c hc a => hρ c (h hc) a⟩
lemma card_le_edges_copyUnion {n : ℕ} {H : Pattern} {G : SimpleGraph (Fin n)}
    (hH : 0 < (edges H.graph).card) (C : Finset (Appearance H G)) (hC : EdgeDisjoint C) :
    C.card ≤ (edges (copyUnion C)).card := by
  classical
  obtain ⟨e0, he0⟩ := Finset.card_pos.1 hH
  rw [mem_edges] at he0
  induction e0 using Sym2.ind with
  | _ a b =>
  rw [SimpleGraph.mem_edgeSet] at he0
  let f : Appearance H G → Sym2 (Fin n) := fun c => s(c a, c b)
  have hf : ∀ c ∈ C, f c ∈ copyEdges c := by
    intro c hc
    rw [mem_copyEdges]
    exact ⟨a, b, he0, rfl⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro c hc
    have := hf c hc
    rw [Finset.mem_coe, mem_edges]
    rw [SimpleGraph.mem_edgeSet, copyUnion_adj]
    exact ⟨c, hc, this⟩
  · intro c hc d hd hcd
    by_contra hne
    have := hC c hc d hd hne
    exact Finset.disjoint_left.1 this (hf c hc) (by rw [show f c = f d from hcd]; exact hf d hd)
lemma deg_eq_ncard {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.neighborSet v).ncard = deg G v := by
  classical
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]
lemma deg_mono {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') (v : Fin n) :
    deg G v ≤ deg G' v := by
  classical
  unfold deg
  apply Finset.card_le_card
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hw => h hw
lemma sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v, deg G v = 2 * (edges G).card := by
  classical
  have h1 : ∀ v, deg G v = G.degree v := by
    intro v
    unfold deg
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  simp only [h1]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 2
noncomputable def liftCopy {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) : Appearance H G' :=
  (SimpleGraph.Copy.ofLE G G' h).comp c
lemma liftCopy_apply {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) (a : Fin H.order) : liftCopy h c a = c a := rfl
lemma copyEdges_liftCopy {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G')
    (c : Appearance H G) : copyEdges (liftCopy h c) = copyEdges c := by
  ext e
  rw [mem_copyEdges, mem_copyEdges]
  rfl
lemma liftCopy_injective {n : ℕ} {H : Pattern} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    Function.Injective (liftCopy (H := H) h) := by
  intro c d hcd
  apply SimpleGraph.Copy.ext
  intro a
  have := congrArg (fun x : Appearance H G' => x a) hcd
  simpa [liftCopy_apply] using this
lemma Disc_of_copy {n : ℕ} {F : Finset Pattern} {H : Pattern} (hH : H ∈ F)
    {G : SimpleGraph (Fin n)} (c : Appearance H G) : Disc F G := ⟨H, hH, ⟨c⟩⟩
lemma tree_order_le {T : Pattern} (hT : T.graph.IsTree) (k : ℕ) (hk : (edges T.graph).card ≤ k) :
    T.order ≤ k + 1 := by
  classical
  have h := hT.card_edgeFinset
  rw [Fintype.card_fin] at h
  have : (edges T.graph).card = T.graph.edgeFinset.card := by
    unfold edges
    congr 1
  omega
open Prog in
theorem tree_pipe (F : Finset Pattern) (k : ℕ)
    (pT : ∀ n, Prog (Query n) (Reply n) Unit) (dT : ℕ) (hbT : ∀ n, (pT n).Bounded dT)
    (hT : ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (pT n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))))
    (δ : ℝ) (hδ : 0 < δ)
    {n : ℕ} (G : SimpleGraph (Fin n)) (T : Pattern) (hTF : T ∈ F) (hTt : T.graph.IsTree)
    (hTk : (edges T.graph).card ≤ k) (hT1 : 0 < (edges T.graph).card)
    (C : Finset (Appearance T G)) (hdis : EdgeDisjoint C) (hsize : δ * (edges G).card ≤ C.card)
    (hE : 0 < (edges G).card) :
    ENNReal.ofReal ((δ / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT) * (2 / 3) ≤
      prob (Prog.run (oracle G) (pretend (pT n))) (fun o => Disc F (observedGraph o.2)) := by
  classical
  have hr : T.order ≤ k + 1 := tree_order_le hTt k hTk
  have hr0 : 0 < T.order := by
    have := hTt.1.nonempty
    exact Fin.pos_iff_nonempty.2 this
  obtain ⟨C1, hC1, hrp, hcard1⟩ := role_pres T hr0 G C
  set β : ℝ := δ / (k + 1 : ℝ) ^ (k + 1) with hβdef
  have hβ : 0 < β := by positivity
  have hrr : (T.order : ℝ) ^ T.order ≤ (k + 1 : ℝ) ^ (k + 1) := by
    have hr' : (T.order : ℝ) ≤ k + 1 := by exact_mod_cast hr
    calc (T.order : ℝ) ^ T.order ≤ (k + 1 : ℝ) ^ T.order :=
          pow_le_pow_left₀ (by positivity) hr' _
      _ ≤ (k + 1 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hr
  have hEpos : (0 : ℝ) < (edges G).card := by exact_mod_cast hE
  have hsize1 : β * (edges G).card ≤ C1.card := by
    have h1 : δ * (edges G).card ≤ (k + 1 : ℝ) ^ (k + 1) * C1.card :=
      le_trans hsize (le_trans hcard1 (mul_le_mul_of_nonneg_right hrr (by positivity)))
    have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ (k + 1) := by positivity
    rw [hβdef, div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  have hdis1 := edgeDisjoint_subset hC1 hdis
  obtain ⟨C2, hC2, hcard2, hdeg2⟩ := clean T G C1 hdis1 β hβ
  have hcard2' : β / 2 * (edges G).card ≤ C2.card := by linarith
  have hC2ne : C2.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < C2.card := lt_of_lt_of_le (by positivity) hcard2'
    exact_mod_cast this
  have hdis2 := edgeDisjoint_subset hC2 hdis1
  have hle : copyUnion C2 ≤ G := copyUnion_le C2
  have hE2 : (C2.card : ℝ) ≤ (edges (copyUnion C2)).card := by
    exact_mod_cast card_le_edges_copyUnion hT1 C2 hdis2
  have hE2G : ((edges (copyUnion C2)).card : ℝ) ≤ (edges G).card := by
    exact_mod_cast edges_card_mono hle
  have hβ2 : β ≤ 2 := by
    by_contra hcon
    push Not at hcon
    have : 1 * ((edges G).card : ℝ) < β / 2 * (edges G).card := by
      apply mul_lt_mul_of_pos_right _ hEpos
      linarith
    linarith
  have ha1 : β / 4 ≤ 1 := by linarith
  have htree := hT n T hTt hTk G C2 hC2ne hdis2 (rolePreserving_subset hC2 hrp)
  have htr := transfer G (copyUnion C2) hle (β / 4) (by positivity) ha1 hdeg2
    (by nlinarith) (pT n) dT (hbT n)
    (fun S => Nonempty (Appearance T (SimpleGraph.fromEdgeSet S)))
  calc ENNReal.ofReal ((β / 4 / 2) ^ dT) * (2 / 3)
      ≤ ENNReal.ofReal ((β / 4 / 2) ^ dT) * prob (Prog.run (oracle (copyUnion C2)) (pT n))
          (fun o => Nonempty (Appearance T (observedGraph o.2))) := by gcongr
    _ ≤ _ := htr
    _ ≤ _ := prob_mono _ (fun o ho => by
        obtain ⟨c⟩ := ho
        exact ⟨T, hTF, ⟨c⟩⟩)
theorem round_bound (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (hk : 1 ≤ k)
    (T : Pattern) (hTF : T ∈ F) (hTt : T.graph.IsTree) (ε : ℝ) (hε : 0 < ε)
    (pT : ∀ n, Prog (Query n) (Reply n) Unit) (dT : ℕ) (hbT : ∀ n, (pT n).Bounded dT)
    (hT : ∀ (n : ℕ) (T : Pattern), T.graph.IsTree → (edges T.graph).card ≤ k →
        ∀ (G : SimpleGraph (Fin n)) (C : Finset (Appearance T G)), C.Nonempty →
          EdgeDisjoint C → RolePreserving C →
          (2 : ℝ≥0∞) / 3 ≤ prob (Prog.run (oracle (copyUnion C)) (pT n))
            (fun o => Nonempty (Appearance T (observedGraph o.2))))
    (h0 : ℕ) (hh0 : 8 * k / (ε / ((F.card : ℝ) * k)) ≤ h0)
    (p2 : ∀ n, Prog (Query n) (Reply n) Unit) (d2 : ℕ) (c2 : ℝ≥0∞)
    (hb2 : ∀ n, (p2 n).Bounded d2)
    (h2 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Pattern), H ∈ F → ¬ H.graph.IsTree →
        ∀ (C : Finset (Appearance H G)), C.Nonempty → EdgeDisjoint C →
          HadwigerConj.IsDegenerate (copyUnion C) h0 →
          c2 ≤ prob (Prog.run (oracle (copyUnion C)) (p2 n))
            (fun o => Disc F (observedGraph o.2)))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hfar : EdgeFar F ε G) :
    min (ENNReal.ofReal ((ε / ((F.card : ℝ) * k) / (4 * k) / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT)
          * (2 / 3))
        (ENNReal.ofReal ((ε / ((F.card : ℝ) * k) / 2 / 4 / 2) ^ d2) * c2) ≤
      prob (Prog.run (oracle G) ((pretend (pT n)).seq (pretend (p2 n))))
        (fun o => Disc F (observedGraph o.2)) := by
  classical
  set ε' : ℝ := ε / ((F.card : ℝ) * k) with hε'def
  obtain ⟨H, hHF, C, hdis, hsize⟩ := forbidden_copy_packing' F k hF G ε hε hfar
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨T, hTF⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε' : 0 < ε' := by positivity
  have hδpos : 0 < ε' / (4 * k) := div_pos hε' (by linarith)
  have hsize' : ε' * (edges G).card ≤ C.card := by
    rw [hε'def, div_mul_eq_mul_div]; exact hsize
  have hE : 0 < (edges G).card := by
    by_contra h
    have h0' : (edges G).card = 0 := by omega
    have := deletionDistance_le_card F k hF G
    rw [h0'] at this
    unfold EdgeFar at hfar
    have hz : deletionDistance F G = 0 := by simpa using this
    rw [hz] at hfar
    exact absurd hfar ENNReal.not_lt_zero
  have hEpos : (0 : ℝ) < (edges G).card := by exact_mod_cast hE
  obtain ⟨-, hH1⟩ := (hF H hHF).1
  have hHk := (hF H hHF).2
  have hCE : (C.card : ℝ) ≤ (edges G).card := by
    have h1 := card_le_edges_copyUnion hH1 C hdis
    have h2 := edges_card_mono (copyUnion_le C)
    exact_mod_cast h1.trans h2
  have hε'1 : ε' ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have : 1 * ((edges G).card : ℝ) < ε' * (edges G).card := mul_lt_mul_of_pos_right hcon hEpos
    linarith
  have hT1 : 0 < (edges T.graph).card := (hF T hTF).1.2
  have hTk : (edges T.graph).card ≤ k := (hF T hTF).2
  by_cases hHt : H.graph.IsTree
  · 
    have hδ : ε' / (4 * k) * (edges G).card ≤ C.card := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : ε' / (4 * k) ≤ ε' := div_le_self hε'.le (by linarith)
      nlinarith
    have := tree_pipe F k pT dT hbT hT (ε' / (4 * k)) hδpos G H hHF hHt hHk hH1 C hdis
      hδ hE
    exact le_trans (min_le_left _ _)
      (le_trans this (Prog.prob_seq_left _ _ (monoEvent_disc F) _ _))
  · let heavy : Appearance H G → Prop := fun c => ∃ e ∈ copyEdges c, ∀ v ∈ e, h0 ≤ deg G v
    set Ch := C.filter heavy with hChdef
    set Cl := C.filter (fun c => ¬ heavy c) with hCldef
    have hsum : Ch.card + Cl.card = C.card := Finset.card_filter_add_card_filter_not _
    by_cases hcase : C.card ≤ 2 * Ch.card
    · 
      have hch : ∀ c ∈ Ch, ∃ e ∈ copyEdges c, ∀ v ∈ e, h0 ≤ deg G v :=
        fun c hc => (Finset.mem_filter.1 hc).2
      have : Nonempty (Sym2 (Fin n)) := by
        obtain ⟨e, -⟩ := Finset.card_pos.1 hE
        exact ⟨e⟩
      choose! f hf1 hf2 using hch
      set Eh := Ch.image f with hEhdef
      have hinj : Set.InjOn f Ch := by
        intro c hc d hd hcd
        by_contra hne
        have := hdis c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 hne
        exact Finset.disjoint_left.1 this (hf1 c hc) (by rw [hcd]; exact hf1 d hd)
      have hEh : Eh.card = Ch.card := Finset.card_image_of_injOn hinj
      have hEhG : ∀ e ∈ Eh, e ∈ edges G := by
        intro e he
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
        exact copyEdges_subset c (hf1 c hc)
      set Gh := SimpleGraph.fromEdgeSet (Eh : Set (Sym2 (Fin n))) with hGhdef
      have hGhG : Gh ≤ G := by
        intro u v huv
        rw [hGhdef, SimpleGraph.fromEdgeSet_adj] at huv
        have := hEhG _ huv.1
        rwa [mem_edges, SimpleGraph.mem_edgeSet] at this
      have hedgesGh : (edges Gh).card = Eh.card := by
        congr 1
        ext e
        rw [mem_edges, hGhdef, SimpleGraph.edgeSet_fromEdgeSet]
        constructor
        · rintro ⟨h1, -⟩
          exact h1
        · intro h1
          refine ⟨h1, ?_⟩
          have := hEhG e h1
          rw [mem_edges] at this
          exact G.not_isDiag_of_mem_edgeSet this
      set U := Finset.univ.filter (fun v => h0 ≤ deg G v) with hUdef
      have hU : ∀ v w, Gh.Adj v w → v ∈ U := by
        intro v w hvw
        rw [hGhdef, SimpleGraph.fromEdgeSet_adj] at hvw
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hvw.1
        have := hf2 c hc v (by rw [hce]; exact Sym2.mem_mk_left v w)
        simpa [hUdef] using this
      have hUcard : U.card * h0 ≤ 2 * (edges G).card := by
        rw [← sum_deg]
        calc U.card * h0 = ∑ v ∈ U, h0 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ U, deg G v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2
          _ ≤ ∑ v, deg G v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hh0pos : (0 : ℝ) < h0 := lt_of_lt_of_le (by positivity) hh0
      have hdense : 2 * k * U.card ≤ (edges Gh).card := by
        rw [hedgesGh, hEh]
        have h8 : 8 * (k : ℝ) ≤ ε' * h0 := by
          have := hh0
          rw [div_le_iff₀ hε'] at this
          linarith
        have hU' : (U.card : ℝ) * h0 ≤ 2 * (edges G).card := by exact_mod_cast hUcard
        have hC2 : (C.card : ℝ) ≤ 2 * Ch.card := by exact_mod_cast hcase
        have : (2 * k * U.card : ℝ) * h0 ≤ (Ch.card : ℝ) * h0 := by
          nlinarith
        have h' : (2 * k * U.card : ℝ) ≤ Ch.card := le_of_mul_le_mul_right this hh0pos
        exact_mod_cast h'
      obtain ⟨CT, hdisT, hsizeT⟩ := tree_packing T hTt k hT1 hTk Gh U hU hdense
      set CT' := CT.map ⟨liftCopy hGhG, liftCopy_injective hGhG⟩ with hCT'def
      have hdisT' : EdgeDisjoint CT' := by
        intro c hc d hd hcd
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_map.1 hc
        obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.1 hd
        have hne : c0 ≠ d0 := fun h => hcd (by rw [h])
        have := hdisT c0 hc0 d0 hd0 hne
        change Disjoint (copyEdges (liftCopy hGhG c0)) (copyEdges (liftCopy hGhG d0))
        rw [copyEdges_liftCopy, copyEdges_liftCopy]
        exact this
      have hsizeT' : ε' / (4 * k) * (edges G).card ≤ CT'.card := by
        rw [Finset.card_map]
        rw [hedgesGh, hEh] at hsizeT
        have hC2 : (C.card : ℝ) ≤ 2 * Ch.card := by exact_mod_cast hcase
        have : ε' / (4 * k) * (edges G).card = ε' * (edges G).card / (4 * k) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith
      have := tree_pipe F k pT dT hbT hT (ε' / (4 * k)) hδpos G T hTF hTt hTk hT1 CT'
        hdisT' hsizeT' hE
      exact le_trans (min_le_left _ _)
        (le_trans this (Prog.prob_seq_left _ _ (monoEvent_disc F) _ _))
    · 
      have hcl : (C.card : ℝ) ≤ 2 * Cl.card := by
        have : C.card ≤ 2 * Cl.card := by omega
        exact_mod_cast this
      have hdisl : EdgeDisjoint Cl := edgeDisjoint_subset (Finset.filter_subset _ C) hdis
      obtain ⟨C2, hC2, hcard2, hdeg2⟩ := clean H G Cl hdisl (ε' / 2) (by positivity)
      have hcard2' : ε' / 4 * (edges G).card ≤ C2.card := by nlinarith
      have hC2ne : C2.Nonempty := by
        rw [← Finset.card_pos]
        have : (0 : ℝ) < C2.card := lt_of_lt_of_le (by positivity) hcard2'
        exact_mod_cast this
      have hdis2 := edgeDisjoint_subset hC2 hdisl
      have hle : copyUnion C2 ≤ G := copyUnion_le C2
      have hsemi : SemiBipartite (copyUnion C2) h0 := by
        intro u v huv hheavy
        obtain ⟨c, hc, he⟩ := (copyUnion_adj C2 u v).1 huv
        have hnh : ¬ heavy c := (Finset.mem_filter.1 (hC2 hc)).2
        apply hnh
        refine ⟨s(u, v), he, ?_⟩
        intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · have := hheavy.1
          unfold Heavy at this
          rw [deg_eq_ncard] at this
          exact le_trans this (deg_mono hle _)
        · have := hheavy.2
          unfold Heavy at this
          rw [deg_eq_ncard] at this
          exact le_trans this (deg_mono hle _)
      have hdeg' := (semi_bipartite_degeneracy' (copyUnion C2) h0 hsemi).1
      have hc2 := h2 n G H hHF hHt C2 hC2ne hdis2 hdeg'
      have hE2 : (C2.card : ℝ) ≤ (edges (copyUnion C2)).card := by
        exact_mod_cast card_le_edges_copyUnion hH1 C2 hdis2
      have htr := transfer G (copyUnion C2) hle (ε' / 2 / 4) (by positivity) (by linarith)
        hdeg2 (by nlinarith) (p2 n) d2 (hb2 n)
        (fun S => Disc F (SimpleGraph.fromEdgeSet S))
      calc min _ _ ≤ ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * c2 := min_le_right _ _
        _ ≤ ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * prob (Prog.run (oracle (copyUnion C2)) (p2 n))
              (fun o => Disc F (observedGraph o.2)) := by gcongr
        _ ≤ _ := htr
        _ ≤ _ := Prog.prob_seq_right _ _ (monoEvent_disc F) _ _
theorem if_part_gen (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (T : Pattern)
    (hTF : T ∈ F) (hTt : T.graph.IsTree)
    (hC2 : ∀ h0 : ℕ, ∃ (p2 : ∀ n, Prog (Query n) (Reply n) Unit) (d2 : ℕ) (c2 : ℝ≥0∞), 0 < c2 ∧
      (∀ n, (p2 n).Bounded d2) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (H : Pattern), H ∈ F → ¬ H.graph.IsTree →
        ∀ (C : Finset (Appearance H G)), C.Nonempty → EdgeDisjoint C →
          HadwigerConj.IsDegenerate (copyUnion C) h0 →
          c2 ≤ prob (Prog.run (oracle (copyUnion C)) (p2 n))
            (fun o => Disc F (observedGraph o.2))) : GEN1Testable F := by
  classical
  have hk : 1 ≤ k := le_trans (hF T hTF).1.2 (hF T hTF).2
  intro ε hε
  obtain ⟨pT, dT, hbT, hT⟩ := tree_discovery k hk
  set ε' : ℝ := ε / ((F.card : ℝ) * k) with hε'def
  set h0 : ℕ := ⌈8 * k / ε'⌉₊ with hh0def
  obtain ⟨p2, d2, c2, hc2, hb2, h2⟩ := hC2 h0
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 ⟨T, hTF⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε' : 0 < ε' := by positivity
  set c : ℝ≥0∞ := min (ENNReal.ofReal ((ε' / (4 * k) / (k + 1 : ℝ) ^ (k + 1) / 4 / 2) ^ dT)
          * (2 / 3))
        (ENNReal.ofReal ((ε' / 2 / 4 / 2) ^ d2) * c2) with hcdef
  have hc : 0 < c := by
    rw [hcdef, lt_min_iff]
    constructor
    · apply ENNReal.mul_pos
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · norm_num
    · apply ENNReal.mul_pos
      · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
      · exact hc2.ne'
  have hlt : (1 - c).toReal < 1 := by
    have h1 : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne'
    have : (1 - c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    calc (1 - c).toReal < (1 : ℝ≥0∞).toReal := (ENNReal.toReal_lt_toReal this ENNReal.one_ne_top).2 h1
      _ = 1 := by simp
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 3) hlt
  refine ⟨m * (dT + d2), fun n => ⟨tester F (((pretend (pT n)).seq (pretend (p2 n))).rep m)
    (m * (dT + d2)), ?_⟩⟩
  have hb : (((pretend (pT n)).seq (pretend (p2 n))).rep m).Bounded (m * (dT + d2)) :=
    ((hbT n).pretend.seq (hb2 n).pretend).rep m
  refine ⟨tester_valid_gen1 _ _ _, fun G _ => ⟨tester_accept_free _ _ _ hb G, fun hfar => ?_⟩⟩
  rw [tester_reject _ _ _ hb]
  have hr := round_bound F k hF hk T hTF hTt ε hε pT dT hbT hT h0 (Nat.le_ceil _) p2 d2 c2 hb2 h2
    G hfar
  have hrep := Prog.prob_rep (oracle G) _ (monoEvent_disc F) _ c hr m
  have hpow : (1 - c) ^ m ≤ ENNReal.ofReal (1 / 3) := by
    have hne : (1 - c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hne), ENNReal.toReal_pow]
    exact ENNReal.ofReal_le_ofReal hm.le
  have hd : 1 - ENNReal.ofReal (1 / 3) ≤ discProb F (((pretend (pT n)).seq (pretend (p2 n))).rep m) G :=
    le_trans (tsub_le_tsub_left hpow 1) hrep
  have hne : discProb F (((pretend (pT n)).seq (pretend (p2 n))).rep m) G ≠ ⊤ := prob_ne_top _ _
  have := ENNReal.toReal_mono hne hd
  rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (by norm_num)] at this
  simp only [ENNReal.toReal_one] at this
  linarith
theorem if_part_trees (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (T : Pattern)
    (hTF : T ∈ F) (hall : ∀ H ∈ F, H.graph.IsTree) : GEN1Testable F := by
  refine if_part_gen F k hF T hTF (hall T hTF) fun h0 => ?_
  exact ⟨fun _ => Prog.ret (), 0, 1, one_pos, fun _ => Prog.Bounded.ret () 0,
    fun n G H hH hnt => absurd (hall H hH) hnt⟩
theorem empty_testable : GEN1Testable (∅ : Finset Pattern) := by
  intro ε hε
  refine ⟨0, fun n => ⟨tester ∅ (Prog.ret ()) 0, ?_⟩⟩
  have hb : (Prog.ret () : Prog (Query n) (Reply n) Unit).Bounded 0 := Prog.Bounded.ret () 0
  refine ⟨tester_valid_gen1 _ _ _, fun G _ => ⟨tester_accept_free _ _ _ hb G, fun hfar => ?_⟩⟩
  exfalso
  unfold EdgeFar at hfar
  have h0 : deletionDistance (∅ : Finset Pattern) G = 0 := by
    apply le_antisymm _ bot_le
    unfold deletionDistance
    refine iInf_le_of_le ∅ (iInf_le_of_le (Finset.empty_subset _) (iInf_le_of_le ?_ ?_))
    · intro H hH
      simp at hH
    · simp
  rw [h0] at hfar
  exact ENNReal.not_lt_zero hfar
end Glue
theorem singleton_acyclic_testability_main (H : Pattern) (hH : EligiblePattern H) :
    GEN1Testable {H} ↔ H.graph.IsAcyclic := by
  have hF : AdmissibleFamily {H} (edges H.graph).card := by
    intro H' hH'
    rw [Finset.mem_singleton] at hH'
    subst hH'
    exact ⟨hH, le_rfl⟩
  constructor
  · intro hG
    by_contra hac
    refine no_tree {H} _ hF (Finset.singleton_nonempty H) ?_ hG
    intro T hT htree
    rw [Finset.mem_singleton] at hT
    subst hT
    exact hac htree.isAcyclic
  · intro hac
    have htree : H.graph.IsTree := ⟨hH.1, hac⟩
    refine Glue.if_part_trees {H} _ hF H (Finset.mem_singleton_self H) ?_
    intro T hT
    rw [Finset.mem_singleton] at hT
    subst hT
    exact htree
namespace Glue
theorem if_part (F : Finset Pattern) (k : ℕ) (hF : AdmissibleFamily F k) (T : Pattern)
    (hTF : T ∈ F) (hTt : T.graph.IsTree) (hRN : ∀ h : ℕ, RNTestable F h) : GEN1Testable F := by
  refine if_part_gen F k hF T hTF hTt fun h0 => ?_
  obtain ⟨p2, d2, c2, hc2, hb2, h2⟩ := case2 F k hF h0 (hRN h0)
  exact ⟨p2, d2, c2, hc2, hb2, fun n G H hH _ => h2 n G H hH⟩
end Glue
theorem forbidden_family_testability_main (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k) :
    GEN1Testable F ↔
      F = ∅ ∨ ((∃ T ∈ F, T.graph.IsTree) ∧ ∀ h : ℕ, RNTestable F h) := by
  constructor
  · intro hG
    by_cases hF0 : F = ∅
    · exact Or.inl hF0
    · right
      refine ⟨?_, fun h => gen1_to_rn F k hF hG h⟩
      by_contra hnt
      push Not at hnt
      exact no_tree F k hF (Finset.nonempty_iff_ne_empty.2 hF0) hnt hG
  · rintro (h0 | ⟨⟨T, hT, htree⟩, hRN⟩)
    · subst h0
      exact Glue.empty_testable
    · exact Glue.if_part F k hF T hT htree hRN
end W8
end WeakGraphOracles.OneSided
open WeakGraphOracles.OneSided in
theorem solution (F : Finset Pattern) (k : ℕ)
    (hF : AdmissibleFamily F k) :
    GEN1Testable F ↔
      F = ∅ ∨ ((∃ T ∈ F, T.graph.IsTree) ∧ ∀ h : ℕ, RNTestable F h) :=
  WeakGraphOracles.OneSided.W8.forbidden_family_testability_main F k hF
