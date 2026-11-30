-- Prove2me | solution 1 for WeakGraphOracles.OneSided.role_preserving_subcollection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:56.313149+00:00
-- url     : https://prove2.me/submissions/bd7048bf-b8e5-41c7-b478-282ae81c4e57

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
open WeakGraphOracles.OneSided in
theorem solution (H : Pattern) (hH : EligiblePattern H)
    {n : ℕ} (G : SimpleGraph (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hfar : EdgeFar {H} ε G) (C : Finset (Appearance H G))
    (hdis : EdgeDisjoint C)
    (hsize : ε * (edges G).card / (edges H.graph).card ≤ (C.card : ℝ)) :
    ∃ C' : Finset (Appearance H G), C' ⊆ C ∧ EdgeDisjoint C' ∧
      RolePreserving C' ∧
      ε * (edges G).card /
        (2 * (edges H.graph).card * (H.order : ℝ) ^ H.order) ≤ (C'.card : ℝ) :=
  WeakGraphOracles.OneSided.W8.Comb1.role_preserving_subcollection H hH G ε hε hfar C hdis hsize
