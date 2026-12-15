-- Prove2me | solution 1 for SelfAdaptingFNR.fnr_feasible_dlag_feasible
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:36:16.527416+00:00
-- url     : https://prove2.me/submissions/e1c3c01c-aaa9-44a2-ac07-a8b65404ba09

import Mathlib
import Definitions.hex_23.hex_14.Def_SelfAdaptingFNR_FNR

open scoped Classical

namespace FlowDec

abbrev Q (n : ℕ) (V : Fin (n + 1) → Type) (S A : Fin n → Type) : Type :=
  ((i : Fin (n + 1)) → V i) × ((j : Fin n) → S j) × ((j : Fin n) → A j)

def qcons {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0)
    (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) : Q (n + 1) V S A :=
  (Fin.cons v q.1, Fin.cons s q.2.1, Fin.cons a q.2.2)

def qEquiv {n : ℕ} (V : Fin (n + 2) → Type) (S A : Fin (n + 1) → Type) :
    (V 0 × S 0 × A 0) × Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ) ≃
      Q (n + 1) V S A where
  toFun p := qcons p.1.1 p.1.2.1 p.1.2.2 p.2
  invFun q := ((q.1 0, q.2.1 0, q.2.2 0), (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2))
  left_inv p := by simp [qcons]
  right_inv q := by simp [qcons]

lemma sum_Q_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    [∀ i, Fintype (V i)] [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (F : Q (n + 1) V S A → ℝ) :
    ∑ q, F q = ∑ v, ∑ s, ∑ a, ∑ q', F (qcons v s a q') := by
  rw [← Fintype.sum_equiv (qEquiv V S A) (fun p => F (qcons p.1.1 p.1.2.1 p.1.2.2 p.2)) F
    (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

lemma sum_Q_zero {V : Fin 1 → Type} {S A : Fin 0 → Type}
    [∀ i, Fintype (V i)] [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (F : Q 0 V S A → ℝ) :
    ∑ q, F q = ∑ v : V 0, F (Fin.cons v (fun i => i.elim0), fun j => j.elim0, fun j => j.elim0) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ f : ((i : Fin 1) → V i) → ℝ, ∑ x, f x = ∑ v : V 0, f (Fin.cons v (fun i => i.elim0)) := by
    intro f
    rw [← Fintype.sum_equiv (Fin.consEquiv V) (fun p => f (Fin.cons p.1 p.2)) f (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_unique]
    congr 2
  rw [h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_eq_single ((fun j => j.elim0, fun j => j.elim0) :
      ((j : Fin 0) → S j) × ((j : Fin 0) → A j))
    (fun x hx => absurd (Prod.ext (funext fun j => j.elim0) (funext fun j => j.elim0)) hx)]

@[simp] lemma qcons_1_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).1 0 = v := rfl
@[simp] lemma qcons_21_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).2.1 0 = s := rfl
@[simp] lemma qcons_22_zero {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ)) :
    (qcons v s a q).2.2 0 = a := rfl
@[simp] lemma qcons_1_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin (n + 1)) : (qcons v s a q).1 i.succ = q.1 i := by simp [qcons]
@[simp] lemma qcons_21_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin n) : (qcons v s a q).2.1 i.succ = q.2.1 i := by simp [qcons]
@[simp] lemma qcons_22_succ {n : ℕ} {V : Fin (n + 2) → Type} {S A : Fin (n + 1) → Type}
    (v : V 0) (s : S 0) (a : A 0) (q : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ))
    (i : Fin n) : (qcons v s a q).2.2 i.succ = q.2.2 i := by simp [qcons]

lemma swap4 {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (f : X → Y → Z → W → ℝ) :
    ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ w, ∑ x, ∑ y, ∑ z, f x y z w := by
  calc ∑ x, ∑ y, ∑ z, ∑ w, f x y z w = ∑ x, ∑ y, ∑ w, ∑ z, f x y z w :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x, ∑ w, ∑ y, ∑ z, f x y z w := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma single_le_sum3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (g : X → Y → Z → ℝ)
    (hg : ∀ x y z, 0 ≤ g x y z) (x y z) : g x y z ≤ ∑ x, ∑ y, ∑ z, g x y z := by
  calc g x y z ≤ ∑ z, g x y z :=
        Finset.single_le_sum (f := fun z => g x y z) (fun z _ => hg x y z) (Finset.mem_univ z)
    _ ≤ ∑ y, ∑ z, g x y z :=
        Finset.single_le_sum (f := fun y => ∑ z, g x y z)
          (fun y _ => Finset.sum_nonneg fun z _ => hg x y z) (Finset.mem_univ y)
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, ∑ z, g x y z)
          (fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => hg x y z)
          (Finset.mem_univ x)

theorem decomp : ∀ (n : ℕ) (V : Fin (n + 1) → Type) [∀ i, Fintype (V i)]
    (S A : Fin n → Type) [∀ j, Fintype (S j)] [∀ j, Fintype (A j)]
    (succ : (j : Fin n) → V j.castSucc → S j → A j → Option (V j.succ))
    (y : (j : Fin n) → V j.castSucc → S j → A j → ℝ) (m : V 0 → ℝ),
    (∀ j v s a w, succ j v s a = some w → 0 ≤ y j v s a) →
    (∀ v, 0 ≤ m v) →
    (∀ (h : 0 < n) (v : V 0), m v =
      ∑ s, ∑ a, if (succ ⟨0, h⟩ v s a).isSome then y ⟨0, h⟩ v s a else 0) →
    (∀ (j : Fin n) (hj : (j : ℕ) + 1 < n) (w : V j.succ),
      ∑ s, ∑ a, (if (succ ⟨j + 1, hj⟩ w s a).isSome then y ⟨j + 1, hj⟩ w s a else 0) =
        ∑ v, ∑ s, ∑ a, if succ j v s a = some w then y j v s a else 0) →
    ∃ α : Q n V S A → ℝ, (∀ q, 0 ≤ α q) ∧
      (∀ q, α q ≠ 0 → ∀ j, succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ)) ∧
      (∀ v, ∑ q, (if q.1 0 = v then α q else 0) = m v) ∧
      (∀ j v s a w, succ j v s a = some w →
        y j v s a = ∑ q, if (q.1 j.castSucc = v ∧ q.2.1 j = s ∧ q.2.2 j = a) then α q else 0) := by
  intro n
  induction n with
  | zero =>
    intro V _ S A _ _ succ y m hy hm h0 hc
    refine ⟨fun q => m (q.1 0), fun q => hm _, fun q _ j => j.elim0, fun v => ?_,
      fun j => j.elim0⟩
    rw [sum_Q_zero]
    simp
  | succ n ih =>
    intro V _ S A _ _ succ y m hy hm h0 hc
    let m' : V (Fin.succ 0) → ℝ := fun w =>
      ∑ v, ∑ s, ∑ a, if succ 0 v s a = some w then y 0 v s a else 0
    have hg : ∀ w v s a, 0 ≤ (if succ 0 v s a = some w then y 0 v s a else 0) := by
      intro w v s a; split_ifs with h
      · exact hy _ _ _ _ _ h
      · exact le_rfl
    have hm' : ∀ w, 0 ≤ m' w := fun w =>
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => hg w v s a
    have hyle : ∀ v s a w, succ 0 v s a = some w → y 0 v s a ≤ m' w := by
      intro v s a w h
      have := single_le_sum3 (fun v s a => if succ 0 v s a = some w then y 0 v s a else 0)
        (fun v s a => hg w v s a) v s a
      calc y 0 v s a = (if succ 0 v s a = some w then y 0 v s a else 0) := by rw [if_pos h]
        _ ≤ m' w := this
    obtain ⟨α', hα'0, hα'v, hα'm, hα'y⟩ := ih (fun i => V i.succ) (fun j => S j.succ)
      (fun j => A j.succ) (fun j v s a => succ j.succ v s a) (fun j => y j.succ) m'
      (fun j v s a w h => hy _ _ _ _ _ h) hm'
      (fun h w => (hc 0 (by simp; omega) w).symm)
      (fun j hj w => hc j.succ (by simp; omega) w)
    let F : V 0 → S 0 → A 0 → Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ) → ℝ :=
      fun v s a q' => y 0 v s a / m' (q'.1 0) * α' q' *
        (if succ 0 v s a = some (q'.1 0) then 1 else 0)
    let α : Q (n + 1) V S A → ℝ := fun q =>
      F (q.1 0) (q.2.1 0) (q.2.2 0) (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2)
    have hαc : ∀ v s a q', α (qcons v s a q') = F v s a q' := by
      intro v s a q'; simp [α, qcons]
    have hdiv : ∀ v s a w, succ 0 v s a = some w → y 0 v s a / m' w * m' w = y 0 v s a := by
      intro v s a w h
      by_cases hw : m' w = 0
      · have : y 0 v s a = 0 := le_antisymm (hw ▸ hyle v s a w h) (hy _ _ _ _ _ h)
        simp [this]
      · exact div_mul_cancel₀ _ hw
    have hzero : ∀ q', m' (q'.1 0) = 0 → α' q' = 0 := by
      intro q' h
      have hs := hα'm (q'.1 0)
      rw [h] at hs
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => by
        split_ifs
        · exact hα'0 q
        · exact le_rfl)).1 hs q' (Finset.mem_univ _)
      rwa [if_pos rfl] at this
    -- arc sum at layer 0 for fixed v s a
    have hF : ∀ v s a, ∑ q', F v s a q' =
        if (succ 0 v s a).isSome then y 0 v s a else 0 := by
      intro v s a
      cases hsa : succ 0 v s a with
      | none => simp [F, hsa]
      | some w =>
        simp only [F, hsa, Option.isSome_some, if_true]
        have : ∀ q' : Q n (fun i => V i.succ) (fun j => S j.succ) (fun j => A j.succ),
            y 0 v s a / m' (q'.1 0) * α' q' * (if some w = some (q'.1 0) then 1 else 0) =
              y 0 v s a / m' w * (if q'.1 0 = w then α' q' else 0) := by
          intro q'
          by_cases hq : q'.1 0 = w
          · rw [if_pos (by rw [hq]), if_pos hq, hq]; ring
          · have : ¬ (some w = some (q'.1 0)) := fun h => hq (Option.some_injective _ h).symm
            rw [if_neg this, if_neg hq]; ring
        rw [Finset.sum_congr rfl fun q' _ => this q', ← Finset.mul_sum, hα'm w, hdiv v s a w hsa]
    refine ⟨α, fun q => ?_, fun q hq j => ?_, fun v => ?_, fun j => ?_⟩
    · simp only [α, F]
      split_ifs with h
      · exact mul_nonneg (mul_nonneg (div_nonneg (hy _ _ _ _ _ h) (hm' _)) (hα'0 _)) zero_le_one
      · simp
    · simp only [α, F] at hq
      refine Fin.cases ?_ (fun k => ?_) j
      · split_ifs at hq with h'
        · exact h'
        · simp at hq
      · have h1 : α' (Fin.tail q.1, Fin.tail q.2.1, Fin.tail q.2.2) ≠ 0 := by
          intro h; apply hq; rw [h]; simp
        exact hα'v _ h1 k
    · rw [sum_Q_succ]
      simp only [qcons_1_zero, hαc]
      rw [Fintype.sum_eq_single v (fun b hb => by simp [hb])]
      simp only [if_pos rfl]
      rw [h0 (by omega) v]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => hF v s a
    · refine Fin.cases ?_ (fun k => ?_) j
      · show ∀ (v : V 0) (s : S 0) (a : A 0) (w : V (Fin.succ 0)), succ 0 v s a = some w →
          y 0 v s a = ∑ q, if (q.1 0 = v ∧ q.2.1 0 = s ∧ q.2.2 0 = a) then α q else 0
        intro v s a w hw
        rw [sum_Q_succ]
        simp only [qcons_1_zero, qcons_21_zero, qcons_22_zero, hαc]
        rw [Fintype.sum_eq_single v (fun b hb => by simp [hb])]
        rw [Fintype.sum_eq_single s (fun b hb => by simp [hb])]
        rw [Fintype.sum_eq_single a (fun b hb => by simp [hb])]
        simp only [if_pos (show v = v ∧ s = s ∧ a = a from ⟨rfl, rfl, rfl⟩), and_self, if_true]
        rw [hF v s a, hw]; rfl
      · intro v s a w hw
        show y k.succ v s a = ∑ q, if (q.1 (Fin.succ (Fin.castSucc k)) = v ∧ q.2.1 k.succ = s ∧
          q.2.2 k.succ = a) then α q else 0
        rw [sum_Q_succ]
        simp only [qcons_1_succ, qcons_21_succ, qcons_22_succ, hαc]
        have : ∀ v' s' a' q', (if (q'.1 k.castSucc = v ∧ q'.2.1 k = s ∧ q'.2.2 k = a) then
            F v' s' a' q' else 0) =
            (if (q'.1 k.castSucc = v ∧ q'.2.1 k = s ∧ q'.2.2 k = a) then α' q' else 0) *
              ((if succ 0 v' s' a' = some (q'.1 0) then y 0 v' s' a' else 0) / m' (q'.1 0)) := by
          intro v' s' a' q'
          simp only [F]
          split_ifs <;> ring
        simp only [this]
        rw [swap4]
        simp only [← Finset.mul_sum, ← Finset.sum_div]
        rw [hα'y k v s a w hw]
        refine Finset.sum_congr rfl fun q' _ => ?_
        show _ = _ * (m' (q'.1 0) / m' (q'.1 0))
        by_cases h0' : m' (q'.1 0) = 0
        · simp [hzero q' h0']
        · rw [div_self h0', mul_one]

end FlowDec

namespace ECAux
open SelfAdaptingFNR
variable {J K T : ℕ}

lemma flow_mass (M : WDP J K T) (x : M.FlowVar) (hx : M.FlowConstraints x) :
    ∀ t, t < T → ∀ j, ∑ s : M.S t j, ∑ a ∈ M.A t j s, x t j s a = 1 := by
  intro t
  induction t with
  | zero =>
    intro hT j
    rw [Fintype.sum_eq_single (M.s0 j) (fun s hs => absurd (M.S0_singleton j s) hs)]
    exact hx.1 hT j
  | succ t ih =>
    intro ht j
    rw [Finset.sum_congr rfl fun s _ => hx.2.1 t ht j s, Finset.sum_comm]
    rw [← ih (by omega) j]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' ha' => ?_
    rw [← Finset.sum_mul, M.P_sum_one t j s' a' ha', one_mul]

lemma sum_A_univ (M : WDP J K T) (t : ℕ) (j : Fin J) (s : M.S t j) (f : M.Act t j → ℝ)
    (hf : ∀ a, f a ≠ 0 → a ∈ M.A t j s) : ∑ a ∈ M.A t j s, f a = ∑ a, f a := by
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  by_contra h; exact ha (hf a h)

lemma ite_aux (c c' : Prop) [Decidable c] [Decidable c'] (r : ℝ) (h : c ↔ c') :
    (if c then r else 0) = r * (if c' then 1 else 0) := by
  by_cases hc : c
  · simp [hc, h.1 hc]
  · simp [hc, mt h.2 hc]

lemma path_sum {M : WDP J K T} {t : ℕ} (N : LayeredNetwork M t)
    (g : FlowDec.Q J N.V (M.S t) (M.Act t) → ℝ)
    (hg : ∀ q, g q ≠ 0 → ∀ j, N.succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ)) :
    ∑ p : N.Path, g p.1 = ∑ q, g q := by
  have := Finset.sum_subtype (F := LayeredNetwork.instFintypePath N)
    (Finset.univ.filter fun q : FlowDec.Q J N.V (M.S t) (M.Act t) =>
      q.1 0 = N.root ∧ ∀ j : Fin J, N.succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ))
    (fun q => by simp) g
  refine Eq.trans this.symm ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · by_contra hne
    exact h ⟨N.root_unique _, hg q (Ne.symm hne)⟩

theorem ec2 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) (t : ℕ) (ht : t < T) :
    ∃ α : (N t).Path → ℝ, (∀ p, 0 ≤ α p ∧ α p ≤ 1) ∧ ∑ p, α p = 1 ∧
      ∀ (j : Fin J) (v : (N t).V j.castSucc) (s : M.S t j) (a : M.Act t j)
        (v' : (N t).V j.succ), (N t).succ j v s a = some v' →
        y t j v s a =
          ∑ p : (N t).Path,
            α p * (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0) := by
  have hfeasA : ∀ j v s a, ((N t).succ j v s a).isSome → a ∈ M.A t j s := by
    intro j v s a h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    exact (N t).succ_feasible j v s a w hw
  obtain ⟨α, hα0, hαv, hαm, hαy⟩ := FlowDec.decomp J (N t).V (M.S t) (M.Act t) (N t).succ
    (fun j v s a => y t j v s a) (fun _ => 1)
    (fun j v s a w h => hxy.2.2.2 t ht j v s a ((N t).succ_feasible j v s a w h))
    (fun _ => zero_le_one)
    (by
      intro h
      show ∀ v : (N t).V (Fin.castSucc ⟨0, h⟩), (1:ℝ) = ∑ s, ∑ a,
        if ((N t).succ ⟨0, h⟩ v s a).isSome then y t ⟨0, h⟩ v s a else 0
      intro v
      rw [← flow_mass M x hxy.1 t ht ⟨0, h⟩]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_A_univ M t ⟨0, h⟩ s]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [hxy.2.1 t ht ⟨0, h⟩ s a ha]
        have hv : ∀ v' : (N t).V (Fin.castSucc ⟨0, h⟩), v' = v := fun v' =>
          ((N t).root_unique v').trans ((N t).root_unique v).symm
        rw [LayeredNetwork.outNodes, Finset.sum_filter,
          Fintype.sum_eq_single v (fun b hb => absurd (hv b) hb)]
      · intro a ha
        by_contra hA
        exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ h'))]))
    (by
      intro j hj w
      have := hxy.2.2.1 t ht j hj w
      rw [Finset.sum_congr rfl fun s _ => (sum_A_univ M t _ s _ (fun a ha => by
        by_contra hA; exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ h'))])))] at this
      rw [this]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
      refine sum_A_univ M t _ s _ (fun a ha => ?_)
      by_contra hA
      exact ha (by rw [if_neg (fun h' => hA (hfeasA _ _ _ _ (by rw [h']; rfl)))]))
  have hval : ∀ q : FlowDec.Q J (N t).V (M.S t) (M.Act t), α q ≠ 0 →
      ∀ j, (N t).succ j (q.1 j.castSucc) (q.2.1 j) (q.2.2 j) = some (q.1 j.succ) := hαv
  have hsum : ∑ p : (N t).Path, α p.1 = 1 := by
    rw [path_sum (N t) α hval, ← hαm (N t).root]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [if_pos ((N t).root_unique _)]
  refine ⟨fun p => α p.1, fun p => ⟨hα0 _, ?_⟩, hsum, ?_⟩
  · rw [← hsum]
    exact Finset.single_le_sum (f := fun p : (N t).Path => α p.1) (fun p _ => hα0 _)
      (Finset.mem_univ p)
  · intro j v s a v' hv'
    rw [hαy j v s a v' hv']
    rw [← path_sum (N t)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact ite_aux _ _ _ Iff.rfl
    · intro q hq
      apply hval q
      intro h; apply hq; simp [h]

end ECAux


namespace FNRAux
open SelfAdaptingFNR
variable {J K T : ℕ}

theorem fnr_dlag (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) :
    M.DLAGFeasible x := by
  refine ⟨hxy.1, fun t ht k => ?_⟩
  obtain ⟨α, hα, hsum, hy⟩ := ECAux.ec2 M N x y hxy t ht
  have hpath : ∀ (p : (N t).Path) (j : Fin J),
      (N t).succ j (p.node j.castSucc) (p.st j) (p.act j) = some (p.node j.succ) :=
    fun p j => p.2.2 j
  have hx : ∀ j s a, a ∈ M.A t j s →
      x t j s a = ∑ p : (N t).Path, α p * (if p.st j = s ∧ p.act j = a then 1 else 0) := by
    intro j s a ha
    rw [hxy.2.1 t ht j s a ha, LayeredNetwork.outNodes, Finset.sum_filter]
    have h1 : ∀ v, (if ((N t).succ j v s a).isSome then y t j v s a else 0) =
        ∑ p : (N t).Path, α p *
          (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0) := by
      intro v
      split_ifs with hs
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        exact hy j v s a w hw
      · symm
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg, mul_zero]
        rintro ⟨h1, h2, h3⟩
        apply hs
        rw [← h1, ← h2, ← h3, hpath p j]; rfl
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single (p.node j.castSucc)]
    · by_cases hc : p.st j = s ∧ p.act j = a
      · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]
    · intro v hv
      rw [if_neg (fun h => hv h.1.symm), mul_zero]
  have hj : ∀ j, ∑ s : M.S t j, ∑ a ∈ M.A t j s, x t j s a * M.C t k j s a =
      ∑ p : (N t).Path, α p * M.C t k j (p.st j) (p.act j) := by
    intro j
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a ha => by rw [hx j s a ha]]
    simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single (p.st j)]
    · have hmem : p.act j ∈ M.A t j (p.st j) :=
        (N t).succ_feasible j _ _ _ _ (hpath p j)
      rw [Finset.sum_eq_single_of_mem (p.act j) hmem]
      · rw [if_pos ⟨rfl, rfl⟩, mul_one]
      · intro b _ hb
        rw [if_neg (fun h => hb h.2.symm), mul_zero, zero_mul]
    · intro s hs
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (fun h => hs h.1.symm), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
  have hfeas : ∀ p : (N t).Path, ∑ j, M.C t k j (p.st j) (p.act j) ≤ M.b k := by
    intro p
    have : p.labels ∈ M.feasiblePairs t := by
      rw [← (hN t ht).2]; exact ⟨p, rfl⟩
    exact this.2 k
  calc ∑ p : (N t).Path, ∑ j, α p * M.C t k j (p.st j) (p.act j)
      = ∑ p : (N t).Path, α p * ∑ j, M.C t k j (p.st j) (p.act j) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ p : (N t).Path, α p * M.b k :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hfeas p) (hα p).1
    _ = M.b k := by rw [← Finset.sum_mul, hsum, one_mul]

end FNRAux

open SelfAdaptingFNR in
theorem solution {J K T : ℕ} (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x : M.FlowVar) (y : M.ArcVar N) (hxy : M.FNRFeasible N x y) :
    M.DLAGFeasible x :=
  FNRAux.fnr_dlag M N hN x y hxy
