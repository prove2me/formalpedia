-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_timer_causal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:16.065058+00:00
-- url     : https://prove2.me/submissions/1e13a859-d059-45fa-9269-f95967b807ba

import Theorems.hex_88.hex_40.Thm_MLAMaxDelay_RandomizedTimer_rc_busy_block_cost_ge

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false

namespace RC_CA

theorem split_unique {α : Type} (P : α → Prop) : ∀ (A B A' B' : List α),
    A ++ B = A' ++ B' → (∀ x ∈ A, ¬ P x) → (∀ x ∈ A', ¬ P x) →
    (∀ x ∈ B, P x) → (∀ x ∈ B', P x) → A = A' ∧ B = B'
  | [], B, [], B', h, _, _, _, _ => ⟨rfl, by simpa using h⟩
  | [], B, y :: A', B', h, _, h2, h3, _ => by
      exfalso
      cases B with
      | nil => simp at h
      | cons x B =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact h2 y (by simp) (h.1 ▸ h3 x (by simp))
  | x :: A, B, [], B', h, h1, _, _, h4 => by
      exfalso
      cases B' with
      | nil => simp at h
      | cons y B' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact h1 x (by simp) (h.1 ▸ h4 y (by simp))
  | x :: A, B, y :: A', B', h, h1, h2, h3, h4 => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := split_unique P A B A' B' h (fun z hz => h1 z (by simp [hz]))
        (fun z hz => h2 z (by simp [hz])) h3 h4
      exact ⟨by rw [this.1], this.2⟩

theorem filter_mergeSort {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (total : ∀ a b, le a b || le b a)
    (p : α → Bool) : ∀ l : List α, (l.mergeSort le).filter p = (l.filter p).mergeSort le
  | [] => by simp
  | a :: l => by
    have ih := filter_mergeSort le trans total p l
    obtain ⟨l1, l2, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    rw [h1]
    by_cases hp : p a
    · rw [List.filter_cons_of_pos hp]
      obtain ⟨m1, m2, g1, g2, g3⟩ := List.mergeSort_cons trans total a (l.filter p)
      rw [g1]
      rw [h2, g2, List.filter_append] at ih
      have s1 := List.pairwise_mergeSort trans total (a :: l)
      rw [h1] at s1
      have s2 := List.pairwise_mergeSort trans total (a :: l.filter p)
      rw [g1] at s2
      have hl2 : ∀ x ∈ l2.filter p, le a x = true := by
        intro x hx
        have hx' : x ∈ l2 := (List.mem_filter.1 hx).1
        rw [List.pairwise_append] at s1
        exact List.rel_of_pairwise_cons s1.2.1 hx'
      have hm2 : ∀ x ∈ m2, le a x = true := by
        intro x hx
        rw [List.pairwise_append] at s2
        exact List.rel_of_pairwise_cons s2.2.1 hx
      have := split_unique (fun x => le a x = true) _ _ _ _ ih
        (fun x hx => by simpa using h3 x (List.mem_filter.1 hx).1)
        (fun x hx => by simpa using g3 x hx) hl2 hm2
      rw [List.filter_append, List.filter_cons_of_pos hp, this.1, this.2]
    · rw [List.filter_cons_of_neg hp, ← ih, h2, List.filter_append, List.filter_append,
        List.filter_cons_of_neg hp]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem footprint_congr (T : WeightedTree V) {I J : Input V} {A : Finset ℕ}
    (h : ∀ r ∈ A, I.location r = J.location r) : footprint T I A = footprint T J A := by
  unfold footprint
  ext v
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h1 | ⟨r, hr, ha⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨r, hr, by rwa [← h r hr]⟩
  · rintro (h1 | ⟨r, hr, ha⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨r, hr, by rwa [h r hr]⟩

theorem kappa_congr (T : WeightedTree V) {I J : Input V} {A : Finset ℕ}
    (h : ∀ r ∈ A, I.location r = J.location r) : kappa T I A = kappa T J A := by
  unfold kappa; rw [footprint_congr T h]

theorem firstArrival_congr {I J : Input V} {A : Finset ℕ}
    (h : ∀ r ∈ A, I.arrival r = J.arrival r) : firstArrival I A = firstArrival J A := by
  unfold firstArrival
  have he : A.image I.arrival = A.image J.arrival := Finset.image_congr (fun r hr => h r hr)
  split_ifs with hA
  · congr 1
  · rfl

theorem offlineAlgorithm_congr (T : WeightedTree V) {I J : Input V}
    (hreq : I.requests = J.requests)
    (hag : ∀ r ∈ I.requests, I.arrival r = J.arrival r ∧ I.location r = J.location r) :
    offlineAlgorithm T I = offlineAlgorithm T J := by
  have hep : epochs I = epochs J := by
    unfold epochs
    have : I.requests.image I.arrival = J.requests.image J.arrival := by
      rw [← hreq]; exact Finset.image_congr (fun r hr => (hag r hr).1)
    rw [this]
  have hET : epochTime I = epochTime J := by funext i; unfold epochTime; rw [hep]
  have hIR : intervalRequests I = intervalRequests J := by
    funext i j
    unfold intervalRequests
    ext r
    simp only [Finset.mem_filter, ← hreq, hep]
    constructor
    · rintro ⟨hr, h⟩; exact ⟨hr, by rwa [← (hag r hr).1]⟩
    · rintro ⟨hr, h⟩; exact ⟨hr, by rwa [(hag r hr).1]⟩
  have hFPR : ∀ p q, footprint T I (intervalRequests I p q) =
      footprint T J (intervalRequests J p q) := by
    intro p q
    rw [footprint_congr T (fun r hr => (hag r (Finset.mem_of_subset (by
      unfold intervalRequests; exact Finset.filter_subset _ _) hr)).2), hIR]
  have hC : intervalC T I = intervalC T J := by
    funext i j; unfold intervalC kappa; rw [hFPR]
  have hcand : dpCandidate T I = dpCandidate T J := by
    funext tab j p; unfold dpCandidate; rw [hC, hET]
  have hbest : bestPredecessor T I = bestPredecessor T J := by
    funext tab j; unfold bestPredecessor; rw [hcand]
  have hdp : ∀ j, dpTable T I j = dpTable T J j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [dpTable]
      rw [ih, hbest, hcand, hET, hFPR]
  unfold offlineAlgorithm
  rw [hdp, hep]


theorem obs_mem {I J : Input V} {t : ℝ} (h : observed I t = observed J t) {r : ℕ}
    (hr : r ∈ I.requests) (ht : I.arrival r ≤ t) :
    r ∈ J.requests ∧ J.arrival r = I.arrival r ∧ J.location r = I.location r := by
  have hm : (r, I.arrival r, I.location r) ∈ observed I t := by
    unfold observed
    exact Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨hr, ht⟩, rfl⟩
  rw [h] at hm
  unfold observed at hm
  obtain ⟨r', hr', he⟩ := Finset.mem_image.1 hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, h2, h3⟩ := he
  exact ⟨(Finset.mem_filter.1 hr').1, h2, h3⟩

theorem filterLe_eq {I J : Input V} {t : ℝ} (h : observed I t = observed J t) :
    I.requests.filter (fun r => I.arrival r ≤ t) = J.requests.filter (fun r => J.arrival r ≤ t) := by
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hr, ht⟩
    obtain ⟨h1, h2, -⟩ := obs_mem h hr ht
    exact ⟨h1, h2 ▸ ht⟩
  · rintro ⟨hr, ht⟩
    obtain ⟨h1, h2, -⟩ := obs_mem h.symm hr ht
    exact ⟨h1, h2 ▸ ht⟩

theorem sorted_split (t : ℝ) : ∀ L : List ℝ, L.Pairwise (· ≤ ·) →
    L = L.filter (fun x => decide (x ≤ t)) ++ L.filter (fun x => !decide (x ≤ t))
  | [] => fun _ => rfl
  | a :: l => fun h => by
    have ih := sorted_split t l (List.pairwise_cons.1 h).2
    by_cases ha : a ≤ t
    · simp only [List.filter_cons, ha, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact congrArg _ ih
    · have hl : ∀ x ∈ l, ¬ x ≤ t := fun x hx hx' =>
        ha (le_trans ((List.pairwise_cons.1 h).1 x hx) hx')
      have e1 : l.filter (fun x => decide (x ≤ t)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simpa using hl x hx
      have e2 : l.filter (fun x => !decide (x ≤ t)) = l := by
        rw [List.filter_eq_self]; intro x hx; simpa using hl x hx
      simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        e1, e2, List.nil_append]

theorem epochs_pairwise (I : Input V) : (epochs I).Pairwise (· ≤ ·) := by
  unfold epochs; exact Finset.pairwise_sort _ _

theorem epochs_filterLe (I : Input V) (t : ℝ) :
    (epochs I).filter (fun x => decide (x ≤ t)) =
      ((I.requests.filter (fun r => I.arrival r ≤ t)).image I.arrival).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise (le := fun a b => a ≤ b)
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · exact (epochs_pairwise I).filter _
  · exact Finset.pairwise_sort _ _
  · rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_filter, epochs, Finset.mem_sort, Finset.mem_image, Finset.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, ht⟩; exact ⟨r, ⟨hr, ht⟩, rfl⟩
      · rintro ⟨r, ⟨hr, ht⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, ht⟩
    · exact (Finset.sort_nodup _ _).filter _
    · exact Finset.sort_nodup _ _


theorem step_none (T : WeightedTree V) (K : Input V) (θ : ℝ) (st : TimerState) (a : ℝ)
    (h : st.active = none) :
    timerStep T K θ st a = ⟨some (K.requests.filter (fun r => K.arrival r = a)), st.completed⟩ := by
  unfold timerStep; rw [h]

theorem step_le (T : WeightedTree V) (K : Input V) (θ : ℝ) (st : TimerState) (a : ℝ) (B : Finset ℕ)
    (h : st.active = some B) (ha : a ≤ deadline T K θ B) :
    timerStep T K θ st a = ⟨some (B ∪ K.requests.filter (fun r => K.arrival r = a)), st.completed⟩ := by
  unfold timerStep; rw [h]; simp only [ha, ↓reduceIte]

theorem step_gt (T : WeightedTree V) (K : Input V) (θ : ℝ) (st : TimerState) (a : ℝ) (B : Finset ℕ)
    (h : st.active = some B) (ha : ¬ a ≤ deadline T K θ B) :
    timerStep T K θ st a = ⟨some (K.requests.filter (fun r => K.arrival r = a)),
      st.completed ++ [⟨B, deadline T K θ B⟩]⟩ := by
  unfold timerStep; rw [h]; simp only [ha, ↓reduceIte]


noncomputable def fin (T : WeightedTree V) (K : Input V) (θ : ℝ) (st : TimerState) :
    List TimedBatch :=
  match st.active with
  | none => st.completed
  | some B => st.completed ++ [⟨B, deadline T K θ B⟩]

theorem timerBlocks_eq (T : WeightedTree V) (K : Input V) (θ : ℝ) :
    timerBlocks T K θ = fin T K θ ((epochs K).foldl (timerStep T K θ) ⟨none, []⟩) := rfl

theorem post_run (T : WeightedTree V) (K : Input V) (θ t : ℝ) : ∀ (L : List ℝ) (st : TimerState),
    (∀ a ∈ L, t < a ∧ a ∈ epochs K) →
    ∃ Y1 Y2 : List TimedBatch, fin T K θ (L.foldl (timerStep T K θ) st) = st.completed ++ Y1 ++ Y2 ∧
      (∀ y ∈ Y2, ∃ r ∈ y.batch, t < K.arrival r) ∧
      (Y1 = [] ∨ ∃ B0, st.active = some B0 ∧ Y1 = [⟨B0, deadline T K θ B0⟩]) ∧
      (∀ B0, st.active = some B0 → deadline T K θ B0 ≤ t → Y1 = [⟨B0, deadline T K θ B0⟩])
  | [], st, _ => by
    cases h : st.active with
    | none => exact ⟨[], [], by simp [fin, h], by simp, Or.inl rfl, by simp⟩
    | some B0 =>
      exact ⟨[⟨B0, deadline T K θ B0⟩], [], by simp [fin, h], by simp, Or.inr ⟨B0, rfl, rfl⟩,
        by intro B h' _; cases h'; rfl⟩
  | a :: L, st, hL => by
    have ha := hL a (by simp)
    have hL' : ∀ x ∈ L, t < x ∧ x ∈ epochs K := fun x hx => hL x (by simp [hx])
    obtain ⟨r, hr, hra⟩ : ∃ r ∈ K.requests, K.arrival r = a := by
      have := ha.2; unfold epochs at this
      rw [Finset.mem_sort, Finset.mem_image] at this; exact this
    have hrR : r ∈ K.requests.filter (fun r => K.arrival r = a) := Finset.mem_filter.2 ⟨hr, hra⟩
    rw [List.foldl_cons]
    cases h : st.active with
    | none =>
      rw [step_none T K θ st a h]
      obtain ⟨Y1, Y2, he, h2, h3, -⟩ := post_run T K θ t L _ hL'
      refine ⟨[], Y1 ++ Y2, by simpa using he, ?_, Or.inl rfl, by simp⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases h3 with h3 | ⟨B0, hB0, h3⟩
        · simp [h3] at hy
        · simp only at hB0; cases hB0; rw [h3] at hy; simp only [List.mem_singleton] at hy
          subst hy; exact ⟨r, hrR, hra ▸ ha.1⟩
      · exact h2 y hy
    | some B =>
      by_cases hle : a ≤ deadline T K θ B
      · rw [step_le T K θ st a B h hle]
        obtain ⟨Y1, Y2, he, h2, h3, -⟩ := post_run T K θ t L _ hL'
        refine ⟨[], Y1 ++ Y2, by simpa using he, ?_, Or.inl rfl, ?_⟩
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · rcases h3 with h3 | ⟨B0, hB0, h3⟩
            · simp [h3] at hy
            · simp only at hB0; cases hB0; rw [h3] at hy; simp only [List.mem_singleton] at hy
              subst hy; exact ⟨r, Finset.mem_union_right _ hrR, hra ▸ ha.1⟩
          · exact h2 y hy
        · intro B0 hB0 hdl
          cases hB0; linarith [ha.1]
      · rw [step_gt T K θ st a B h hle]
        obtain ⟨Y1, Y2, he, h2, h3, -⟩ := post_run T K θ t L ⟨some (K.requests.filter
          (fun r => K.arrival r = a)), st.completed ++ [⟨B, deadline T K θ B⟩]⟩ hL'
        refine ⟨[⟨B, deadline T K θ B⟩], Y1 ++ Y2, by rw [he]; simp, ?_, Or.inr ⟨B, rfl, rfl⟩, ?_⟩
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · rcases h3 with h3 | ⟨B0, hB0, h3⟩
            · simp [h3] at hy
            · simp only at hB0; cases hB0; rw [h3] at hy; simp only [List.mem_singleton] at hy
              subst hy; exact ⟨r, hrR, hra ▸ ha.1⟩
          · exact h2 y hy
        · intro B0 hB0 _; cases hB0; rfl

theorem le_lastArrival (I : Input V) {A : Finset ℕ} {r : ℕ} (hr : r ∈ A) :
    I.arrival r ≤ lastArrival I A := by
  unfold lastArrival
  rw [dif_pos ⟨r, hr⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hr)

theorem filter_blocks (T : WeightedTree V) (K : Input V) (θ t : ℝ) (st : TimerState)
    (Y1 Y2 : List TimedBatch) (he : timerBlocks T K θ = st.completed ++ Y1 ++ Y2)
    (h2 : ∀ y ∈ Y2, ∃ r ∈ y.batch, t < K.arrival r)
    (h3 : Y1 = [] ∨ ∃ B0, st.active = some B0 ∧ Y1 = [⟨B0, deadline T K θ B0⟩])
    (h4 : ∀ B0, st.active = some B0 → deadline T K θ B0 ≤ t → Y1 = [⟨B0, deadline T K θ B0⟩])
    (hb : ∀ b ∈ timerBlocks T K θ, lastArrival K b.batch ≤ b.time) :
    (timerBlocks T K θ).filter (fun b => decide (b.time ≤ t)) =
      st.completed.filter (fun b => decide (b.time ≤ t)) ++
        (match st.active with
         | none => []
         | some B0 => if deadline T K θ B0 ≤ t then [⟨B0, deadline T K θ B0⟩] else []) := by
  have hY2 : Y2.filter (fun b => decide (b.time ≤ t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨r, hr, hrt⟩ := h2 y hy
    have hyb : y ∈ timerBlocks T K θ := by rw [he]; simp [hy]
    have := hb y hyb
    have := le_lastArrival K hr
    simp only [decide_eq_true_eq, not_le]
    linarith
  rw [he, List.filter_append, List.filter_append, hY2, List.append_nil]
  congr 1
  cases h : st.active with
  | none =>
    rcases h3 with h3 | ⟨B0, hB0, -⟩
    · simp [h3]
    · rw [h] at hB0; cases hB0
  | some B0 =>
    simp only
    split_ifs with hdl
    · rw [h4 B0 h hdl]; simp [hdl]
    · rcases h3 with h3 | ⟨B1, hB1, h3⟩
      · simp [h3]
      · rw [h] at hB1; cases hB1; rw [h3]; simp [hdl]


section core
variable (T : WeightedTree V) (θ t : ℝ) (K1 K2 : Input V)
  (hF : K1.requests.filter (fun r => K1.arrival r ≤ t) = K2.requests.filter (fun r => K2.arrival r ≤ t))
  (hag : ∀ r ∈ K1.requests.filter (fun r => K1.arrival r ≤ t),
    K1.arrival r = K2.arrival r ∧ K1.location r = K2.location r)
include hF hag

theorem dl_congr (B : Finset ℕ) (hB : B ⊆ K1.requests.filter (fun r => K1.arrival r ≤ t)) :
    deadline T K1 θ B = deadline T K2 θ B := by
  have h1 : B ⊆ K1.requests := hB.trans (Finset.filter_subset _ _)
  have h2 : B ⊆ K2.requests := (hF ▸ hB).trans (Finset.filter_subset _ _)
  unfold deadline
  rw [firstArrival_congr (fun r hr => (hag r (hB hr)).1),
    kappa_congr T (fun r hr => (hag r (hB hr)).2)]
  congr 3
  apply offlineAlgorithm_congr
  · simp only [restrictInput, Finset.inter_eq_right.2 h1, Finset.inter_eq_right.2 h2]
  · intro r hr
    simp only [restrictInput, Finset.mem_inter] at hr ⊢
    exact hag r (hB hr.2)

def Inv (F : Finset ℕ) (st : TimerState) : Prop :=
  (∀ B, st.active = some B → B ⊆ F) ∧ (∀ b ∈ st.completed, b.batch ⊆ F)

theorem pre_step (a : ℝ) (ha : a ≤ t) (st : TimerState)
    (hst : Inv (K1.requests.filter (fun r => K1.arrival r ≤ t)) st) :
    timerStep T K1 θ st a = timerStep T K2 θ st a ∧
      Inv (K1.requests.filter (fun r => K1.arrival r ≤ t)) (timerStep T K1 θ st a) := by
  set F := K1.requests.filter (fun r => K1.arrival r ≤ t) with hFdef
  have hR : K1.requests.filter (fun r => K1.arrival r = a) =
      K2.requests.filter (fun r => K2.arrival r = a) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hra⟩
      have hrF : r ∈ F := Finset.mem_filter.2 ⟨hr, hra ▸ ha⟩
      have hrF2 := hrF; rw [hF] at hrF2
      exact ⟨(Finset.mem_filter.1 hrF2).1, (hag r hrF).1 ▸ hra⟩
    · rintro ⟨hr, hra⟩
      have hrF2 : r ∈ K2.requests.filter (fun r => K2.arrival r ≤ t) :=
        Finset.mem_filter.2 ⟨hr, hra ▸ ha⟩
      have hrF := hrF2; rw [← hF] at hrF
      exact ⟨(Finset.mem_filter.1 hrF).1, (hag r hrF).1 ▸ hra⟩
  have hRF : K1.requests.filter (fun r => K1.arrival r = a) ⊆ F := by
    intro r hr
    obtain ⟨hr, hra⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_filter.2 ⟨hr, hra ▸ ha⟩
  cases h : st.active with
  | none =>
    rw [step_none T K1 θ st a h, step_none T K2 θ st a h, hR]
    refine ⟨rfl, ?_, hst.2⟩
    intro B hB; cases hB; rw [← hR]; exact hRF
  | some B =>
    have hBF := hst.1 B h
    have hdl := dl_congr T θ t K1 K2 hF hag B hBF
    by_cases hle : a ≤ deadline T K1 θ B
    · rw [step_le T K1 θ st a B h hle, step_le T K2 θ st a B h (hdl ▸ hle), hR]
      refine ⟨rfl, ?_, hst.2⟩
      intro B' hB'; cases hB'; rw [← hR]; exact Finset.union_subset hBF hRF
    · rw [step_gt T K1 θ st a B h hle, step_gt T K2 θ st a B h (hdl ▸ hle), hR, hdl]
      refine ⟨rfl, ?_, ?_⟩
      · intro B' hB'; cases hB'; rw [← hR]; exact hRF
      · intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hst.2 b hb
        · simp only [List.mem_singleton] at hb; subst hb; exact hBF

theorem pre_run : ∀ (L : List ℝ), (∀ a ∈ L, a ≤ t) → ∀ st : TimerState,
    Inv (K1.requests.filter (fun r => K1.arrival r ≤ t)) st →
    L.foldl (timerStep T K1 θ) st = L.foldl (timerStep T K2 θ) st ∧
      Inv (K1.requests.filter (fun r => K1.arrival r ≤ t)) (L.foldl (timerStep T K1 θ) st)
  | [], _, st, hst => ⟨rfl, hst⟩
  | a :: L, hL, st, hst => by
    obtain ⟨e, hinv⟩ := pre_step T θ t K1 K2 hF hag a (hL a (by simp)) st hst
    simp only [List.foldl_cons]
    rw [← e]
    exact pre_run L (fun x hx => hL x (by simp [hx])) _ hinv

theorem timer_core
    (hb1 : ∀ b ∈ timerBlocks T K1 θ, lastArrival K1 b.batch ≤ b.time)
    (hb2 : ∀ b ∈ timerBlocks T K2 θ, lastArrival K2 b.batch ≤ b.time) :
    (timerServices T K1 θ).filter (fun s => decide (s.1 ≤ t)) =
      (timerServices T K2 θ).filter (fun s => decide (s.1 ≤ t)) := by
  set F := K1.requests.filter (fun r => K1.arrival r ≤ t) with hFdef
  set pre := (epochs K1).filter (fun x => decide (x ≤ t)) with hpre
  have hpre2 : (epochs K2).filter (fun x => decide (x ≤ t)) = pre := by
    rw [hpre, epochs_filterLe, epochs_filterLe, ← hF]
    congr 1
    exact Finset.image_congr (fun r hr => ((hag r hr).1).symm)
  have hs1 := sorted_split t (epochs K1) (epochs_pairwise K1)
  have hs2 := sorted_split t (epochs K2) (epochs_pairwise K2)
  rw [hpre2] at hs2
  have hpost : ∀ K : Input V, ∀ a ∈ (epochs K).filter (fun x => !decide (x ≤ t)),
      t < a ∧ a ∈ epochs K := by
    intro K a ha
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    exact ⟨by simpa using h2, h1⟩
  have hinit : Inv F ⟨none, []⟩ := ⟨by simp, by simp⟩
  obtain ⟨e0, hinv0⟩ := pre_run T θ t K1 K2 hF hag pre
    (fun a ha => by simpa using (List.mem_filter.1 ha).2) ⟨none, []⟩ hinit
  set st0 := pre.foldl (timerStep T K1 θ) ⟨none, []⟩ with hst0
  obtain ⟨Y1, Y2, he1, h21, h31, h41⟩ := post_run T K1 θ t _ st0 (hpost K1)
  obtain ⟨Z1, Z2, he2, h22, h32, h42⟩ := post_run T K2 θ t _ st0 (hpost K2)
  have hB1 : timerBlocks T K1 θ = st0.completed ++ Y1 ++ Y2 := by
    rw [timerBlocks_eq, hs1, List.foldl_append, ← he1]
  have hB2 : timerBlocks T K2 θ = st0.completed ++ Z1 ++ Z2 := by
    rw [timerBlocks_eq, hs2, List.foldl_append, ← e0, ← he2]
  have f1 := filter_blocks T K1 θ t st0 Y1 Y2 hB1 h21 h31 h41 hb1
  have f2 := filter_blocks T K2 θ t st0 Z1 Z2 hB2 h22 h32 h42 hb2
  have hW : (match st0.active with
         | none => []
         | some B0 => if deadline T K1 θ B0 ≤ t then [⟨B0, deadline T K1 θ B0⟩] else [] :
           List TimedBatch) =
      (match st0.active with
         | none => []
         | some B0 => if deadline T K2 θ B0 ≤ t then [⟨B0, deadline T K2 θ B0⟩] else []) := by
    cases h : st0.active with
    | none => rfl
    | some B0 =>
      simp only
      rw [dl_congr T θ t K1 K2 hF hag B0 (hinv0.1 B0 h)]
  unfold timerServices
  rw [List.filter_map, List.filter_map]
  have hc : ∀ K : Input V, ((fun s : Service V => decide (s.1 ≤ t)) ∘
      (fun b : TimedBatch => (b.time, footprint T K b.batch))) = fun b => decide (b.time ≤ t) := by
    intro K; rfl
  rw [hc, hc, f1, f2, ← hW]
  apply List.map_congr_left
  intro b hb
  have hbF : b.batch ⊆ F := by
    rcases List.mem_append.1 hb with hb | hb
    · exact hinv0.2 b (List.mem_filter.1 hb).1
    · cases h : st0.active with
      | none => rw [h] at hb; simp at hb
      | some B0 =>
        rw [h] at hb
        simp only at hb
        split_ifs at hb
        · simp only [List.mem_singleton] at hb; subst hb; exact hinv0.1 B0 h
        · simp at hb
  simp only [Prod.mk.injEq, true_and]
  exact footprint_congr T (fun r hr => (hag r (hbF hr)).2)

end core


theorem zero_aux (T : WeightedTree V) (I : Input V) (t : ℝ) :
    List.filter (fun s => decide (s.1 ≤ t))
      (List.filter (fun s => decide (∃ r ∈ I.requests, I.arrival r = s.1 ∧ kappa T I {r} = 0))
        (List.map (fun a => (a, footprint T I (I.requests.filter
          (fun r => I.arrival r = a ∧ kappa T I {r} = 0)))) (epochs I))) =
    List.map (fun a => (a, footprint T I (I.requests.filter
          (fun r => I.arrival r = a ∧ kappa T I {r} = 0))))
      (((epochs I).filter (fun x => decide (x ≤ t))).filter
        (fun a => decide (∃ r ∈ I.requests, I.arrival r = a ∧ kappa T I {r} = 0))) := by
  rw [List.filter_filter, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  simp only [Function.comp_apply, Bool.and_comm]

theorem zero_part (T : WeightedTree V) {I J : Input V} {t : ℝ} (hobs : observed I t = observed J t) :
    List.filter (fun s => decide (s.1 ≤ t))
      (List.filter (fun s => decide (∃ r ∈ I.requests, I.arrival r = s.1 ∧ kappa T I {r} = 0))
        (List.map (fun a => (a, footprint T I (I.requests.filter
          (fun r => I.arrival r = a ∧ kappa T I {r} = 0)))) (epochs I))) =
    List.filter (fun s => decide (s.1 ≤ t))
      (List.filter (fun s => decide (∃ r ∈ J.requests, J.arrival r = s.1 ∧ kappa T J {r} = 0))
        (List.map (fun a => (a, footprint T J (J.requests.filter
          (fun r => J.arrival r = a ∧ kappa T J {r} = 0)))) (epochs J))) := by
  rw [zero_aux, zero_aux, epochs_filterLe, epochs_filterLe]
  have himg : (I.requests.filter (fun r => I.arrival r ≤ t)).image I.arrival =
      (J.requests.filter (fun r => J.arrival r ≤ t)).image J.arrival := by
    rw [← filterLe_eq hobs]
    exact Finset.image_congr (fun r hr => by
      obtain ⟨hr, ht⟩ := Finset.mem_filter.1 hr
      exact (obs_mem hobs hr ht).2.1.symm)
  rw [himg]
  have hmem : ∀ a ∈ ((J.requests.filter (fun r => J.arrival r ≤ t)).image J.arrival).sort
      (· ≤ ·), a ≤ t := by
    intro a ha
    rw [Finset.mem_sort, Finset.mem_image] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    exact (Finset.mem_filter.1 hr).2
  -- key: for a ≤ t, the zero sets agree
  have hset : ∀ a, a ≤ t → I.requests.filter (fun r => I.arrival r = a ∧ kappa T I {r} = 0) =
      J.requests.filter (fun r => J.arrival r = a ∧ kappa T J {r} = 0) := by
    intro a ha
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr, hra, hk⟩
      obtain ⟨h1, h2, h3⟩ := obs_mem hobs hr (hra ▸ ha)
      refine ⟨h1, h2 ▸ hra, ?_⟩
      rw [← hk]; exact kappa_congr T (fun x hx => by simp at hx; subst hx; exact h3)
    · rintro ⟨hr, hra, hk⟩
      obtain ⟨h1, h2, h3⟩ := obs_mem hobs.symm hr (hra ▸ ha)
      refine ⟨h1, h2 ▸ hra, ?_⟩
      rw [← hk]; exact kappa_congr T (fun x hx => by simp at hx; subst hx; exact h3)
  have hfil := List.filter_congr (l := ((J.requests.filter (fun r => J.arrival r ≤ t)).image
      J.arrival).sort (· ≤ ·))
    (p := fun a => decide (∃ r ∈ I.requests, I.arrival r = a ∧ kappa T I {r} = 0))
    (q := fun a => decide (∃ r ∈ J.requests, J.arrival r = a ∧ kappa T J {r} = 0)) (by
      intro a ha
      have hs := hset a (hmem a ha)
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨r, hr, h1, h2⟩
        have : r ∈ I.requests.filter (fun r => I.arrival r = a ∧ kappa T I {r} = 0) :=
          Finset.mem_filter.2 ⟨hr, h1, h2⟩
        rw [hs] at this
        exact ⟨r, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩
      · rintro ⟨r, hr, h1, h2⟩
        have : r ∈ J.requests.filter (fun r => J.arrival r = a ∧ kappa T J {r} = 0) :=
          Finset.mem_filter.2 ⟨hr, h1, h2⟩
        rw [← hs] at this
        exact ⟨r, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩)
  rw [hfil]
  apply List.map_congr_left
  intro a ha
  have hat := hmem a (List.mem_filter.1 ha).1
  rw [hset a hat]
  simp only [Prod.mk.injEq, true_and]
  apply footprint_congr
  intro r hr
  obtain ⟨hr, hra, -⟩ := Finset.mem_filter.1 hr
  exact (obs_mem hobs.symm hr (hra ▸ hat)).2.2

theorem pos_data (T : WeightedTree V) (I : Input V) :
    (positiveInput T I).requests = I.requests.filter (fun r => 0 < kappa T I {r}) ∧
    (positiveInput T I).arrival = I.arrival ∧ (positiveInput T I).location = I.location := by
  refine ⟨?_, rfl, rfl⟩
  ext r
  simp [positiveInput, restrictInput]

theorem busy_le (T : WeightedTree V) (I : Input V) (θ : ℝ) (h0 : 0 ≤ θ) :
    ∀ b ∈ timerBlocks T (positiveInput T I) θ,
      lastArrival (positiveInput T I) b.batch ≤ b.time := by
  have H := (rc_busy_block_cost_ge T I θ h0).2.1
  intro b hb
  obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨b', hb', hl, -⟩ := H k hk
  rw [List.getElem?_eq_getElem hk, hkb] at hb'
  cases hb'
  exact hl

end RC_CA

open RC_CA in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Causal (fun I => optTimer T I θ) := by
  intro I J t hobs
  unfold serviceHistory optTimer zeroServices
  simp only
  have htr : ∀ (a b c : Service V), decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
      decide (a.1 ≤ c.1) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; linarith
  have htot : ∀ (a b : Service V), (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  rw [filter_mergeSort _ htr htot, filter_mergeSort _ htr htot, List.filter_append,
    List.filter_append, zero_part T hobs]
  congr 2
  obtain ⟨hr1, ha1, hl1⟩ := pos_data T I
  obtain ⟨hr2, ha2, hl2⟩ := pos_data T J
  apply timer_core T θ t
  · ext r
    simp only [Finset.mem_filter, hr1, hr2, ha1, ha2]
    constructor
    · rintro ⟨⟨hr, hk⟩, ht⟩
      obtain ⟨h1, h2, h3⟩ := obs_mem hobs hr ht
      refine ⟨⟨h1, ?_⟩, h2 ▸ ht⟩
      rw [kappa_congr T (I := J) (J := I) (fun x hx => by simp at hx; subst hx; exact h3)]
      exact hk
    · rintro ⟨⟨hr, hk⟩, ht⟩
      obtain ⟨h1, h2, h3⟩ := obs_mem hobs.symm hr ht
      refine ⟨⟨h1, ?_⟩, h2 ▸ ht⟩
      rw [kappa_congr T (I := I) (J := J) (fun x hx => by simp at hx; subst hx; exact h3)]
      exact hk
  · intro r hr
    simp only [Finset.mem_filter, hr1, ha1] at hr
    obtain ⟨h1, h2, h3⟩ := obs_mem hobs hr.1.1 hr.2
    rw [ha1, ha2, hl1, hl2]
    exact ⟨h2.symm, h3.symm⟩
  · exact busy_le T I θ h0
  · exact busy_le T J θ h0
