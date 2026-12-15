-- Prove2me | solution 1 for SelfAdaptingFNR.dlp_feasible_to_fnr
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:37:25.896649+00:00
-- url     : https://prove2.me/submissions/327ed1c9-d5dd-4af8-a85f-faf565136507

import Mathlib
import Definitions.hex_8b.hex_02.Def_SelfAdaptingFNR_DLP
import Definitions.hex_23.hex_14.Def_SelfAdaptingFNR_FNR

open scoped Classical

lemma marg {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (f : ∀ i, X i → ℝ) (hf : ∀ i, ∑ x, f i x = 1) (j : ι) (s : X j) :
    ∑ S : (∀ i, X i), (if S j = s then 1 else 0) * ∏ i, f i (S i) = f j s := by
  let g : ∀ i, X i → ℝ := fun i x =>
    f i x * (if h : i = j then (if cast (congrArg X h) x = s then 1 else 0) else 1)
  have h1 : ∀ S : (∀ i, X i), (if S j = s then 1 else 0) * ∏ i, f i (S i) = ∏ i, g i (S i) := by
    intro S
    simp only [g, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun S _ => h1 S, ← Fintype.prod_sum]
  rw [Finset.prod_eq_single j]
  · simp only [g, dif_pos rfl, cast_eq]
    simp
  · intro b _ hb
    simp only [g, dif_neg hb, mul_one, hf b]
  · simp

lemma swap22 {α β γ δ : Type} (s1 : Finset α) (t1 : α → Finset β) (s2 : Finset γ)
    (t2 : γ → Finset δ) (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s1, ∑ b ∈ t1 a, ∑ c ∈ s2, ∑ d ∈ t2 c, f a b c d =
      ∑ c ∈ s2, ∑ d ∈ t2 c, ∑ a ∈ s1, ∑ b ∈ t1 a, f a b c d := by
  calc ∑ a ∈ s1, ∑ b ∈ t1 a, ∑ c ∈ s2, ∑ d ∈ t2 c, f a b c d
      = ∑ x ∈ s1.sigma t1, ∑ c ∈ s2, ∑ d ∈ t2 c, f x.1 x.2 c d := Finset.sum_sigma' _ _ _
    _ = ∑ x ∈ s1.sigma t1, ∑ y ∈ s2.sigma t2, f x.1 x.2 y.1 y.2 :=
        Finset.sum_congr rfl fun x _ => Finset.sum_sigma' _ _ _
    _ = ∑ y ∈ s2.sigma t2, ∑ x ∈ s1.sigma t1, f x.1 x.2 y.1 y.2 := Finset.sum_comm
    _ = ∑ y ∈ s2.sigma t2, ∑ a ∈ s1, ∑ b ∈ t1 a, f a b y.1 y.2 :=
        Finset.sum_congr rfl fun y _ => (Finset.sum_sigma' s1 t1 (fun a b => f a b y.1 y.2)).symm
    _ = _ := (Finset.sum_sigma' s2 t2 (fun c d => ∑ a ∈ s1, ∑ b ∈ t1 a, f a b c d)).symm

namespace D2F
open SelfAdaptingFNR
variable {J K T : ℕ}

noncomputable def xm (M : WDP J K T) (x'' : M.DLPVar) : M.FlowVar := fun t j s a =>
  ∑ S : (j : Fin J) → M.S t j, ∑ A ∈ M.actionSet t S,
    x'' t S A * (if S j = s ∧ A j = a then 1 else 0)

noncomputable def ym (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) :
    M.ArcVar N := fun t j v s a =>
  ∑ p : (N t).Path, x'' t p.st p.act *
    (if p.node j.castSucc = v ∧ p.st j = s ∧ p.act j = a then 1 else 0)

lemma mem_A (M : WDP J K T) {t : ℕ} {S : (j : Fin J) → M.S t j} {A : (j : Fin J) → M.Act t j}
    (h : A ∈ M.actionSet t S) (j : Fin J) : A j ∈ M.A t j (S j) :=
  ((M.mem_actionSet t S A).1 h).1 j

lemma sum_ind (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (g : M.S t j → M.Act t j → ℝ) :
    ∑ s, ∑ a ∈ M.A t j s, g s a * (if s0 = s ∧ a0 = a then 1 else 0) = g s0 a0 := by
  rw [Fintype.sum_eq_single s0]
  · rw [Finset.sum_eq_single_of_mem a0 h]
    · rw [if_pos ⟨rfl, rfl⟩, mul_one]
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm), mul_zero]
  · intro s hs
    exact Finset.sum_eq_zero fun a _ => by rw [if_neg (fun h => hs h.1.symm), mul_zero]

lemma sum_ind1 (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (s : M.S t j) :
    ∑ a ∈ M.A t j s, (if s0 = s ∧ a0 = a then (1:ℝ) else 0) = if s0 = s then 1 else 0 := by
  by_cases hs : s0 = s
  · subst hs
    rw [if_pos rfl, Finset.sum_eq_single_of_mem a0 h]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
  · rw [if_neg hs]; exact Finset.sum_eq_zero fun a _ => if_neg (fun h => hs h.1)

lemma sum_indP (M : WDP J K T) {t : ℕ} (j : Fin J) (s0 : M.S t j) (a0 : M.Act t j)
    (h : a0 ∈ M.A t j s0) (P : Prop) [Decidable P] (c : ℝ) :
    ∑ s, ∑ a ∈ M.A t j s, c * (if P ∧ s0 = s ∧ a0 = a then 1 else 0) =
      c * (if P then 1 else 0) := by
  by_cases hP : P
  · have := sum_ind M j s0 a0 h (fun _ _ => c)
    rw [if_pos hP, mul_one]
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases hc : s0 = s ∧ a0 = a
    · rw [if_pos ⟨hP, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · rw [if_neg hP, mul_zero]
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => by
      rw [if_neg (fun h => hP h.1), mul_zero]

lemma path_sum_labels (M : WDP J K T) {t : ℕ} (N : LayeredNetwork M t)
    (hN : N.IsFeasibilityNetwork)
    (f : ((j : Fin J) → M.S t j) → ((j : Fin J) → M.Act t j) → ℝ) :
    ∑ p : N.Path, f p.st p.act = ∑ S, ∑ A ∈ M.actionSet t S, f S A := by
  have e1 : ∑ p : N.Path, f p.st p.act =
      ∑ z ∈ Finset.univ.image (fun p : N.Path => p.labels), f z.1 z.2 :=
    (Finset.sum_image (f := fun z => f z.1 z.2) (s := Finset.univ)
      (fun a _ b _ h => hN.1 h)).symm
  have e2 : Finset.univ.image (fun p : N.Path => p.labels) =
      Finset.univ.filter (fun z => z ∈ M.feasiblePairs t) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    rw [← hN.2]; rfl
  rw [e1, e2, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A; simp [WDP.mem_actionSet]

lemma path_arc {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) (j : Fin J) :
    N.succ j (p.node j.castSucc) (p.st j) (p.act j) = some (p.node j.succ) := p.2.2 j

lemma path_A {M : WDP J K T} {t : ℕ} {N : LayeredNetwork M t} (p : N.Path) (j : Fin J) :
    p.act j ∈ M.A t j (p.st j) := N.succ_feasible j _ _ _ _ (path_arc p j)

lemma ite_sum {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (F : ι → ℝ) :
    (if c then ∑ i, F i else 0) = ∑ i, if c then F i else 0 := by
  split_ifs <;> simp

lemma L1 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) (t : ℕ)
    (j : Fin J) (w : (N t).V j.castSucc) :
    ∑ s, ∑ a ∈ M.A t j s, (if ((N t).succ j w s a).isSome then ym M N x'' t j w s a else 0) =
      ∑ p : (N t).Path, x'' t p.st p.act * (if p.node j.castSucc = w then 1 else 0) := by
  have h1 : ∀ s a, (if ((N t).succ j w s a).isSome then ym M N x'' t j w s a else 0) =
      ym M N x'' t j w s a := by
    intro s a
    split_ifs with hs
    · rfl
    · symm
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2, h3⟩
      apply hs
      rw [← h1, ← h2, ← h3, path_arc p j]; rfl
  simp only [h1]
  simp only [ym]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact sum_indP M j (p.st j) (p.act j) (path_A p j) _ _

lemma R1 (M : WDP J K T) (N : (t : ℕ) → LayeredNetwork M t) (x'' : M.DLPVar) (t : ℕ)
    (j : Fin J) (w : (N t).V j.succ) :
    ∑ v' : (N t).V j.castSucc, ∑ s', ∑ a' ∈ M.A t j s',
        (if (N t).succ j v' s' a' = some w then ym M N x'' t j v' s' a' else 0) =
      ∑ p : (N t).Path, x'' t p.st p.act * (if p.node j.succ = w then 1 else 0) := by
  simp only [ym, ite_sum]
  rw [Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun s' _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun v' _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single (p.node j.castSucc)]
  · rw [Fintype.sum_eq_single (p.st j)]
    · rw [Finset.sum_eq_single_of_mem (p.act j) (path_A p j)]
      · rw [path_arc p j, if_pos (show p.node j.castSucc = p.node j.castSucc ∧ p.st j = p.st j ∧
          p.act j = p.act j from ⟨rfl, rfl, rfl⟩), mul_one]
        by_cases hw : p.node j.succ = w
        · rw [if_pos (by rw [hw]), if_pos hw, mul_one]
        · rw [if_neg (fun h => hw (Option.some_injective _ h)), if_neg hw, mul_zero]
      · intro b _ hb
        rw [if_neg (show ¬ (p.node j.castSucc = p.node j.castSucc ∧ p.st j = p.st j ∧
          p.act j = b) from fun h => hb h.2.2.symm), mul_zero, ite_self]
    · intro s hs
      exact Finset.sum_eq_zero fun a _ => by
        rw [if_neg (show ¬ (p.node j.castSucc = p.node j.castSucc ∧ p.st j = s ∧
          p.act j = a) from fun h => hs h.2.1.symm), mul_zero, ite_self]
  · intro v hv
    exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => by
      rw [if_neg (show ¬ (p.node j.castSucc = v ∧ p.st j = s ∧
          p.act j = a) from fun h => hv h.1.symm), mul_zero, ite_self]

lemma hmass (M : WDP J K T) (x'' : M.DLPVar) (t : ℕ) (j : Fin J) (s : M.S t j) :
    ∑ a ∈ M.A t j s, xm M x'' t j s a =
      ∑ S : (j : Fin J) → M.S t j, (if S j = s then 1 else 0) * ∑ A ∈ M.actionSet t S, x'' t S A := by
  simp only [xm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [← Finset.mul_sum, sum_ind1 M j (S j) (A j) (mem_A M hA j) s, mul_comm]

theorem d2f (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x'' : M.DLPVar) (hx'' : M.DLPFeasible x'') :
    ∃ (x : M.FlowVar) (y : M.ArcVar N), M.FNRFeasible N x y ∧
      M.flowObjective x = M.DLPObjective x'' := by
  refine ⟨xm M x'', ym M N x'', ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · -- (7)
    intro hT j
    rw [hmass]
    rw [Fintype.sum_eq_single M.s0 (fun S hS => absurd (funext fun j => M.S0_singleton j (S j)) hS)]
    rw [if_pos rfl, one_mul]
    exact hx''.1 hT
  · -- (8)
    intro t ht j s
    rw [hmass]
    simp only [hx''.2.1 t ht]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- LHS: ∑ S', ∑ S, ∑ A' ...
    have lhs : ∀ S' : (j : Fin J) → M.S t j,
        ∑ S : (j : Fin J) → M.S (t + 1) j, ∑ A' ∈ M.actionSet t S',
          (if S j = s then 1 else 0) * (M.transProb t S' A' S * x'' t S' A') =
        ∑ A' ∈ M.actionSet t S', x'' t S' A' * M.P t j (S' j) (A' j) s := by
      intro S'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A' hA' => ?_
      rw [← marg (fun i x => M.P t i (S' i) (A' i) x)
        (fun i => M.P_sum_one t i _ _ (mem_A M hA' i)) j s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [WDP.transProb]; ring
    simp only [lhs]
    simp only [xm, Finset.mul_sum]
    rw [swap22]
    refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun A' hA' => ?_
    rw [← sum_ind M j (S' j) (A' j) (mem_A M hA' j)
      (fun s' a' => x'' t S' A' * M.P t j s' a' s)]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a' _ => by ring
  · -- (10)
    intro t ht j s a _
    exact Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun A hA =>
      mul_nonneg (hx''.2.2 t ht S A hA) (by split_ifs <;> norm_num)
  · -- (18)
    intro t ht j s a ha
    rw [LayeredNetwork.outNodes, Finset.sum_filter]
    have := L1 M N x'' t j
    have h2 : ∑ v, (if ((N t).succ j v s a).isSome then ym M N x'' t j v s a else 0) =
        ∑ p : (N t).Path, x'' t p.st p.act * (if p.st j = s ∧ p.act j = a then 1 else 0) := by
      have h1 : ∀ v, (if ((N t).succ j v s a).isSome then ym M N x'' t j v s a else 0) =
          ym M N x'' t j v s a := by
        intro v
        split_ifs with hs
        · rfl
        · symm
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [if_neg, mul_zero]
          rintro ⟨h1, h2, h3⟩
          apply hs
          rw [← h1, ← h2, ← h3, path_arc p j]; rfl
      simp only [h1]
      simp only [ym]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_eq_single (p.node j.castSucc)]
      · by_cases hc : p.st j = s ∧ p.act j = a
        · rw [if_pos ⟨rfl, hc⟩, if_pos hc]
        · rw [if_neg (fun h => hc h.2), if_neg hc]
      · intro v hv
        rw [if_neg (fun h => hv h.1.symm), mul_zero]
    rw [h2, path_sum_labels M (N t) (hN t ht)
      (fun S A => x'' t S A * (if S j = s ∧ A j = a then 1 else 0))]
    rfl
  · -- (19)
    intro t ht j hj w
    exact (L1 M N x'' t ⟨j + 1, hj⟩ w).trans (R1 M N x'' t j w).symm
  · -- (20)
    intro t ht j v s a _
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
    have : p.labels ∈ M.feasiblePairs t := by rw [← (hN t ht).2]; exact ⟨p, rfl⟩
    exact hx''.2.2 t ht _ _ ((M.mem_actionSet t _ _).2 this)
  · -- objective
    unfold WDP.flowObjective WDP.DLPObjective
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [xm, Finset.mul_sum]
    have : ∀ S : (j : Fin J) → M.S t j, ∀ A ∈ M.actionSet t S,
        ∑ j, ∑ s, ∑ a ∈ M.A t j s, M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)) =
        M.reward t S A * x'' t S A := by
      intro S A hA
      rw [WDP.reward, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sum_ind M j (S j) (A j) (mem_A M hA j) (fun s a => M.r t j s a * x'' t S A)]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
    rw [show (∑ S, ∑ A ∈ M.actionSet t S, M.reward t S A * x'' t S A) =
      ∑ S, ∑ A ∈ M.actionSet t S, ∑ j, ∑ s, ∑ a ∈ M.A t j s,
        M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)) from
      Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun A hA => (this S A hA).symm]
    rw [Finset.sum_congr rfl fun j _ => swap22 Finset.univ (fun s => M.A t j s) Finset.univ
      (fun S => M.actionSet t S)
      (fun s a S A => M.r t j s a * (x'' t S A * (if S j = s ∧ A j = a then 1 else 0)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_comm

end D2F

open SelfAdaptingFNR in
theorem solution {J K T : ℕ} (M : WDP J K T)
    (N : (t : ℕ) → LayeredNetwork M t) (hN : ∀ t, t < T → (N t).IsFeasibilityNetwork)
    (x'' : M.DLPVar) (hx'' : M.DLPFeasible x'') :
    ∃ (x : M.FlowVar) (y : M.ArcVar N), M.FNRFeasible N x y ∧
      M.flowObjective x = M.DLPObjective x'' :=
  D2F.d2f M N hN x'' hx''
