-- Prove2me | solution 1 for CalendarDependentRM.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T16:02:51.194271+00:00
-- url     : https://prove2.me/submissions/50aab4a5-1ac9-4e3a-bd0f-7538ce24cffe

import Mathlib
import Definitions.hex_6f.hex_42.Def_CalendarDependentRM_Instance
import Definitions.hex_bc.hex_86.Def_CalendarDependentRM_Instance_Jtilde
import Definitions.hex_e3.hex_9f.Def_CalendarDependentRM_Instance_IsFeasible12
import Theorems.hex_17.hex_83.Thm_CalendarDependentRM_relaxed_dominates
import Theorems.hex_a1.hex_de.Thm_CalendarDependentRM_lemma_B_1
import Theorems.hex_b7.hex_55.Thm_CalendarDependentRM_lemma_B_2
import Theorems.hex_fd.hex_d6.Thm_CalendarDependentRM_lemma_B_3

open scoped Classical
open CalendarDependentRM

namespace Thm31Aux

section BasicProb

variable {K T : ℕ} (C : DemandChain K T)

lemma pathProb_nonneg (d : Fin K → Fin T) : 0 ≤ C.pathProb d :=
  Finset.prod_nonneg fun m _ => C.trans_nonneg m _ _

lemma prob_nonneg (E : (Fin K → Fin T) → Prop) : 0 ≤ C.prob E :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> [exact pathProb_nonneg C d; exact le_rfl]

lemma prob_mono {E₁ E₂ : (Fin K → Fin T) → Prop} (h : ∀ d, E₁ d → E₂ d) :
    C.prob E₁ ≤ C.prob E₂ := by
  unfold DemandChain.prob
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases h1 : E₁ d
  · rw [if_pos h1, if_pos (h d h1)]
  · rw [if_neg h1]
    split_ifs <;> [exact pathProb_nonneg C d; exact le_rfl]

lemma prob_congr {E₁ E₂ : (Fin K → Fin T) → Prop} (h : ∀ d, E₁ d ↔ E₂ d) :
    C.prob E₁ = C.prob E₂ := by
  unfold DemandChain.prob
  refine Finset.sum_congr rfl fun d _ => by simp [h d]

lemma tail_nonneg (k : Fin K) (q : Fin T) (t : ℕ) : 0 ≤ C.tail k q t :=
  Finset.sum_nonneg fun p _ => C.trans_nonneg k q p

lemma tail_succ_le (k : Fin K) (q : Fin T) (t : ℕ) : C.tail k q (t + 1) ≤ C.tail k q t := by
  unfold DemandChain.tail
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => C.trans_nonneg k q p)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

lemma theta_nonneg (k : Fin K) (t : ℕ) (q : Fin T) : 0 ≤ C.theta k t q :=
  div_nonneg (tail_nonneg C k q (t + 1)) (tail_nonneg C k q t)

lemma theta_le_one (k : Fin K) (t : ℕ) (q : Fin T) : C.theta k t q ≤ 1 := by
  unfold DemandChain.theta
  by_cases h : C.tail k q t = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (tail_nonneg C k q t) (Ne.symm h))).mpr
      (tail_succ_le C k q t)

lemma condProb_nonneg (E F : (Fin K → Fin T) → Prop) : 0 ≤ C.condProb E F :=
  div_nonneg (prob_nonneg C _) (prob_nonneg C _)

end BasicProb

section Compactness

lemma exists_isOptimal {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T) :
    ∃ x, I.IsOptimal x := by
  let S : Set (Fin K → J → Fin T → Fin T → ℝ) := {x | I.Feasible x}
  have hS_ne : S.Nonempty := ⟨fun _ _ _ _ => 0, {
    nonneg := fun _ _ _ _ => le_rfl
    capacity := fun i k t q => by simp
    le_lam := fun k j t q => I.lam_nonneg k t j
  }⟩
  let box : Set (Fin K → J → Fin T → Fin T → ℝ) :=
    Set.univ.pi fun k => Set.univ.pi fun j => Set.univ.pi fun t => Set.univ.pi fun _ =>
      Set.Icc 0 (I.lam k t j)
  have hbox_cpt : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub : S ⊆ box := by
    intro x hx k _ j _ t _ q _
    exact ⟨hx.nonneg k j t q, hx.le_lam k j t q⟩
  have hcoord : ∀ (k : Fin K) (j : J) (t q : Fin T),
      Continuous (fun x : Fin K → J → Fin T → Fin T → ℝ => x k j t q) := fun k j t q => by
    fun_prop
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : Fin K → J → Fin T → Fin T → ℝ | ∀ k j t q, 0 ≤ x k j t q} := by
      have : {x : Fin K → J → Fin T → Fin T → ℝ | ∀ k j t q, 0 ≤ x k j t q} =
          ⋂ k, ⋂ j, ⋂ t, ⋂ q, {x | 0 ≤ x k j t q} := by ext; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun t =>
        isClosed_iInter fun q => isClosed_le continuous_const (hcoord k j t q)
    have h2 : IsClosed {x : Fin K → J → Fin T → Fin T → ℝ |
        ∀ k j t q, x k j t q ≤ I.lam k t j} := by
      have : {x : Fin K → J → Fin T → Fin T → ℝ | ∀ k j t q, x k j t q ≤ I.lam k t j} =
          ⋂ k, ⋂ j, ⋂ t, ⋂ q, {x | x k j t q ≤ I.lam k t j} := by ext; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_iInter fun j => isClosed_iInter fun t =>
        isClosed_iInter fun q => isClosed_le (hcoord k j t q) continuous_const
    have h3 : IsClosed {x : Fin K → J → Fin T → Fin T → ℝ |
        ∀ i k t q,
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
              (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
                x ℓ j s p) +
            ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x k j s q ≤ (I.c i : ℝ)} := by
      have : {x : Fin K → J → Fin T → Fin T → ℝ |
          ∀ i k t q,
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
                (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
                  x ℓ j s p) +
              ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x k j s q ≤ (I.c i : ℝ)} =
          ⋂ i, ⋂ k, ⋂ t, ⋂ q, {x |
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
                (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
                  x ℓ j s p) +
              ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x k j s q ≤ (I.c i : ℝ)} := by ext; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun k =>
        isClosed_iInter fun t => isClosed_iInter fun q => isClosed_le ?_ continuous_const
      refine Continuous.add ?_ ?_
      · refine continuous_finsetSum _ fun ℓ _ => continuous_finsetSum _ fun s _ =>
          continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcoord ℓ j s p)
      · refine continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcoord k j s q)
    have hEq : S = {x | ∀ k j t q, 0 ≤ x k j t q} ∩
        {x | ∀ k j t q, x k j t q ≤ I.lam k t j} ∩
        {x | ∀ i k t q,
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
              (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
                x ℓ j s p) +
            ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x k j s q ≤ (I.c i : ℝ)} := by
      ext x
      constructor
      · intro hx; exact ⟨⟨hx.nonneg, hx.le_lam⟩, hx.capacity⟩
      · rintro ⟨⟨hnn, hle⟩, hcap⟩; exact ⟨hnn, hcap, hle⟩
    rw [hEq]
    exact (h1.inter h2).inter h3
  have hS_cpt : IsCompact S := hbox_cpt.of_isClosed_subset hS_closed hS_sub
  have hobj_cont : Continuous I.objective := by
    unfold Instance.objective
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hcoord k j t q)
  obtain ⟨x, hxS, hmax⟩ := hS_cpt.exists_isMaxOn hS_ne hobj_cont.continuousOn
  exact ⟨x, hxS, fun y hy => hmax hy⟩

end Compactness

section FiniteResourceDuality

variable {R J : Type*} [Fintype R] [Fintype J] {K T : ℕ} (I : Instance R J K T)

noncomputable def wRec (C : DemandChain K T) : (k : ℕ) → (t : ℕ) → Fin T → ℝ
  | 0, 0, q => if C.D0 = q then 1 else 0
  | k + 1, 0, q =>
    if hk : k < K then
      ∑ p, (1 - C.theta ⟨k, hk⟩ (q : ℕ) p) * wRec C k (q : ℕ) p
    else 0
  | k, t + 1, q =>
    if hk : k < K then C.theta ⟨k, hk⟩ t q * wRec C k t q else 0
termination_by k t _ => (k, t)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self k)
  · exact Prod.Lex.right _ (Nat.lt_succ_self t)

noncomputable def wStar (C : DemandChain K T) : Fin K → Fin T → Fin T → ℝ :=
  fun k t q => wRec C (k : ℕ) (t : ℕ) q

lemma isW_wStar (C : DemandChain K T) : C.IsW (wStar C) where
  period := fun k q t h => by
    simp only [wStar, wRec, k.isLt, ↓reduceDIte]
  stage := fun k h q => by
    have hk : k < K := by omega
    simp only [wStar, wRec, hk, ↓reduceDIte]
  init := fun h q => by
    simp only [wStar, wRec]

lemma wStar_eq_prob (C : DemandChain K T) (k : Fin K) (t q : Fin T) :
    wStar C k t q = C.prob (C.reach k t q) :=
  CalendarDependentRM.lemma_B_2 C (isW_wStar C) k t q

noncomputable def yRec (u : Fin K → J → Fin T → Fin T → ℝ) (i : R) : (k : ℕ) → (t : ℕ) → Fin T → ℝ
  | 0, 0, q =>
    if h0 : 0 < K then
      (if I.chain.D0 = q then (1 : ℝ) else 0) * (I.c i : ℝ) -
        ∑ j, (I.a i j : ℝ) * u ⟨0, h0⟩ j ⟨0, q.pos⟩ q
    else 0
  | k + 1, 0, q =>
    if hk : k + 1 < K then
      (∑ p, (1 - I.chain.theta ⟨k, by omega⟩ (q : ℕ) p) * yRec u i k (q : ℕ) p) -
        ∑ j, (I.a i j : ℝ) * u ⟨k + 1, hk⟩ j ⟨0, q.pos⟩ q
    else 0
  | k, t + 1, q =>
    if h : k < K ∧ t + 1 < T then
      I.chain.theta ⟨k, h.1⟩ t q * yRec u i k t q -
        ∑ j, (I.a i j : ℝ) * u ⟨k, h.1⟩ j ⟨t + 1, h.2⟩ q
    else 0
termination_by k t _ => (k, t)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self k)
  · exact Prod.Lex.right _ (Nat.lt_succ_self t)

noncomputable def Y (u : Fin K → J → Fin T → Fin T → ℝ) : Fin K → R → Fin T → Fin T → ℝ :=
  fun k i t q => yRec I u i (k : ℕ) (t : ℕ) q

omit [Fintype R] in
lemma yRec_zero_nonneg (i : R) : ∀ (k t : ℕ) (q : Fin T), 0 ≤ yRec I 0 i k t q := by
  intro k
  induction k with
  | zero =>
    intro t
    induction t with
    | zero =>
      intro q
      simp only [yRec, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      split_ifs <;> positivity
    | succ t iht =>
      intro q
      simp only [yRec, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      split_ifs with h
      · exact mul_nonneg (theta_nonneg I.chain _ _ _) (iht q)
      · exact le_rfl
  | succ k ihk =>
    intro t
    induction t with
    | zero =>
      intro q
      simp only [yRec, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      split_ifs with h
      · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (ihk (q : ℕ) p)
        linarith [theta_le_one I.chain ⟨k, by omega⟩ (q : ℕ) p]
      · exact le_rfl
    | succ t iht =>
      intro q
      simp only [yRec, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
      split_ifs with h
      · exact mul_nonneg (theta_nonneg I.chain _ _ _) (iht q)
      · exact le_rfl

omit [Fintype R] in
lemma yRec_continuous (i : R) : ∀ (k t : ℕ) (q : Fin T),
    Continuous (fun u : Fin K → J → Fin T → Fin T → ℝ => yRec I u i k t q) := by
  have hcoord : ∀ (k : Fin K) (j : J) (t q : Fin T),
      Continuous (fun u : Fin K → J → Fin T → Fin T → ℝ => u k j t q) := fun k j t q => by
    fun_prop
  intro k
  induction k with
  | zero =>
    intro t
    induction t with
    | zero =>
      intro q
      by_cases h : 0 < K
      · simp only [yRec, h, ↓reduceDIte]
        exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcoord ⟨0, h⟩ j ⟨0, q.pos⟩ q))
      · simp only [yRec, h, ↓reduceDIte]; exact continuous_const
    | succ t iht =>
      intro q
      by_cases h : 0 < K ∧ t + 1 < T
      · simp only [yRec, h, and_self, ↓reduceDIte]
        exact (continuous_const.mul (iht q)).sub (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcoord ⟨0, h.1⟩ j ⟨t + 1, h.2⟩ q))
      · simp only [yRec, h, ↓reduceDIte]; exact continuous_const
  | succ k ihk =>
    intro t
    induction t with
    | zero =>
      intro q
      by_cases h : k + 1 < K
      · simp only [yRec, h, ↓reduceDIte]
        exact (continuous_finsetSum _ fun p _ => continuous_const.mul (ihk (q : ℕ) p)).sub
          (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (hcoord ⟨k + 1, h⟩ j ⟨0, q.pos⟩ q))
      · simp only [yRec, h, ↓reduceDIte]; exact continuous_const
    | succ t iht =>
      intro q
      by_cases h : k + 1 < K ∧ t + 1 < T
      · simp only [yRec, h, and_self, ↓reduceDIte]
        exact (continuous_const.mul (iht q)).sub (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (hcoord ⟨k + 1, h.1⟩ j ⟨t + 1, h.2⟩ q))
      · simp only [yRec, h, ↓reduceDIte]; exact continuous_const

omit [Fintype R] in
lemma Y_continuous : Continuous (Y I) :=
  continuous_pi fun k => continuous_pi fun i => continuous_pi fun t => continuous_pi fun q =>
    yRec_continuous I i k t q

omit [Fintype R] in
lemma yRec_affine (i : R) (a b : ℝ) (hab : a + b = 1) (u₁ u₂ : Fin K → J → Fin T → Fin T → ℝ) :
    ∀ (k t : ℕ) (q : Fin T),
      yRec I (a • u₁ + b • u₂) i k t q = a * yRec I u₁ i k t q + b * yRec I u₂ i k t q := by
  intro k
  induction k with
  | zero =>
    intro t
    induction t with
    | zero =>
      intro q
      by_cases h : 0 < K
      · simp only [yRec, h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ j, (I.a i j : ℝ) * (a * u₁ ⟨0, h⟩ j ⟨0, q.pos⟩ q +
            b * u₂ ⟨0, h⟩ j ⟨0, q.pos⟩ q) =
            a * ∑ j, (I.a i j : ℝ) * u₁ ⟨0, h⟩ j ⟨0, q.pos⟩ q +
            b * ∑ j, (I.a i j : ℝ) * u₂ ⟨0, h⟩ j ⟨0, q.pos⟩ q := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        calc (if I.chain.D0 = q then (1 : ℝ) else 0) * (I.c i : ℝ) -
              (a * ∑ j, (I.a i j : ℝ) * u₁ ⟨0, h⟩ j ⟨0, q.pos⟩ q +
                b * ∑ j, (I.a i j : ℝ) * u₂ ⟨0, h⟩ j ⟨0, q.pos⟩ q)
            = (a + b) * ((if I.chain.D0 = q then (1 : ℝ) else 0) * (I.c i : ℝ)) -
              (a * ∑ j, (I.a i j : ℝ) * u₁ ⟨0, h⟩ j ⟨0, q.pos⟩ q +
                b * ∑ j, (I.a i j : ℝ) * u₂ ⟨0, h⟩ j ⟨0, q.pos⟩ q) := by rw [hab, one_mul]
          _ = _ := by ring
      · simp only [yRec, h, ↓reduceDIte]; ring
    | succ t iht =>
      intro q
      by_cases h : 0 < K ∧ t + 1 < T
      · simp only [yRec, h, and_self, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [iht q]
        have hsum : ∑ j, (I.a i j : ℝ) * (a * u₁ ⟨0, h.1⟩ j ⟨t + 1, h.2⟩ q +
            b * u₂ ⟨0, h.1⟩ j ⟨t + 1, h.2⟩ q) =
            a * ∑ j, (I.a i j : ℝ) * u₁ ⟨0, h.1⟩ j ⟨t + 1, h.2⟩ q +
            b * ∑ j, (I.a i j : ℝ) * u₂ ⟨0, h.1⟩ j ⟨t + 1, h.2⟩ q := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]; ring
      · simp only [yRec, h, ↓reduceDIte]; ring
  | succ k ihk =>
    intro t
    induction t with
    | zero =>
      intro q
      by_cases h : k + 1 < K
      · simp only [yRec, h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ p, (1 - I.chain.theta ⟨k, by omega⟩ (q : ℕ) p) *
            yRec I (a • u₁ + b • u₂) i k (q : ℕ) p =
            a * ∑ p, (1 - I.chain.theta ⟨k, by omega⟩ (q : ℕ) p) * yRec I u₁ i k (q : ℕ) p +
            b * ∑ p, (1 - I.chain.theta ⟨k, by omega⟩ (q : ℕ) p) * yRec I u₂ i k (q : ℕ) p := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => by rw [ihk (q : ℕ) p]; ring
        have h2 : ∑ j, (I.a i j : ℝ) * (a * u₁ ⟨k + 1, h⟩ j ⟨0, q.pos⟩ q +
            b * u₂ ⟨k + 1, h⟩ j ⟨0, q.pos⟩ q) =
            a * ∑ j, (I.a i j : ℝ) * u₁ ⟨k + 1, h⟩ j ⟨0, q.pos⟩ q +
            b * ∑ j, (I.a i j : ℝ) * u₂ ⟨k + 1, h⟩ j ⟨0, q.pos⟩ q := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]; ring
      · simp only [yRec, h, ↓reduceDIte]; ring
    | succ t iht =>
      intro q
      by_cases h : k + 1 < K ∧ t + 1 < T
      · simp only [yRec, h, and_self, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [iht q]
        have hsum : ∑ j, (I.a i j : ℝ) * (a * u₁ ⟨k + 1, h.1⟩ j ⟨t + 1, h.2⟩ q +
            b * u₂ ⟨k + 1, h.1⟩ j ⟨t + 1, h.2⟩ q) =
            a * ∑ j, (I.a i j : ℝ) * u₁ ⟨k + 1, h.1⟩ j ⟨t + 1, h.2⟩ q +
            b * ∑ j, (I.a i j : ℝ) * u₂ ⟨k + 1, h.1⟩ j ⟨t + 1, h.2⟩ q := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]; ring
      · simp only [yRec, h, ↓reduceDIte]; ring

omit [Fintype R] in
lemma isFeasible12_of_Y {u : Fin K → J → Fin T → Fin T → ℝ}
    (hu0 : ∀ k j t q, 0 ≤ u k j t q)
    (hu_le : ∀ k j t q, u k j t q ≤ I.lam k t j * wStar I.chain k t q)
    (hy0 : ∀ k i t q, 0 ≤ Y I u k i t q) :
    I.IsFeasible12 (Y I u) u (wStar I.chain) where
  y_nonneg := hy0
  u_nonneg := hu0
  mem_W := isW_wStar I.chain
  period := fun i k q t h => by
    simp only [Y, yRec, k.isLt, h, and_self, ↓reduceDIte]
    ring
  stage := fun i k h q => by
    simp only [Y, yRec, h, ↓reduceDIte]
    ring
  init := fun i h q => by
    simp only [Y, yRec, h, ↓reduceDIte]
    ring
  u_le := hu_le

/-- Unified summation-by-parts identity for the backward/forward recursions of (10) and (12). -/
lemma sum_by_parts (C : DemandChain K T) (hK : 0 < K)
    (F : ℕ → ℕ → Fin T → ℝ) (d : Fin K → Fin T → Fin T → ℝ)
    (hF_zero : ∀ k t q, ¬ (k < K ∧ t < T) → F k t q = 0)
    (hF_rec : ∀ (k : Fin K) (t q : Fin T),
      F (k : ℕ) (t : ℕ) q = d k t q +
        C.theta k (t : ℕ) q * F (k : ℕ) ((t : ℕ) + 1) q +
        (1 - C.theta k (t : ℕ) q) * F ((k : ℕ) + 1) 0 t)
    (y s : Fin K → Fin T → Fin T → ℝ) (c0 : ℝ)
    (hy_init : ∀ q, y ⟨0, hK⟩ ⟨0, q.pos⟩ q + s ⟨0, hK⟩ ⟨0, q.pos⟩ q =
      (if C.D0 = q then 1 else 0) * c0)
    (hy_period : ∀ (k : Fin K) (q : Fin T) (t : ℕ) (h : t + 1 < T),
      y k ⟨t + 1, h⟩ q + s k ⟨t + 1, h⟩ q = C.theta k t q * y k ⟨t, by omega⟩ q)
    (hy_stage : ∀ (k : ℕ) (h : k + 1 < K) (q : Fin T),
      y ⟨k + 1, h⟩ ⟨0, q.pos⟩ q + s ⟨k + 1, h⟩ ⟨0, q.pos⟩ q =
        ∑ p, (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) * y ⟨k, by omega⟩ q p) :
    ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, y k t q * d k t q =
      F 0 0 C.D0 * c0 - ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, F (k : ℕ) (t : ℕ) q * s k t q := by
  have hd : ∀ (k : Fin K) (t q : Fin T),
      y k t q * d k t q =
        y k t q * F (k : ℕ) (t : ℕ) q -
        y k t q * (C.theta k (t : ℕ) q * F (k : ℕ) ((t : ℕ) + 1) q) -
        y k t q * ((1 - C.theta k (t : ℕ) q) * F ((k : ℕ) + 1) 0 t) := by
    intro k t q; rw [hF_rec k t q]; ring
  simp_rw [hd, Finset.sum_sub_distrib]
  -- Rewrite the theta * F(k, t+1, q) sum by shifting t
  have hS1 : ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        y k t q * (C.theta k (t : ℕ) q * F (k : ℕ) ((t : ℕ) + 1) q) =
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        if ht : 0 < (t : ℕ) then
          (C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q) * F (k : ℕ) (t : ℕ) q
        else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hshift : ∀ (n : ℕ) (hn : n ≤ T),
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => (t : ℕ) < n),
          y k t q * (C.theta k (t : ℕ) q * F (k : ℕ) ((t : ℕ) + 1) q) =
        (∑ t ∈ Finset.univ.filter (fun t : Fin T => (t : ℕ) < n),
          if ht : 0 < (t : ℕ) then
            (C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q) * F (k : ℕ) (t : ℕ) q
          else 0) +
        if hnpos : 0 < n then
          y k ⟨n - 1, by omega⟩ q * (C.theta k (n - 1) q * F (k : ℕ) n q)
        else 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hFlt : Finset.univ.filter (fun t : Fin T => (t : ℕ) < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun t : Fin T => (t : ℕ) < n)) := by
          ext t; simp [Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin T) ∉
            Finset.univ.filter (fun t : Fin T => (t : ℕ) < n) := by simp
        rw [hFlt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (by omega)]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
          ring
    have hT := hshift T le_rfl
    have huniv : Finset.univ.filter (fun t : Fin T => (t : ℕ) < T) = Finset.univ :=
      Finset.filter_true_of_mem (fun t _ => t.isLt)
    rw [huniv] at hT
    have hFT : F (k : ℕ) T q = 0 := hF_zero (k : ℕ) T q (by omega)
    rw [hT, hFT]
    split_ifs <;> ring
  -- Rewrite the (1 - theta) * F(k+1, 0, t) sum by shifting k and swapping t, q
  have hS2 : ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        y k t q * ((1 - C.theta k (t : ℕ) q) * F ((k : ℕ) + 1) 0 t) =
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        if hkt : 0 < (k : ℕ) ∧ (t : ℕ) = 0 then
          (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
            y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) (t : ℕ) q
        else 0 := by
    have hinner : ∀ k : Fin K,
        ∑ t : Fin T, ∑ q : Fin T,
          y k t q * ((1 - C.theta k (t : ℕ) q) * F ((k : ℕ) + 1) 0 t) =
        ∑ q : Fin T, (∑ p : Fin T, (1 - C.theta k (q : ℕ) p) * y k q p) *
          F ((k : ℕ) + 1) 0 q := by
      intro k
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hinner]
    have hRinner : ∀ k : Fin K,
        ∑ t : Fin T, ∑ q : Fin T,
          (if hkt : 0 < (k : ℕ) ∧ (t : ℕ) = 0 then
            (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
              y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) (t : ℕ) q
          else 0) =
        if hk : 0 < (k : ℕ) then
          ∑ q : Fin T, (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
            y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) 0 q
        else 0 := by
      intro k
      rw [Finset.sum_eq_single (⟨0, C.D0.pos⟩ : Fin T)]
      · by_cases hk : 0 < (k : ℕ)
        · simp [hk]
        · simp [hk]
      · intro t _ ht
        have ht0 : (t : ℕ) ≠ 0 := fun h => ht (Fin.ext h)
        exact Finset.sum_eq_zero fun q _ => by simp [ht0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hRinner]
    have hshift : ∀ (n : ℕ) (hn : n ≤ K),
        ∑ k ∈ Finset.univ.filter (fun k : Fin K => (k : ℕ) < n),
          ∑ q : Fin T, (∑ p : Fin T, (1 - C.theta k (q : ℕ) p) * y k q p) *
            F ((k : ℕ) + 1) 0 q =
        (∑ k ∈ Finset.univ.filter (fun k : Fin K => (k : ℕ) < n),
          if hk : 0 < (k : ℕ) then
            ∑ q : Fin T, (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
              y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) 0 q
          else 0) +
        if hnpos : 0 < n then
          ∑ q : Fin T, (∑ p, (1 - C.theta ⟨n - 1, by omega⟩ (q : ℕ) p) *
            y ⟨n - 1, by omega⟩ q p) * F n 0 q
        else 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hFlt : Finset.univ.filter (fun k : Fin K => (k : ℕ) < n + 1) =
            insert ⟨n, by omega⟩ (Finset.univ.filter (fun k : Fin K => (k : ℕ) < n)) := by
          ext k; simp [Fin.ext_iff]; omega
        have hnot : (⟨n, by omega⟩ : Fin K) ∉
            Finset.univ.filter (fun k : Fin K => (k : ℕ) < n) := by simp
        rw [hFlt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (by omega)]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
          ring
    have hKeq := hshift K le_rfl
    have huniv : Finset.univ.filter (fun k : Fin K => (k : ℕ) < K) = Finset.univ :=
      Finset.filter_true_of_mem (fun k _ => k.isLt)
    rw [huniv] at hKeq
    have hFK : ∀ q, F K 0 q = 0 := fun q => hF_zero K 0 q (by omega)
    rw [hKeq, dif_pos hK]
    simp only [hFK, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hS1, hS2]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hcombine :
      ∑ k : Fin K,
        ((∑ t : Fin T, ∑ q : Fin T, y k t q * F (k : ℕ) (t : ℕ) q) -
          (∑ t : Fin T, ∑ q : Fin T,
            if ht : 0 < (t : ℕ) then
              (C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q) * F (k : ℕ) (t : ℕ) q
            else 0) -
          (∑ t : Fin T, ∑ q : Fin T,
            if hkt : 0 < (k : ℕ) ∧ (t : ℕ) = 0 then
              (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
                y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) (t : ℕ) q
            else 0)) =
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        ((if (k : ℕ) = 0 ∧ (t : ℕ) = 0 ∧ C.D0 = q then c0 else 0) - s k t q) *
          F (k : ℕ) (t : ℕ) q := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases ht : 0 < (t : ℕ)
    · have ht0 : (t : ℕ) ≠ 0 := by omega
      rw [dif_pos ht, dif_neg (by omega : ¬ (0 < (k : ℕ) ∧ (t : ℕ) = 0)),
          if_neg (by omega : ¬ ((k : ℕ) = 0 ∧ (t : ℕ) = 0 ∧ C.D0 = q))]
      have hper := hy_period k q ((t : ℕ) - 1) (by omega)
      have hteq : (⟨(t : ℕ) - 1 + 1, by omega⟩ : Fin T) = t := Fin.ext (by dsimp; omega)
      rw [hteq] at hper
      have hdiff : y k t q - C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q =
          -s k t q := by linarith
      calc (y k t q * F (k : ℕ) (t : ℕ) q -
            C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q * F (k : ℕ) (t : ℕ) q) - 0
          = (y k t q - C.theta k ((t : ℕ) - 1) q * y k ⟨(t : ℕ) - 1, by omega⟩ q) *
              F (k : ℕ) (t : ℕ) q := by ring
        _ = (0 - s k t q) * F (k : ℕ) (t : ℕ) q := by rw [hdiff]; ring
    · have ht0 : (t : ℕ) = 0 := by omega
      have hteq : t = ⟨0, q.pos⟩ := Fin.ext ht0
      rw [dif_neg ht, sub_zero]
      by_cases hk : 0 < (k : ℕ)
      · have hk0 : (k : ℕ) ≠ 0 := by omega
        rw [dif_pos ⟨hk, ht0⟩, if_neg (by omega : ¬ ((k : ℕ) = 0 ∧ (t : ℕ) = 0 ∧ C.D0 = q))]
        have hstg := hy_stage ((k : ℕ) - 1) (by omega) q
        have hkeq : (⟨(k : ℕ) - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
        rw [hkeq, ← hteq] at hstg
        have hdiff : y k t q -
            ∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
              y ⟨(k : ℕ) - 1, by omega⟩ q p = -s k t q := by linarith
        calc y k t q * F (k : ℕ) (t : ℕ) q -
              (∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
                y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) (t : ℕ) q
            = (y k t q - ∑ p, (1 - C.theta ⟨(k : ℕ) - 1, by omega⟩ (q : ℕ) p) *
                y ⟨(k : ℕ) - 1, by omega⟩ q p) * F (k : ℕ) (t : ℕ) q := by ring
          _ = (0 - s k t q) * F (k : ℕ) (t : ℕ) q := by rw [hdiff]; ring
      · have hk0 : (k : ℕ) = 0 := by omega
        have hkeq : k = ⟨0, hK⟩ := Fin.ext hk0
        rw [dif_neg (by omega : ¬ (0 < (k : ℕ) ∧ (t : ℕ) = 0)), sub_zero]
        have hini := hy_init q
        rw [← hkeq, ← hteq] at hini
        by_cases hq : C.D0 = q
        · rw [if_pos ⟨hk0, ht0, hq⟩]
          rw [if_pos hq, one_mul] at hini
          have hdiff : y k t q = c0 - s k t q := by linarith
          rw [hdiff]
        · rw [if_neg (by tauto)]
          rw [if_neg hq, zero_mul] at hini
          have hdiff : y k t q = 0 - s k t q := by linarith
          rw [hdiff]
  rw [hcombine]
  have hsplit :
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        ((if (k : ℕ) = 0 ∧ (t : ℕ) = 0 ∧ C.D0 = q then c0 else 0) - s k t q) *
          F (k : ℕ) (t : ℕ) q =
      (∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
        (if (k : ℕ) = 0 ∧ (t : ℕ) = 0 ∧ C.D0 = q then c0 else 0) * F (k : ℕ) (t : ℕ) q) -
      (∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, F (k : ℕ) (t : ℕ) q * s k t q) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
  · rw [Finset.sum_eq_single (⟨0, C.D0.pos⟩ : Fin T)]
    · rw [Finset.sum_eq_single C.D0]
      · simp [mul_comm]
      · intro q _ hq; simp [hq.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ ht
      have ht0 : (t : ℕ) ≠ 0 := fun h => ht (Fin.ext h)
      exact Finset.sum_eq_zero fun q _ => by simp [ht0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun q _ => by simp [hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma lagrangian_identity (hK : 0 < K)
    (μ : Fin K → R → Fin T → Fin T → ℝ) (u : Fin K → J → Fin T → Fin T → ℝ) :
    (∑ k, ∑ t, ∑ q, ∑ j, I.f j * u k j t q) +
      (∑ k, ∑ i, ∑ t, ∑ q, μ k i t q * Y I u k i t q) =
    (∑ i, I.alpha μ 0 0 i I.chain.D0 * (I.c i : ℝ)) +
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J,
        (I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) * u k j t q := by
  have hY : ∑ k : Fin K, ∑ i : R, ∑ t : Fin T, ∑ q : Fin T, μ k i t q * Y I u k i t q =
      (∑ i, I.alpha μ 0 0 i I.chain.D0 * (I.c i : ℝ)) -
      ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J,
        (∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) * u k j t q := by
    rw [Finset.sum_comm]
    have hi : ∀ i : R,
        ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, μ k i t q * Y I u k i t q =
        I.alpha μ 0 0 i I.chain.D0 * (I.c i : ℝ) -
        ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
          I.alpha μ (k : ℕ) (t : ℕ) i q * ∑ j, (I.a i j : ℝ) * u k j t q := by
      intro i
      have hcomm : ∑ k, ∑ t, ∑ q, μ k i t q * Y I u k i t q =
          ∑ k, ∑ t, ∑ q, Y I u k i t q * μ k i t q :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun q _ => mul_comm _ _
      rw [hcomm]
      exact sum_by_parts I.chain hK
        (fun k t q => I.alpha μ k t i q) (fun k t q => μ k i t q)
        (fun k t q h => by unfold Instance.alpha; rw [dif_neg h])
        (fun k t q => by
          conv_lhs => unfold Instance.alpha
          rw [dif_pos ⟨k.isLt, t.isLt⟩])
        (fun k t q => Y I u k i t q) (fun k t q => ∑ j, (I.a i j : ℝ) * u k j t q)
        (I.c i : ℝ)
        (fun q => by simp only [Y, yRec, hK, ↓reduceDIte]; ring)
        (fun k q t h => by simp only [Y, yRec, k.isLt, h, and_self, ↓reduceDIte]; ring)
        (fun k h q => by simp only [Y, yRec, h, ↓reduceDIte]; ring)
    simp_rw [hi, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∀ i : R,
        ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T,
          I.alpha μ (k : ℕ) (t : ℕ) i q * ∑ j, (I.a i j : ℝ) * u k j t q =
        ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J,
          ((I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) * u k j t q := by
      intro i
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  rw [hY]
  have hdiff : ∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J,
        (I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) * u k j t q =
      (∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J, I.f j * u k j t q) -
      (∑ k : Fin K, ∑ t : Fin T, ∑ q : Fin T, ∑ j : J,
        (∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) * u k j t q) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hdiff]; ring

lemma beta_eq_sum_wStar (hK : 0 < K) (μ : Fin K → R → Fin T → Fin T → ℝ) :
    ∑ k, ∑ t, ∑ q, wStar I.chain k t q *
      (∑ j, I.lam k t j * max (I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) 0) =
    I.beta μ 0 0 I.chain.D0 := by
  have h := sum_by_parts I.chain hK
    (fun k t q => I.beta μ k t q)
    (fun k t q => ∑ j, I.lam k t j *
      max (I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q) 0)
    (fun k t q h => by unfold Instance.beta; rw [dif_neg h])
    (fun k t q => by
      conv_lhs => unfold Instance.beta
      rw [dif_pos ⟨k.isLt, t.isLt⟩])
    (wStar I.chain) (fun _ _ _ => 0) 1
    (fun q => by rw [add_zero, mul_one]; exact (isW_wStar I.chain).init hK q)
    (fun k q t h => by rw [add_zero]; exact (isW_wStar I.chain).period k q t h)
    (fun k h q => by rw [add_zero]; exact (isW_wStar I.chain).stage k h q)
  simp only [mul_one, mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact h

lemma eval_dual (f : (ℝ × (Fin K → R → Fin T → Fin T → ℝ)) →L[ℝ] ℝ)
    (r : ℝ) (z : Fin K → R → Fin T → Fin T → ℝ) :
    f (r, z) = f (1, 0) * r +
      ∑ k, ∑ i, ∑ t, ∑ q,
        f (0, fun k' i' t' q' => if k' = k ∧ i' = i ∧ t' = t ∧ q' = q then 1 else 0) *
          z k i t q := by
  have hdecomp : (r, z) = r • ((1 : ℝ), (0 : Fin K → R → Fin T → Fin T → ℝ)) +
      ∑ k, ∑ i, ∑ t, ∑ q, z k i t q • ((0 : ℝ),
        fun k' i' t' q' => if k' = k ∧ i' = i ∧ t' = t ∧ q' = q then (1 : ℝ) else 0) := by
    ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rename_i k0 i0 t0 q0
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single t0]
          · rw [Finset.sum_eq_single q0]
            · simp
            · intro q _ hq; simp [hq.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; exact Finset.sum_eq_zero fun q _ => by simp [ht.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun q _ => by simp [hi.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ =>
          Finset.sum_eq_zero fun q _ => by simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hdecomp]
  rw [map_add, map_smul, smul_eq_mul, mul_comm r]
  congr 1
  simp_rw [map_sum, map_smul, smul_eq_mul, mul_comm (z _ _ _ _)]

lemma opt_le_obj12 (hK : 0 < K) :
    ∃ u : Fin K → J → Fin T → Fin T → ℝ,
      I.IsFeasible12 (Y I u) u (wStar I.chain) ∧
      I.OPT ≤ ∑ k, ∑ t, ∑ q, ∑ j, I.f j * u k j t q := by
  let obj12 : (Fin K → J → Fin T → Fin T → ℝ) → ℝ :=
    fun u => ∑ k, ∑ t, ∑ q, ∑ j, I.f j * u k j t q
  let B : Set (Fin K → J → Fin T → Fin T → ℝ) :=
    {u | (∀ k j t q, 0 ≤ u k j t q) ∧ ∀ k j t q, u k j t q ≤ I.lam k t j * wStar I.chain k t q}
  let F : Set (Fin K → J → Fin T → Fin T → ℝ) :=
    {u | u ∈ B ∧ ∀ k i t q, 0 ≤ Y I u k i t q}
  have hw_nn : ∀ k t q, 0 ≤ wStar I.chain k t q := fun k t q => by
    rw [wStar_eq_prob]; exact prob_nonneg I.chain _
  have h0B : (0 : Fin K → J → Fin T → Fin T → ℝ) ∈ B :=
    ⟨fun _ _ _ _ => le_rfl, fun k j t q => mul_nonneg (I.lam_nonneg k t j) (hw_nn k t q)⟩
  have h0F : (0 : Fin K → J → Fin T → Fin T → ℝ) ∈ F :=
    ⟨h0B, fun k i t q => yRec_zero_nonneg I i k t q⟩
  have hB_eq : B = Set.univ.pi fun k => Set.univ.pi fun j => Set.univ.pi fun t =>
      Set.univ.pi fun q => Set.Icc 0 (I.lam k t j * wStar I.chain k t q) := by
    ext u
    simp only [B, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ k j t q => ⟨h1 k j t q, h2 k j t q⟩,
      fun h => ⟨fun k j t q => (h k j t q).1, fun k j t q => (h k j t q).2⟩⟩
  have hB_cpt : IsCompact B := by
    rw [hB_eq]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hB_conv : Convex ℝ B := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨fun k j t q => add_nonneg (mul_nonneg ha (hu₁.1 k j t q)) (mul_nonneg hb (hu₂.1 k j t q)),
      fun k j t q => ?_⟩
    calc a * u₁ k j t q + b * u₂ k j t q
        ≤ a * (I.lam k t j * wStar I.chain k t q) + b * (I.lam k t j * wStar I.chain k t q) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁.2 k j t q) ha)
            (mul_le_mul_of_nonneg_left (hu₂.2 k j t q) hb)
      _ = (a + b) * (I.lam k t j * wStar I.chain k t q) := by ring
      _ = I.lam k t j * wStar I.chain k t q := by rw [hab, one_mul]
  have hY_cont : Continuous (Y I) := Y_continuous I
  have hobj_cont : Continuous obj12 := by
    have hcoord : ∀ (k : Fin K) (j : J) (t q : Fin T),
        Continuous (fun u : Fin K → J → Fin T → Fin T → ℝ => u k j t q) := fun k j t q => by
      fun_prop
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hcoord k j t q)
  have hF_closed : IsClosed F := by
    have hY0 : IsClosed {u : Fin K → J → Fin T → Fin T → ℝ | ∀ k i t q, 0 ≤ Y I u k i t q} := by
      have : {u : Fin K → J → Fin T → Fin T → ℝ | ∀ k i t q, 0 ≤ Y I u k i t q} =
          ⋂ k, ⋂ i, ⋂ t, ⋂ q, {u | 0 ≤ Y I u k i t q} := by ext; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun t =>
        isClosed_iInter fun q => isClosed_le continuous_const (yRec_continuous I i k t q)
    exact hB_cpt.isClosed.inter hY0
  have hF_cpt : IsCompact F := hB_cpt.of_isClosed_subset hF_closed (fun _ hu => hu.1)
  obtain ⟨uStar, huStarF, hmax⟩ := hF_cpt.exists_isMaxOn ⟨0, h0F⟩ hobj_cont.continuousOn
  refine ⟨uStar, isFeasible12_of_Y I huStarF.1.1 huStarF.1.2 huStarF.2, ?_⟩
  -- Prove I.OPT ≤ obj12 uStar by showing I.OPT ≤ obj12 uStar + ε for every ε > 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S : Set (ℝ × (Fin K → R → Fin T → Fin T → ℝ)) :=
    {p | ∃ u ∈ B, p.1 ≤ obj12 u ∧ ∀ k i t q, p.2 k i t q ≤ Y I u k i t q}
  have hS_conv : Convex ℝ S := by
    rintro ⟨r₁, z₁⟩ ⟨u₁, hu₁B, hr₁, hz₁⟩ ⟨r₂, z₂⟩ ⟨u₂, hu₂B, hr₂, hz₂⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, hB_conv hu₁B hu₂B ha hb hab, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, obj12, Pi.add_apply, Pi.smul_apply]
      have hlin : ∑ k, ∑ t, ∑ q, ∑ j, I.f j * (a * u₁ k j t q + b * u₂ k j t q) =
          a * obj12 u₁ + b * obj12 u₂ := by
        simp only [obj12, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
    · intro k i t q
      simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Y]
      rw [yRec_affine I i a b hab u₁ u₂ k t q]
      exact add_le_add (mul_le_mul_of_nonneg_left (hz₁ k i t q) ha)
        (mul_le_mul_of_nonneg_left (hz₂ k i t q) hb)
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro pseq p hpseq hlim
    choose useq huB hru hzu using hpseq
    obtain ⟨u, huB_lim, φ, hφ_mono, hφ_lim⟩ := hB_cpt.tendsto_subseq huB
    refine ⟨u, huB_lim, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto
        ((continuous_fst.continuousAt.tendsto.comp hlim).comp hφ_mono.tendsto_atTop)
        (hobj_cont.continuousAt.tendsto.comp hφ_lim)
        (Filter.Eventually.of_forall fun n => hru (φ n))
    · intro k i t q
      have hcoord_z : Continuous (fun z : Fin K → R → Fin T → Fin T → ℝ => z k i t q) := by
        fun_prop
      have h1 := (hcoord_z.continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hlim)).comp hφ_mono.tendsto_atTop
      have h2 := (yRec_continuous I i k t q).continuousAt.tendsto.comp hφ_lim
      exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hzu (φ n) k i t q)
  have hp_not_mem : (obj12 uStar + ε, (0 : Fin K → R → Fin T → Fin T → ℝ)) ∉ S := by
    rintro ⟨u, huB, hobj_ge, hY_ge⟩
    have huF : u ∈ F := ⟨huB, hY_ge⟩
    have hle : obj12 u ≤ obj12 uStar := hmax huF
    linarith
  obtain ⟨f0, csep0, hfc0, hfS0⟩ :=
    geometric_hahn_banach_point_closed hS_conv hS_closed hp_not_mem
  let f := -f0
  let csep := -csep0
  have hfS : ∀ y ∈ S, f y < csep := fun y hy => neg_lt_neg (hfS0 y hy)
  have hfc : csep < f (obj12 uStar + ε, (0 : Fin K → R → Fin T → Fin T → ℝ)) := neg_lt_neg hfc0
  let a : ℝ := f (1, 0)
  let μraw : Fin K → R → Fin T → Fin T → ℝ :=
    fun k i t q => f (0, fun k' i' t' q' => if k' = k ∧ i' = i ∧ t' = t ∧ q' = q then 1 else 0)
  have hf_eval : ∀ r z, f (r, z) = a * r + ∑ k, ∑ i, ∑ t, ∑ q, μraw k i t q * z k i t q :=
    fun r z => eval_dual f r z
  have h0S : (obj12 0, (0 : Fin K → R → Fin T → Fin T → ℝ)) ∈ S :=
    ⟨0, h0B, le_rfl, fun k i t q => yRec_zero_nonneg I i k t q⟩
  have ha_nonneg : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    let t0 : ℝ := max 0 ((csep - a * obj12 0) / (-a) + 1)
    have ht0_nn : 0 ≤ t0 := le_max_left _ _
    have hmem : (obj12 0 - t0, (0 : Fin K → R → Fin T → Fin T → ℝ)) ∈ S :=
      ⟨0, h0B, by linarith, fun k i t q => yRec_zero_nonneg I i k t q⟩
    have hlt' := hfS _ hmem
    rw [hf_eval] at hlt'
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt'
    have ht0_ge : (csep - a * obj12 0) / (-a) + 1 ≤ t0 := le_max_right _ _
    have hna : 0 < -a := by linarith
    have hmul := mul_le_mul_of_nonneg_left ht0_ge (le_of_lt hna)
    have hsimp : (-a) * ((csep - a * obj12 0) / (-a) + 1) = csep - a * obj12 0 + (-a) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hna), mul_one]
    linarith
  have ha_pos : 0 < a := by
    rcases lt_or_eq_of_le ha_nonneg with hpos | ha0
    · exact hpos
    · exfalso
      have h1 := hfS _ h0S
      rw [hf_eval, ← ha0] at h1
      rw [hf_eval, ← ha0] at hfc
      simp only [zero_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1 hfc
      linarith
  have hμ_nonneg : ∀ k i t q, 0 ≤ μraw k i t q := by
    intro k0 i0 t0 q0
    by_contra hlt
    push Not at hlt
    let s0 : ℝ := max 0 ((csep - a * obj12 0) / (-μraw k0 i0 t0 q0) + 1)
    have hs0_nn : 0 ≤ s0 := le_max_left _ _
    let z0 : Fin K → R → Fin T → Fin T → ℝ :=
      fun k i t q => if k = k0 ∧ i = i0 ∧ t = t0 ∧ q = q0 then -s0 else 0
    have hmem : (obj12 0, z0) ∈ S := by
      refine ⟨0, h0B, le_rfl, fun k i t q => ?_⟩
      have hy0 := yRec_zero_nonneg I i k t q
      simp only [z0, Y]
      split_ifs <;> linarith
    have hlt' := hfS _ hmem
    rw [hf_eval] at hlt'
    have hsum_z0 : ∑ k, ∑ i, ∑ t, ∑ q, μraw k i t q * z0 k i t q = μraw k0 i0 t0 q0 * (-s0) := by
      rw [Finset.sum_eq_single k0]
      · rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single t0]
          · rw [Finset.sum_eq_single q0]
            · simp [z0]
            · intro q _ hq; simp [z0, hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro t _ ht; exact Finset.sum_eq_zero fun q _ => by simp [z0, ht]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun q _ => by simp [z0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ =>
          Finset.sum_eq_zero fun q _ => by simp [z0, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_z0] at hlt'
    have hs0_ge : (csep - a * obj12 0) / (-μraw k0 i0 t0 q0) + 1 ≤ s0 := le_max_right _ _
    have hnμ : 0 < -μraw k0 i0 t0 q0 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hs0_ge (le_of_lt hnμ)
    have hsimp : (-μraw k0 i0 t0 q0) * ((csep - a * obj12 0) / (-μraw k0 i0 t0 q0) + 1) =
        csep - a * obj12 0 + (-μraw k0 i0 t0 q0) := by
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hnμ), mul_one]
    linarith
  let μ : Fin K → R → Fin T → Fin T → ℝ := fun k i t q => μraw k i t q / a
  have hμ_nn : ∀ k i t q, 0 ≤ μ k i t q := fun k i t q =>
    div_nonneg (hμ_nonneg k i t q) (le_of_lt ha_pos)
  -- For every u ∈ B, obj12 u + ∑ μ * Y u ≤ obj12 uStar + ε
  have hL_le : ∀ u ∈ B,
      obj12 u + ∑ k, ∑ i, ∑ t, ∑ q, μ k i t q * Y I u k i t q ≤ obj12 uStar + ε := by
    intro u huB
    have huS : (obj12 u, Y I u) ∈ S := ⟨u, huB, le_rfl, fun _ _ _ _ => le_rfl⟩
    have h1 := lt_trans (hfS _ huS) hfc
    rw [hf_eval, hf_eval] at h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1
    have hdiv : obj12 u + ∑ k, ∑ i, ∑ t, ∑ q, μ k i t q * Y I u k i t q =
        (a * obj12 u + ∑ k, ∑ i, ∑ t, ∑ q, μraw k i t q * Y I u k i t q) / a := by
      simp only [μ, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt ha_pos)]
    rw [hdiv, div_le_iff₀ ha_pos]
    linarith
  -- Choose maximizing u_max ∈ B for the Lagrangian
  let uMax : Fin K → J → Fin T → Fin T → ℝ := fun k j t q =>
    if 0 ≤ I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ (k : ℕ) (t : ℕ) i q then
      I.lam k t j * wStar I.chain k t q
    else 0
  have huMaxB : uMax ∈ B := by
    refine ⟨fun k j t q => ?_, fun k j t q => ?_⟩
    · simp only [uMax]
      split_ifs
      · exact mul_nonneg (I.lam_nonneg k t j) (hw_nn k t q)
      · exact le_rfl
    · simp only [uMax]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (I.lam_nonneg k t j) (hw_nn k t q)
  have hJtilde_eq :
      (∑ i, I.alpha μ 0 0 i I.chain.D0 * (I.c i : ℝ)) + I.beta μ 0 0 I.chain.D0 =
      obj12 uMax + ∑ k, ∑ i, ∑ t, ∑ q, μ k i t q * Y I uMax k i t q := by
    rw [lagrangian_identity I hK μ uMax]
    congr 1
    rw [← beta_eq_sum_wStar I hK μ]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [uMax]
    split_ifs with h
    · rw [max_eq_left h]; ring
    · push Not at h
      rw [max_eq_right (le_of_lt h)]; ring
  have hOPT_le : I.OPT ≤
      (∑ i, I.alpha μ 0 0 i I.chain.D0 * (I.c i : ℝ)) + I.beta μ 0 0 I.chain.D0 := by
    unfold Instance.OPT
    have h1 := CalendarDependentRM.relaxed_dominates I μ hμ_nn ⟨0, hK⟩ ⟨0, I.chain.D0.pos⟩
      I.c I.chain.D0
    have h2 := CalendarDependentRM.lemma_B_1 I μ ⟨0, hK⟩ ⟨0, I.chain.D0.pos⟩
      (fun i => (I.c i : ℤ)) I.chain.D0
    simp only [Int.cast_natCast] at h2
    linarith
  linarith [hL_le uMax huMaxB]

lemma opt_le_objective_fintype (hK : 0 < K) {x : Fin K → J → Fin T → Fin T → ℝ}
    (hx : I.IsOptimal x) : I.OPT ≤ I.objective x := by
  obtain ⟨u, hfeas12, hOPT⟩ := opt_le_obj12 I hK
  let x' : Fin K → J → Fin T → Fin T → ℝ :=
    fun k j t q => u k j t q / I.chain.prob (I.chain.reach k t q)
  have hu_zero_of_prob_zero : ∀ k j t q,
      I.chain.prob (I.chain.reach k t q) = 0 → u k j t q = 0 := by
    intro k j t q hp
    have h1 := hfeas12.u_nonneg k j t q
    have h2 := hfeas12.u_le k j t q
    rw [CalendarDependentRM.lemma_B_2 I.chain hfeas12.mem_W k t q, hp, mul_zero] at h2
    linarith
  have hcap_pos : ∀ i k t q, 0 < I.chain.prob (I.chain.reach k t q) →
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
          (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
            x' ℓ j s p) +
        ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x' k j s q ≤ (I.c i : ℝ) := by
    intro i k t q hpos
    have hb3 := CalendarDependentRM.lemma_B_3 I hfeas12 i k t q
    have hy0 := hfeas12.y_nonneg k i t q
    have hle :
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (I.chain.reach k t q) (I.chain.reach ℓ s p) *
              u ℓ j s p) +
          ∑ s ∈ Finset.Iic t, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (fun d => t ≤ d k) (I.chain.reach k s q) *
              u k j s q ≤
          I.chain.prob (I.chain.reach k t q) * (I.c i : ℝ) := by linarith
    have hdiv : ((∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (I.chain.reach k t q) (I.chain.reach ℓ s p) *
              u ℓ j s p) +
          ∑ s ∈ Finset.Iic t, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (fun d => t ≤ d k) (I.chain.reach k s q) *
              u k j s q) / I.chain.prob (I.chain.reach k t q) ≤ (I.c i : ℝ) :=
      (div_le_iff₀ hpos).mpr (by linarith)
    rw [add_div] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    congr 1
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hp : I.chain.prob (I.chain.reach ℓ s p) = 0
      · have hu0 := hu_zero_of_prob_zero ℓ j s p hp
        simp [x', hu0]
      · unfold DemandChain.condProb
        have hsym : I.chain.prob (fun d => I.chain.reach ℓ s p d ∧ I.chain.reach k t q d) =
            I.chain.prob (fun d => I.chain.reach k t q d ∧ I.chain.reach ℓ s p d) :=
          prob_congr I.chain fun d => and_comm
        simp only [x', hsym]
        field_simp [ne_of_gt hpos, hp]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hst : s ≤ t := Finset.mem_Iic.mp hs
      have hs_pos : 0 < I.chain.prob (I.chain.reach k s q) := by
        refine lt_of_lt_of_le hpos (prob_mono I.chain fun d hd => ?_)
        exact ⟨le_trans hst hd.1, hd.2⟩
      unfold DemandChain.condProb
      have hnum : I.chain.prob (fun d => t ≤ d k ∧ I.chain.reach k s q d) =
          I.chain.prob (I.chain.reach k t q) :=
        prob_congr I.chain fun d => by
          unfold DemandChain.reach
          constructor
          · rintro ⟨ht, _, hq⟩; exact ⟨ht, hq⟩
          · rintro ⟨ht, hq⟩; exact ⟨ht, le_trans hst ht, hq⟩
      rw [hnum]
      simp only [x']
      field_simp [ne_of_gt hpos, ne_of_gt hs_pos]
  have hx'_feas : I.Feasible x' := {
    nonneg := fun k j t q => div_nonneg (hfeas12.u_nonneg k j t q) (prob_nonneg I.chain _)
    le_lam := fun k j t q => by
      by_cases hp : I.chain.prob (I.chain.reach k t q) = 0
      · simp [x', hp, I.lam_nonneg k t j]
      · have hpos : 0 < I.chain.prob (I.chain.reach k t q) :=
          lt_of_le_of_ne (prob_nonneg I.chain _) (Ne.symm hp)
        rw [div_le_iff₀ hpos]
        have hle := hfeas12.u_le k j t q
        rwa [CalendarDependentRM.lemma_B_2 I.chain hfeas12.mem_W k t q] at hle
    capacity := fun i k t q => by
      by_cases hpos : 0 < I.chain.prob (I.chain.reach k t q)
      · exact hcap_pos i k t q hpos
      · have hp0 : I.chain.prob (I.chain.reach k t q) = 0 :=
          le_antisymm (not_lt.mp hpos) (prob_nonneg I.chain _)
        have hfirst : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t q) *
              x' ℓ j s p) = 0 := by
          refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun s _ =>
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
          unfold DemandChain.condProb
          simp [hp0]
        rw [hfirst, zero_add]
        let Spos := (Finset.Iic t).filter (fun s => 0 < I.chain.prob (I.chain.reach k s q))
        by_cases hSne : Spos.Nonempty
        · let t0 := Spos.max' hSne
          have ht0_mem : t0 ∈ Spos := Finset.max'_mem Spos hSne
          have ht0_pos : 0 < I.chain.prob (I.chain.reach k t0 q) := (Finset.mem_filter.mp ht0_mem).2
          have ht0_le : t0 ≤ t := Finset.mem_Iic.mp (Finset.mem_filter.mp ht0_mem).1
          have hsum_eq : ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x' k j s q =
              ∑ s ∈ Finset.Iic t0, ∑ j, (I.a i j : ℝ) * x' k j s q := by
            symm
            refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr ht0_le) fun s hs hnot => ?_
            have hnotS : s ∉ Spos := fun h => hnot (Finset.mem_Iic.mpr (Finset.le_max' Spos s h))
            have hs_np : ¬ 0 < I.chain.prob (I.chain.reach k s q) := by
              intro h; exact hnotS (Finset.mem_filter.mpr ⟨hs, h⟩)
            have hs0 : I.chain.prob (I.chain.reach k s q) = 0 :=
              le_antisymm (not_lt.mp hs_np) (prob_nonneg I.chain _)
            exact Finset.sum_eq_zero fun j _ => by simp [x', hs0]
          rw [hsum_eq]
          have hcap0 := hcap_pos i k t0 q ht0_pos
          have hnn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
              (I.a i j : ℝ) * I.chain.condProb (I.chain.reach ℓ s p) (I.chain.reach k t0 q) *
                x' ℓ j s p :=
            Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun s _ =>
              Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ =>
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (condProb_nonneg I.chain _ _))
                  (div_nonneg (hfeas12.u_nonneg ℓ j s p) (prob_nonneg I.chain _))
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          have hzero : ∑ s ∈ Finset.Iic t, ∑ j, (I.a i j : ℝ) * x' k j s q = 0 := by
            refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun j _ => ?_
            have hnotS : s ∉ Spos := by simp [hSne]
            have hs_np : ¬ 0 < I.chain.prob (I.chain.reach k s q) := fun h =>
              hnotS (Finset.mem_filter.mpr ⟨hs, h⟩)
            have hs0 : I.chain.prob (I.chain.reach k s q) = 0 :=
              le_antisymm (not_lt.mp hs_np) (prob_nonneg I.chain _)
            simp [x', hs0]
          rw [hzero]
          exact Nat.cast_nonneg _
  }
  have hobj_eq : I.objective x' = ∑ k, ∑ t, ∑ q, ∑ j, I.f j * u k j t q := by
    unfold Instance.objective
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : I.chain.prob (I.chain.reach k t q) = 0
    · rw [hp, hu_zero_of_prob_zero k j t q hp]; ring
    · simp only [x']
      rw [mul_assoc, mul_div_cancel₀ _ hp]
  exact le_trans hOPT (hobj_eq ▸ hx.2 x' hx'_feas)

end FiniteResourceDuality

section ReduceToFiniteR

/-- Restrict an instance to the finite set of resources actually used by some product. -/
noncomputable def restrictInst {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T) :
    Instance {i : R // i ∈ Finset.univ.biUnion I.A} J K T where
  chain := I.chain
  A := fun j => (I.A j).attach.map ⟨fun x => ⟨x.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, x.2⟩⟩,
    fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  f := I.f
  lam := I.lam
  lam_nonneg := I.lam_nonneg
  lam_sum := I.lam_sum
  c := fun i => I.c i.1

lemma restrictInst_a {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (i : {i : R // i ∈ Finset.univ.biUnion I.A}) (j : J) :
    (restrictInst I).a i j = I.a i.1 j := by
  unfold Instance.a restrictInst
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  by_cases h : i.1 ∈ I.A j
  · rw [if_pos ⟨i.1, h, rfl⟩, if_pos h]
  · rw [if_neg (by rintro ⟨x, hx, rfl⟩; exact h hx), if_neg h]

lemma restrictInst_inF {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (y : R → ℕ) (u : J → Bool) :
    (restrictInst I).InF (fun i => y i.1) u ↔ I.InF y u := by
  constructor
  · intro h i j
    by_cases hi : i ∈ I.A j
    · have hmem : i ∈ Finset.univ.biUnion I.A := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
      have := h ⟨i, hmem⟩ j
      rwa [restrictInst_a] at this
    · unfold Instance.a; simp [hi]
  · intro h i j
    rw [restrictInst_a]
    exact h i.1 j

lemma restrictInst_valueFn {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T) :
    ∀ (k t : ℕ) (y : R → ℕ) (q : Fin T),
      (restrictInst I).valueFn k t (fun i => y i.1) q = I.valueFn k t y q := by
  intro k t y q
  unfold Instance.valueFn
  split_ifs with h
  · have hfilt : Finset.univ.filter ((restrictInst I).InF (fun i => y i.1)) =
        Finset.univ.filter (I.InF y) := by
      ext u; simp [restrictInst_inF]
    have hsup : ∀ (s₁ s₂ : Finset (J → Bool)) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
        (g₁ g₂ : (J → Bool) → ℝ), s₁ = s₂ → (∀ u ∈ s₁, g₁ u = g₂ u) →
        s₁.sup' h₁ g₁ = s₂.sup' h₂ g₂ := by
      intro s₁ s₂ h₁ h₂ g₁ g₂ hs hg
      subst hs
      exact Finset.sup'_congr h₁ rfl hg
    refine hsup _ _ _ _ _ _ hfilt fun u _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (fun i : {i : R // i ∈ Finset.univ.biUnion I.A} =>
          y i.1 - (restrictInst I).a i j * (u j).toNat) =
        (fun i => (fun r => y r - I.a r j * (u j).toNat) i.1) := by
      funext i; rw [restrictInst_a]
    rw [hsub]
    have ih1 := restrictInst_valueFn I k (t + 1) (fun r => y r - I.a r j * (u j).toNat) q
    have ih2 := restrictInst_valueFn I (k + 1) 0 (fun r => y r - I.a r j * (u j).toNat) ⟨t, h.2⟩
    simp only [restrictInst] at ih1 ih2 ⊢
    rw [ih1, ih2]
  · rfl
termination_by k t _ _ => (K - k, T - t)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

lemma restrictInst_feasible {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (x : Fin K → J → Fin T → Fin T → ℝ) :
    (restrictInst I).Feasible x ↔ I.Feasible x := by
  constructor
  · intro hx
    refine ⟨hx.nonneg, fun i k t q => ?_, hx.le_lam⟩
    by_cases hi : i ∈ Finset.univ.biUnion I.A
    · have hcap := hx.capacity ⟨i, hi⟩ k t q
      simp_rw [restrictInst_a] at hcap
      exact hcap
    · have ha0 : ∀ j, I.a i j = 0 := fun j => by
        unfold Instance.a
        rw [if_neg (fun hm => hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩))]
      simp [ha0]
  · intro hx
    refine ⟨hx.nonneg, fun i k t q => ?_, hx.le_lam⟩
    simp_rw [restrictInst_a]
    exact hx.capacity i.1 k t q

lemma restrictInst_isOptimal {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (x : Fin K → J → Fin T → Fin T → ℝ) :
    (restrictInst I).IsOptimal x ↔ I.IsOptimal x := by
  unfold Instance.IsOptimal
  have hobj : ∀ y, (restrictInst I).objective y = I.objective y := fun _ => rfl
  simp only [restrictInst_feasible, hobj]

end ReduceToFiniteR

end Thm31Aux

theorem solution {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T) :
    (∃ x, I.IsOptimal x) ∧ ∀ x, I.IsOptimal x → I.OPT ≤ I.objective x := by
  refine ⟨Thm31Aux.exists_isOptimal I, fun x hx => ?_⟩
  by_cases hK : 0 < K
  · let I' := Thm31Aux.restrictInst I
    have hOPT : I'.OPT = I.OPT := Thm31Aux.restrictInst_valueFn I 0 0 I.c I.chain.D0
    have hx' : I'.IsOptimal x := (Thm31Aux.restrictInst_isOptimal I x).mpr hx
    have hobj : I'.objective x = I.objective x := rfl
    rw [← hOPT, ← hobj]
    exact Thm31Aux.opt_le_objective_fintype I' hK hx'
  · have hK0 : K = 0 := by omega
    subst hK0
    unfold Instance.OPT Instance.valueFn Instance.objective
    simp
