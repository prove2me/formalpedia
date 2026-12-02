-- Prove2me | solution 1 for OnlineCRS.Matroid.S_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:13:24.066989+00:00
-- url     : https://prove2.me/submissions/f43985f2-692f-4187-bc5b-e6f5a01597b8

import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_99.hex_94.Def_OnlineCRS_Matroid_Construction

open scoped BigOperators

open OnlineCRS.Matroid

private noncomputable def avgBits {α : Type} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ A ∈ s.powerset, (∏ i ∈ s, if i ∈ A then x i else 1 - x i) * f A

private theorem avgBits_insert {α : Type} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) (x : α → ℝ) (f : Finset α → ℝ) :
    avgBits (insert a s) x f =
      (1 - x a) * avgBits s x f + x a * avgBits s x (fun A => f (insert a A)) := by
  classical
  unfold avgBits
  rw [Finset.sum_powerset_insert ha]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro A hA
    have hnot : a ∉ A := fun h => ha ((Finset.mem_powerset.mp hA) h)
    rw [Finset.prod_insert ha, if_neg hnot]
    ring
  · apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a A)]
    have heq : (∏ i ∈ s, if i ∈ insert a A then x i else 1 - x i) =
        ∏ i ∈ s, if i ∈ A then x i else 1 - x i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hia : i ≠ a := fun he => ha (he ▸ hi)
      simp only [Finset.mem_insert, hia, false_or]
    rw [heq]
    ring

private theorem avgBits_mono_fun {α : Type} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (f g : Finset α → ℝ) (hfg : ∀ A, f A ≤ g A) :
    avgBits s x f ≤ avgBits s x g := by
  apply Finset.sum_le_sum
  intro A hA
  apply mul_le_mul_of_nonneg_left (hfg A)
  apply Finset.prod_nonneg
  intro i hi
  split_ifs
  · exact hx0 i
  · exact sub_nonneg.mpr (hx1 i)

private theorem avgBits_mono {α : Type} [DecidableEq α]
    (s : Finset α) (x y : α → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (f : Finset α → ℝ) (hf : Monotone f) :
    avgBits s x f ≤ avgBits s y f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avgBits]
  | @insert a s ha ih =>
    rw [avgBits_insert s a ha, avgBits_insert s a ha]
    have hf' : Monotone (fun A => f (insert a A)) := by
      intro A B hAB
      exact hf (Finset.insert_subset_insert a hAB)
    have hm : avgBits s y f ≤ avgBits s y (fun A => f (insert a A)) :=
      avgBits_mono_fun s y (fun i => (hx0 i).trans (hxy i)) hy1 f _
        (fun A => hf (Finset.subset_insert a A))
    calc
      (1 - x a) * avgBits s x f + x a * avgBits s x (fun A => f (insert a A))
          ≤ (1 - x a) * avgBits s y f + x a * avgBits s y (fun A => f (insert a A)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (ih f hf) (sub_nonneg.mpr ((hxy a).trans (hy1 a))))
          (mul_le_mul_of_nonneg_left (ih _ hf') (hx0 a))
      _ ≤ (1 - y a) * avgBits s y f + y a * avgBits s y (fun A => f (insert a A)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (hxy a)) (sub_nonneg.mpr hm)]

open Classical in
private theorem spanIndicator_mono {α : Type} [DecidableEq α]
    (M : Matroid α) (T : Finset α) (e : α) :
    Monotone (fun A : Finset α =>
      if e ∈ M.closure (((A ∪ T : Finset α) : Set α) \ {e}) then (1 : ℝ) else 0) := by
  classical
  intro A B hAB
  have hset : (((A ∪ T : Finset α) : Set α) \ {e}) ⊆
      (((B ∪ T : Finset α) : Set α) \ {e}) :=
    Set.sdiff_subset_sdiff_left (Finset.coe_subset.mpr (Finset.union_subset_union hAB (le_refl T)))
  dsimp only
  split_ifs with hA hB hB
  · rfl
  · exact False.elim (hB (M.closure_mono hset hA))
  · norm_num
  · rfl

private theorem spanProb_mono_aux {α : Type} [Fintype α] [DecidableEq α]
    (M : Matroid α) (x y : α → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (hy1 : ∀ i, y i ≤ 1)
    (T U : Finset α) (hTU : T ⊆ U) (e : α) :
    spanProb M x T e ≤ spanProb M y U e := by
  classical
  let f := fun A : Finset α =>
    if e ∈ M.closure (((A ∪ T : Finset α) : Set α) \ {e}) then (1 : ℝ) else 0
  let g := fun A : Finset α =>
    if e ∈ M.closure (((A ∪ U : Finset α) : Set α) \ {e}) then (1 : ℝ) else 0
  have hfg : ∀ A, f A ≤ g A := by
    intro A
    have hset : (((A ∪ T : Finset α) : Set α) \ {e}) ⊆
        (((A ∪ U : Finset α) : Set α) \ {e}) :=
      Set.sdiff_subset_sdiff_left (Finset.coe_subset.mpr (Finset.union_subset_union (le_refl A) hTU))
    dsimp [f, g]
    split_ifs with hA hB hB
    · rfl
    · exact False.elim (hB (M.closure_mono hset hA))
    · norm_num
    · rfl
  calc
    spanProb M x T e = avgBits Finset.univ x f := by
      simp [spanProb, activeProb, avgBits, f]
    _ ≤ avgBits Finset.univ y f := avgBits_mono _ x y hx0 hxy hy1 f (spanIndicator_mono M T e)
    _ ≤ avgBits Finset.univ y g :=
      avgBits_mono_fun _ y (fun i => (hx0 i).trans (hxy i)) hy1 f g hfg
    _ = spanProb M y U e := by simp [spanProb, activeProb, avgBits, g]

theorem solution {α : Type} [Fintype α] [DecidableEq α]
    (M : Matroid α) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (x y : α → ℝ) (hx0 : ∀ e, 0 ≤ x e) (hxy : ∀ e, x e ≤ y e)
    (hy1 : ∀ e, y e ≤ 1) :
    Sfin M x b ⊆ Sfin M y b := by
  classical
  have hseq : ∀ i, Sseq M x b i ⊆ Sseq M y b i := by
    intro i
    induction i with
    | zero => simp [Sseq]
    | succ i ih =>
      intro e he
      simp only [Sseq, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact lt_of_lt_of_le he (spanProb_mono_aux M x y hx0 hxy hy1 _ _ ih e)
  exact hseq (Fintype.card α)
