-- Prove2me | solution 1 for ShapleyFair.observation_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:44:12.529953+00:00
-- url     : https://prove2.me/submissions/258227d1-a67f-4eb8-8454-14b4eceae6c2

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel


open Finset

namespace SFAux

/-- rank of `j` among `A` under the arrival order `π`. -/
def rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  (A.filter (fun l => π l < π j)).card

lemma rk_swap {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ A) (hj : j ∈ A) :
    rk A ((Equiv.swap i j).trans π) i = rk A π j := by
  unfold rk
  have : A.filter (fun l => π (Equiv.swap i j l) < π j) =
      (A.filter (fun l => π l < π j)).map (Equiv.swap i j).toEmbedding := by
    ext l
    simp only [mem_filter, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hl, h⟩
      refine ⟨Equiv.swap i j l, ⟨?_, h⟩, by simp⟩
      rcases eq_or_ne l i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rintro ⟨l', ⟨hl', h⟩, rfl⟩
      refine ⟨?_, by simpa using h⟩
      rcases eq_or_ne l' i with rfl | h1
      · simpa using hj
      rcases eq_or_ne l' j with rfl | h2
      · simpa using hi
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rw [this, card_map]

lemma rk_injOn {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    Set.InjOn (rk A π) A := by
  intro j hj j' hj' h
  by_contra hne
  have key : ∀ a b, a ∈ A → b ∈ A → π a < π b → rk A π a < rk A π b := by
    intro a b ha hb hab
    unfold rk
    apply card_lt_card
    refine ⟨fun l hl => ?_, fun hsub => ?_⟩
    · simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans hab⟩
    · have := hsub (show a ∈ A.filter (fun l => π l < π b) by simp [ha, hab])
      simp at this
  rcases lt_trichotomy (π j) (π j') with h1 | h1 | h1
  · exact absurd h (key _ _ hj hj' h1).ne
  · exact hne (π.injective h1)
  · exact absurd h.symm (key _ _ hj' hj h1).ne

lemma rk_lt {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (j : Fin n) (hj : j ∈ A) :
    rk A π j < A.card := by
  unfold rk
  apply card_lt_card
  refine ⟨filter_subset _ _, fun hsub => ?_⟩
  have := hsub hj
  simp at this

lemma image_rk {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    A.image (rk A π) = range A.card := by
  apply eq_of_subset_of_card_le
  · intro r hr
    simp only [mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    simpa using rk_lt A π j hj
  · rw [card_image_of_injOn (rk_injOn A π), card_range]

lemma card_filter_rk_eq_one {n : ℕ} (A : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (r : ℕ)
    (hr : r < A.card) : (A.filter (fun j => rk A π j = r)).card = 1 := by
  rw [card_eq_one]
  have : r ∈ A.image (rk A π) := by rw [image_rk]; simpa using hr
  simp only [mem_image] at this
  obtain ⟨j, hj, hjr⟩ := this
  refine ⟨j, ?_⟩
  ext l
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hl, hlr⟩
    exact rk_injOn A π hl hj (hlr.trans hjr.symm)
  · rintro rfl; exact ⟨hj, hjr⟩

/-- The key counting lemma: the rank of `i` among `A` is uniform. -/
theorem card_rk_eq {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (r : ℕ)
    (hr : r < A.card) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card * A.card =
      n.factorial := by
  have hj : ∀ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = r)).card := by
    intro j hjA
    apply card_bij (fun π _ => (Equiv.swap i j).trans π)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      rw [rk_swap A π i j hi hjA, hπ]
    · intro π _ π' _ h
      ext l
      have := congrArg (fun f : Equiv.Perm (Fin n) => f (Equiv.swap i j l)) h
      simp at this; rw [this]
    · intro π hπ
      refine ⟨(Equiv.swap i j).trans π, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hπ ⊢
        rw [← rk_swap A _ i j hi hjA]
        convert hπ using 2
        ext l; simp
      · ext l; simp
  have hsum : ∑ j ∈ A, (univ.filter (fun π : Equiv.Perm (Fin n) => rk A π j = r)).card =
      n.factorial := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, card_filter_rk_eq_one A _ r hr]
    simp [Fintype.card_perm]
  rw [sum_congr rfl hj, sum_const, smul_eq_mul] at hsum
  rw [mul_comm]; exact hsum

end SFAux

open Finset ShapleyFair

namespace SFAux

theorem sum_rk {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) (g : ℕ → ℝ) :
    (∑ π : Equiv.Perm (Fin n), g (rk A π i)) * A.card =
      n.factorial * ∑ c ∈ range A.card, g c := by
  rw [← sum_fiberwise_of_maps_to (g := fun π => rk A π i) (t := range A.card)
    (fun π _ => by simpa using rk_lt A π i hi)]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_congr rfl (fun π (hπ : π ∈ univ.filter (fun π => rk A π i = c)) => by
    rw [(mem_filter.1 hπ).2]), sum_const, nsmul_eq_mul]
  have h' : ((univ.filter (fun π : Equiv.Perm (Fin n) => rk A π i = c)).card : ℝ) * A.card
      = n.factorial := by exact_mod_cast card_rk_eq A i hi c (by simpa using hc)
  linear_combination (g c) * h'

lemma tele (A : ℕ → ℝ) (i : ℕ) : ∀ N, i ≤ N →
    ∑ t ∈ range N, (if i ≤ t then A t - A (t+1) else 0) = A i - A N := by
  intro N hN
  induction N with
  | zero => simp_all
  | succ N ih =>
    rcases Nat.lt_or_ge N i with h | h
    · have hi : i = N + 1 := by omega
      subst hi
      rw [sum_eq_zero]; · simp
      intro t ht; simp at ht; rw [if_neg (by omega)]
    · rw [sum_range_succ, ih h, if_pos h]; ring

lemma closed_sum {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ∑ t : Fin n, (if i ≤ t then a t - nextValue a t else 0) = a i := by
  set A : ℕ → ℝ := fun k => if h : k < n then a ⟨k, h⟩ else 0 with hA
  have h1 : ∀ t : Fin n, (if i ≤ t then a t - nextValue a t else 0) =
      (fun k : ℕ => if i.1 ≤ k then A k - A (k+1) else 0) t.1 := by
    intro t
    simp only [hA, dif_pos t.2, nextValue, Fin.le_def]
  rw [sum_congr rfl (fun t _ => h1 t), Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if i.1 ≤ k then A k - A (k+1) else 0) n, tele A i.1 n i.2.le]
  simp [hA]

lemma icv_eq {n : ℕ} (a : Fin n → ℝ) (ha : Antitone a) (S : Finset (Fin n)) :
    itemCoalitionValue a S =
      ∑ t, (a t - nextValue a t) * (if ∃ j ∈ S, j ≤ t then 1 else 0) := by
  unfold itemCoalitionValue
  split_ifs with hS
  · subst hS; simp
  · have hne : S.Nonempty := nonempty_iff_ne_empty.2 hS
    set j0 := S.min' hne
    have hg : IsGreatest {w : ℝ | ∃ i ∈ S, w = a i} (a j0) := by
      refine ⟨⟨j0, S.min'_mem hne, rfl⟩, ?_⟩
      rintro w ⟨j, hj, rfl⟩
      exact ha (S.min'_le j hj)
    rw [hg.csSup_eq, ← closed_sum a j0]
    refine sum_congr rfl fun t _ => ?_
    have : (∃ j ∈ S, j ≤ t) ↔ j0 ≤ t := by
      constructor
      · rintro ⟨j, hj, hjt⟩; exact (S.min'_le j hj).trans hjt
      · intro h; exact ⟨j0, S.min'_mem hne, h⟩
    by_cases h : j0 ≤ t
    · rw [if_pos h, if_pos (this.2 h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]; ring

lemma ind_diff {n : ℕ} (π : Equiv.Perm (Fin n)) (i t : Fin n) :
    ((if ∃ j ∈ insert i (predecessors π i), j ≤ t then (1:ℝ) else 0) -
      (if ∃ j ∈ predecessors π i, j ≤ t then 1 else 0)) =
      if i ≤ t ∧ rk (Iic t) π i = 0 then 1 else 0 := by
  have hrk : rk (Iic t) π i = 0 ↔ ¬ ∃ j ∈ predecessors π i, j ≤ t := by
    unfold rk predecessors
    rw [card_eq_zero, filter_eq_empty_iff]
    simp only [mem_Iic, not_lt, mem_filter, mem_univ, true_and, not_exists, not_and]
    constructor
    · intro h x hx hc; exact absurd (h hc) (not_le.2 hx)
    · intro h x hx; by_contra hc; exact h x (not_le.1 hc) hx
  by_cases h1 : ∃ j ∈ predecessors π i, j ≤ t
  · have h2 : ∃ j ∈ insert i (predecessors π i), j ≤ t := by
      obtain ⟨j, hj, hjt⟩ := h1; exact ⟨j, mem_insert_of_mem hj, hjt⟩
    rw [if_pos h1, if_pos h2, if_neg (fun h => (hrk.1 h.2) h1)]; ring
  · rw [if_neg h1]
    by_cases hit : i ≤ t
    · rw [if_pos ⟨i, mem_insert_self _ _, hit⟩, if_pos ⟨hit, hrk.2 h1⟩]; ring
    · have h2 : ¬ ∃ j ∈ insert i (predecessors π i), j ≤ t := by
        rintro ⟨j, hj, hjt⟩
        rcases mem_insert.1 hj with rfl | hj
        · exact hit hjt
        · exact h1 ⟨j, hj, hjt⟩
      rw [if_neg h2, if_neg (fun h => hit h.1)]; ring

theorem lemma_4_2_aux {n : ℕ} (a : Fin n → ℝ) (hsorted : Antitone a) :
    ∀ i, itemShapley a i = itemShapleyClosedForm a i := by
  intro i
  unfold itemShapley itemShapleyClosedForm
  have hm : ∀ π, itemMarginal a π i = ∑ t, (a t - nextValue a t) *
      (if i ≤ t ∧ rk (Iic t) π i = 0 then 1 else 0) := by
    intro π
    unfold itemMarginal
    rw [icv_eq a hsorted, icv_eq a hsorted, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← ind_diff, mul_sub]
  simp_rw [hm]
  rw [sum_comm, Fintype.card_perm, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases hit : i ≤ t
  · rw [if_pos (show i.1 ≤ t.1 from hit)]
    have hs := sum_rk (Iic t) i (by simpa using hit) (fun c => if c = 0 then (1:ℝ) else 0)
    simp only [Fin.card_Iic] at hs
    have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hsum1 : ∑ c ∈ range (t.1 + 1), (if c = 0 then (1:ℝ) else 0) = 1 := by
      rw [sum_ite_eq']; simp
    rw [hsum1, mul_one] at hs
    simp_rw [← mul_sum]
    have : ∑ π : Equiv.Perm (Fin n), (if i ≤ t ∧ rk (Iic t) π i = 0 then (1:ℝ) else 0) =
        ∑ π : Equiv.Perm (Fin n), (if rk (Iic t) π i = 0 then (1:ℝ) else 0) := by
      refine sum_congr rfl fun π _ => ?_
      simp [hit]
    rw [this]
    have hS : (∑ π : Equiv.Perm (Fin n), if rk (Iic t) π i = 0 then (1:ℝ) else 0) =
        n.factorial / ((t.1:ℝ)+1) := by
      rw [eq_div_iff (by positivity)]; push_cast at hs; exact hs
    rw [hS]; field_simp
  · rw [if_neg (show ¬ i.1 ≤ t.1 from hit)]
    simp [hit]

end SFAux

open Finset ShapleyFair

namespace SFAux

lemma icv_eq_sup' {n : ℕ} (b : Fin n → ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    itemCoalitionValue b S = S.sup' hS b := by
  unfold itemCoalitionValue
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := exists_mem_eq_sup' hS b
    exact ⟨j, hj, h⟩
  · rintro w ⟨j, hj, rfl⟩
    exact le_sup' b hj

lemma icv_empty {n : ℕ} (b : Fin n → ℝ) : itemCoalitionValue b ∅ = 0 := by
  simp [itemCoalitionValue]

lemma icv_nonneg {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset (Fin n)) :
    0 ≤ itemCoalitionValue b S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty]
  · rw [icv_eq_sup' b S hS]
    obtain ⟨j, hj⟩ := hS
    exact (hb j).trans (le_sup' b hj)

lemma icv_insert {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) (S : Finset (Fin n)) :
    itemCoalitionValue b (insert i S) = max (b i) (itemCoalitionValue b S) := by
  rw [icv_eq_sup' b _ (insert_nonempty i S)]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty, hb i]
  · rw [sup'_insert hS, icv_eq_sup' b S hS]

lemma itemMarginal_eq {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (π : Equiv.Perm (Fin n))
    (i : Fin n) : itemMarginal b π i =
      max (b i) (itemCoalitionValue b (predecessors π i)) -
        itemCoalitionValue b (predecessors π i) := by
  unfold itemMarginal; rw [icv_insert b hb]

lemma itemShapley_nonneg {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) :
    0 ≤ itemShapley b i := by
  unfold itemShapley
  apply div_nonneg _ (by positivity)
  apply sum_nonneg; intro π _
  rw [itemMarginal_eq b hb]; linarith [le_max_right (b i) (itemCoalitionValue b (predecessors π i))]

lemma itemShapley_zero {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (i : Fin n) (h : b i = 0) :
    itemShapley b i = 0 := by
  unfold itemShapley
  rw [sum_eq_zero, zero_div]
  intro π _
  rw [itemMarginal_eq b hb, h, max_eq_right (icv_nonneg b hb _)]; ring

/-- The welfare of a linear instance separates over items. -/
lemma lin_cv {n m : ℕ} (a : Fin n → Fin m → ℝ) (S : Finset (Fin n)) :
    coalitionValue (linearInstance a) S = ∑ e, itemCoalitionValue (fun j => a j e) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [coalitionValue, groupWelfare, icv_empty]
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  simp_rw [icv_eq_sup' _ S hS]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · choose j hjS hj using fun e => exists_mem_eq_sup' hS (fun j => a j e)
    refine ⟨fun i e => if i = j e then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i _ e; dsimp only; split_ifs <;> norm_num
    · intro i hi; ext e
      have : i ≠ j e := fun h => hi (h ▸ hjS e)
      simp [this]
    · intro e; rw [sum_ite_eq' S (j e) (fun _ => (1:ℝ)), if_pos (hjS e)]; rfl
    · simp only [linearInstance]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [hj e]
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' S (j e) (fun i => a i e), if_pos (hjS e)]
  · rintro w ⟨z, hz1, _, hz3, rfl⟩
    simp only [linearInstance]
    rw [sum_comm]
    refine sum_le_sum fun e _ => ?_
    calc ∑ i ∈ S, z i e * a i e ≤ ∑ i ∈ S, z i e * S.sup' hS (fun j => a j e) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_sup' (fun j => a j e) hi)
            (hz1 i hi e).1
      _ = S.sup' hS (fun j => a j e) := by rw [← sum_mul, hz3 e]; simp [fullBundle]

theorem additivity {n m : ℕ} (a : Fin n → Fin m → ℝ) :
    ∀ i, shapleyValue (linearInstance a) i = ∑ e, itemShapley (fun j => a j e) i := by
  intro i
  unfold shapleyValue itemShapley marginalContribution itemMarginal
  simp_rw [lin_cv, ← sum_sub_distrib]
  rw [sum_comm, sum_div]

theorem obs44 {n m : ℕ} (a : Fin n → Fin m → ℝ) (α : ℝ) (hα : 1 ≤ α) (x : Allocation n m)
    (hitem : ∀ i e, x i e * a i e ≥ itemShapley (fun j => a j e) i / α) :
    IsSVF (linearInstance a) α x := by
  refine ⟨hα, fun i => ?_⟩
  rw [additivity, sum_div]
  exact sum_le_sum fun e _ => hitem i e

/-! relabeling invariance -/

lemma icv_comp {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    itemCoalitionValue (b ∘ σ) S = itemCoalitionValue b (S.map σ.toEmbedding) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [icv_empty]
  · rw [icv_eq_sup' _ S hS, icv_eq_sup' _ _ (hS.map), sup'_map]; rfl

lemma pred_comp {n : ℕ} (σ π : Equiv.Perm (Fin n)) (i : Fin n) :
    predecessors (σ.symm.trans π) (σ i) = (predecessors π i).map σ.toEmbedding := by
  ext x
  simp only [predecessors, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  constructor
  · intro h; exact ⟨σ.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

theorem itemShapley_comp {n : ℕ} (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    itemShapley (b ∘ σ) i = itemShapley b (σ i) := by
  unfold itemShapley
  congr 1
  have h : ∀ π, itemMarginal (b ∘ σ) π i = itemMarginal b (σ.symm.trans π) (σ i) := by
    intro π
    unfold itemMarginal
    rw [icv_comp, icv_comp, pred_comp, map_insert]; rfl
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ (fun π => by
    simp [Equiv.Perm.mul_def]; rfl)

end SFAux

open ShapleyFair in
theorem solution {n m : ℕ} (hn : 0 < n) (a : Fin n → Fin m → ℝ)
    (ha : ∀ i e, 0 ≤ a i e) (α : ℝ) (hα : 1 ≤ α) (x : Allocation n m)
    (hx : IsAllocation x)
    (hitem : ∀ i e, x i e * a i e ≥ itemShapley (fun j => a j e) i / α) :
    IsSVF (linearInstance a) α x :=
  SFAux.obs44 a α hα x hitem
