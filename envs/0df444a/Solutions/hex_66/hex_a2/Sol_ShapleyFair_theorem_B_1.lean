-- Prove2me | solution 1 for ShapleyFair.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:54.996499+00:00
-- url     : https://prove2.me/submissions/b583e47e-a04c-44bf-b6c3-d18dc26039b2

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

/-- `F(c) = min(1, d c)`. -/
noncomputable def Fd (d : ℝ) (c : ℕ) : ℝ := min 1 (d * c)

lemma Fd_zero (d : ℝ) : Fd d 0 = 0 := by simp [Fd]

lemma Fd_mono {d : ℝ} (hd : 0 < d) {c c' : ℕ} (h : c ≤ c') : Fd d c ≤ Fd d c' := by
  unfold Fd; apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hd.le

lemma Fd_le_one (d : ℝ) (c : ℕ) : Fd d c ≤ 1 := min_le_left _ _

lemma Fd_succ_sub {d : ℝ} (hd : 0 < d) (c : ℕ) : 0 ≤ Fd d (c+1) - Fd d c ∧ Fd d (c+1) - Fd d c ≤ d := by
  refine ⟨by linarith [Fd_mono hd (Nat.le_succ c)], ?_⟩
  unfold Fd; push_cast
  rcases le_total 1 (d * c) with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]; linarith
  · rw [min_eq_right h]
    have := min_le_right 1 (d * ((c:ℝ) + 1))
    nlinarith

lemma sum_rk_refl {n : ℕ} (T : Finset (Fin n)) (g : ℕ → ℝ) :
    ∑ i ∈ T, g (rk T (Equiv.refl _) i) = ∑ c ∈ range T.card, g c := by
  rw [← image_rk T (Equiv.refl _), sum_image (rk_injOn T _)]

lemma tele_Fd (d : ℝ) (N : ℕ) : ∑ c ∈ range N, (Fd d (c+1) - Fd d c) = Fd d N := by
  rw [sum_range_sub (fun c => Fd d c), Fd_zero, sub_zero]

lemma delta_nonneg {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) (t : Fin n) :
    0 ≤ a t - nextValue a t := by
  unfold nextValue; split_ifs with h
  · exact sub_nonneg.2 (hs (Fin.le_def.2 (by simp)))
  · simp [ha t]

lemma sum_over_S_decomp {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) (y : Fin n → ℝ) :
    ∑ i ∈ S, a i * y i = ∑ t, (a t - nextValue a t) * ∑ i ∈ S.filter (fun j => j ≤ t), y i := by
  have : ∀ i, a i = ∑ t, if i ≤ t then a t - nextValue a t else 0 := fun i => (closed_sum a i).symm
  conv_lhs => arg 2; ext i; rw [this i, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma rk_refl {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    rk S (Equiv.refl _) i = (S.filter (fun l => l < i)).card := rfl

lemma filter_lt_eq {n : ℕ} (S : Finset (Fin n)) (t i : Fin n) (hit : i ≤ t) :
    S.filter (fun l => l < i) = (S.filter (fun j => j ≤ t)).filter (fun l => l < i) := by
  ext l; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (le_of_lt h2).trans hit⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

/-- Coalition value of the single-item capped linear game. -/
theorem capped_cv {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a)
    (d : ℝ) (hd : 0 < d ∧ d ≤ 1) (S : Finset (Fin n)) :
    coalitionValue (singleCappedLinearInstance a d) S =
      ∑ t, (a t - nextValue a t) * Fd d (S.filter (fun j => j ≤ t)).card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [coalitionValue, groupWelfare, Fd_zero]
  unfold coalitionValue groupWelfare
  rw [if_neg (nonempty_iff_ne_empty.1 hS)]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · -- attainment by the greedy split
    set j0 := S.min' hS
    set r : Fin n → ℕ := fun i => rk S (Equiv.refl _) i
    set Δ : Fin n → ℝ := fun i => Fd d (r i + 1) - Fd d (r i)
    have hr0 : r j0 = 0 := by
      show (S.filter (fun l => (Equiv.refl (Fin n)) l < (Equiv.refl (Fin n)) j0)).card = 0
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl; simp only [Equiv.refl_apply]; exact not_lt.2 (S.min'_le l hl)
    have hFS : d ≤ Fd d S.card := by
      have h1 : Fd d 1 = d := by simp [Fd, hd.2]
      calc d = Fd d 1 := h1.symm
        _ ≤ Fd d S.card := Fd_mono hd.1 (card_pos.2 hS)
    refine ⟨fun i _ => if i ∈ S then Δ i + (if i = j0 then 1 - Fd d S.card else 0) else 0,
      ?_, ?_, ?_, ?_⟩
    · intro i hi e
      simp only [if_pos hi]
      have h := Fd_succ_sub hd.1 (r i)
      split_ifs with hj
      · subst hj
        simp only [Δ, hr0, Fd_zero]
        have h1 : Fd d (0+1) = d := by simp [Fd, hd.2]
        rw [h1]
        constructor <;> linarith [Fd_le_one d S.card]
      · constructor <;> linarith
    · intro i hi; ext e; simp [hi]
    · intro e
      simp only [fullBundle]
      rw [sum_congr rfl (fun i hi => if_pos hi), sum_add_distrib, sum_ite_eq' S j0,
        if_pos (S.min'_mem hS)]
      simp only [Δ, r]
      rw [sum_rk_refl S (fun c => Fd d (c+1) - Fd d c), tele_Fd]; ring
    · simp only [singleCappedLinearInstance]
      have hmin : ∀ i ∈ S, min ((if i ∈ S then Δ i + (if i = j0 then 1 - Fd d S.card else 0)
          else 0)) d = Δ i := by
        intro i hi
        rw [if_pos hi]
        split_ifs with hj
        · subst hj
          simp only [Δ, hr0, Fd_zero]
          have h1 : Fd d (0+1) = d := by simp [Fd, hd.2]
          rw [h1, sub_zero]; exact min_eq_right (by linarith [Fd_le_one d S.card])
        · rw [add_zero]; exact min_eq_left (Fd_succ_sub hd.1 (r i)).2
      symm
      rw [sum_congr rfl (fun i hi => by rw [hmin i hi]), sum_over_S_decomp a S Δ]
      refine sum_congr rfl fun t _ => ?_
      congr 1
      set T := S.filter (fun j => j ≤ t)
      have hrT : ∀ i ∈ T, r i = rk T (Equiv.refl _) i := by
        intro i hi
        have hit := (mem_filter.1 hi).2
        simp only [r, rk_refl, T]
        rw [filter_lt_eq S t i hit]
      rw [sum_congr rfl (fun i hi => show Δ i = Fd d (rk T (Equiv.refl _) i + 1) -
          Fd d (rk T (Equiv.refl _) i) by show Fd d (r i + 1) - Fd d (r i) = _; rw [hrT i hi]),
        sum_rk_refl T (fun c => Fd d (c+1) - Fd d c), tele_Fd]
  · rintro w ⟨z, hz1, _, hz3, rfl⟩
    simp only [singleCappedLinearInstance]
    rw [sum_over_S_decomp a S (fun i => min (z i 0) d)]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (delta_nonneg a ha hs t)
    unfold Fd
    apply le_min
    · calc ∑ i ∈ S.filter (fun j => j ≤ t), min (z i 0) d
          ≤ ∑ i ∈ S, min (z i 0) d := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun i hi _ => le_min (hz1 i hi 0).1 hd.1.le)
        _ ≤ ∑ i ∈ S, z i 0 := sum_le_sum fun i _ => min_le_left _ _
        _ = 1 := by rw [hz3 0]; rfl
    · calc ∑ i ∈ S.filter (fun j => j ≤ t), min (z i 0) d
          ≤ ∑ i ∈ S.filter (fun j => j ≤ t), d := sum_le_sum fun i _ => min_le_right _ _
        _ = d * (S.filter (fun j => j ≤ t)).card := by rw [sum_const, nsmul_eq_mul]; ring

theorem B1_aux {n : ℕ} (a : Fin n → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a)
    (d : ℝ) (hd : 0 < d ∧ d ≤ 1) :
    ∀ i, shapleyValue (singleCappedLinearInstance a d) i = cappedShapleyClosedForm a d i := by
  intro i
  unfold shapleyValue cappedShapleyClosedForm marginalContribution
  have hcard : ∀ (π : Equiv.Perm (Fin n)) (t : Fin n),
      ((predecessors π i).filter (fun j => j ≤ t)).card = rk (Iic t) π i := by
    intro π t
    unfold rk predecessors; congr 1; ext l; simp [and_comm]
  have hcard2 : ∀ (π : Equiv.Perm (Fin n)) (t : Fin n),
      ((insert i (predecessors π i)).filter (fun j => j ≤ t)).card =
        rk (Iic t) π i + if i ≤ t then 1 else 0 := by
    intro π t
    rw [filter_insert, ← hcard π t]
    have hni : i ∉ predecessors π i := by simp [predecessors]
    split_ifs with h
    · rw [card_insert_of_notMem (fun h' => hni (mem_filter.1 h').1)]
    · rfl
  have hm : ∀ π, coalitionValue (singleCappedLinearInstance a d) (insert i (predecessors π i)) -
      coalitionValue (singleCappedLinearInstance a d) (predecessors π i) =
      ∑ t, (a t - nextValue a t) * (if i ≤ t then
        Fd d (rk (Iic t) π i + 1) - Fd d (rk (Iic t) π i) else 0) := by
    intro π
    rw [capped_cv a ha0 hsorted d hd, capped_cv a ha0 hsorted d hd, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [hcard2, hcard, ← mul_sub]
    split_ifs <;> simp
  simp_rw [hm]
  rw [sum_comm, Fintype.card_perm, Fintype.card_fin, sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases hit : i ≤ t
  · rw [if_pos (show i.1 ≤ t.1 from hit)]
    simp_rw [if_pos hit, ← mul_sum]
    have hs := sum_rk (Iic t) i (by simpa using hit) (fun c => Fd d (c+1) - Fd d c)
    simp only [Fin.card_Iic] at hs
    rw [tele_Fd] at hs
    have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hS : (∑ π : Equiv.Perm (Fin n), (Fd d (rk (Iic t) π i + 1) - Fd d (rk (Iic t) π i))) =
        n.factorial * Fd d (t.1 + 1) / ((t.1:ℝ)+1) := by
      rw [eq_div_iff (by positivity)]; push_cast at hs; exact hs
    rw [hS]
    have hF : Fd d (t.1 + 1) / ((t.1:ℝ) + 1) = 1 / max ((t.1:ℝ) + 1) (1 / d) := by
      unfold Fd; push_cast
      have ht : (0:ℝ) < t.1 + 1 := by positivity
      rcases le_total (d * ((t.1:ℝ) + 1)) 1 with h | h
      · rw [min_eq_right h, max_eq_right (by rw [le_div_iff₀ hd.1]; linarith)]
        field_simp
      · rw [min_eq_left h, max_eq_left (by rw [div_le_iff₀ hd.1]; linarith)]
    field_simp
    rw [div_eq_div_iff (by positivity) (by positivity)] at hF
    rw [mul_assoc, hF]; ring
  · rw [if_neg (show ¬ i.1 ≤ t.1 from hit)]
    simp [hit]

end SFAux

open ShapleyFair in
theorem solution {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (hsorted : Antitone a)
    (d : ℝ) (hd : 0 < d ∧ d ≤ 1) :
    ∀ i, shapleyValue (singleCappedLinearInstance a d) i =
      cappedShapleyClosedForm a d i :=
  SFAux.B1_aux a ha0 hsorted d hd
