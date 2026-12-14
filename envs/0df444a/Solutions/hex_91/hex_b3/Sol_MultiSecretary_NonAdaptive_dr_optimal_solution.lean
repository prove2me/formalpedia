-- Prove2me | solution 1 for MultiSecretary.NonAdaptive.dr_optimal_solution
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:16:04.424758+00:00
-- url     : https://prove2.me/submissions/a6b1e198-2bd2-4336-8ea2-f7f9ddb80523

import Mathlib
import Definitions.hex_4a.hex_6a.Def_MultiSecretary_NonAdaptive_Model
set_option autoImplicit false
namespace MultiSecretary.NonAdaptive
open Finset

lemma abel_aux : ∀ (M : ℕ) (a N c : ℕ → ℝ) (δ A : ℝ), 0 ≤ δ → 0 ≤ A →
    (∀ j, j < M → 0 ≤ a j) → (∀ j, j < M → a j ≤ A) →
    (∀ i j, i ≤ j → j < M → a j ≤ a i) →
    (∀ l, l ≤ M → ∑ j ∈ range l, N j ≤ δ + ∑ j ∈ range l, c j) →
    ∑ j ∈ range M, a j * N j ≤ ∑ j ∈ range M, a j * c j + A * δ := by
  intro M
  induction M with
  | zero => intro a N c δ A h0 hA _ _ _ _; simp; positivity
  | succ M ih =>
    intro a N c δ A hδ hA hnn hle hanti hpre
    have h1 := hpre 1 (by omega)
    simp only [sum_range_one] at h1
    have ih' := ih (fun j => a (j+1)) (fun j => N (j+1)) (fun j => c (j+1))
      (δ + c 0 - N 0) (a 0) (by linarith) (hnn 0 (by omega))
      (fun j hj => hnn (j+1) (by omega))
      (fun j hj => hanti 0 (j+1) (by omega) (by omega))
      (fun i j hij hj => hanti (i+1) (j+1) (by omega) (by omega))
      (fun l hl => by
        have := hpre (l+1) (by omega)
        rw [sum_range_succ', sum_range_succ'] at this
        linarith)
    rw [sum_range_succ', sum_range_succ']
    have h2 : a 0 * δ ≤ A * δ := mul_le_mul_of_nonneg_right (hle 0 (by omega)) hδ
    nlinarith

lemma conv_sum {β : Type*} [AddCommMonoid β] {m : ℕ} (g : Fin m → β) (l : ℕ) (hl : l ≤ m) :
    ∑ i ∈ range l, (if h : i < m then g ⟨i, h⟩ else 0) =
      ∑ i ∈ univ.filter (fun i : Fin m => i.val < l), g i := by
  rw [sum_filter]
  have := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if i < l then (if h : i < m then g ⟨i, h⟩ else 0) else 0) m
  have h2 : ∑ i ∈ range m, (if i < l then (if h : i < m then g ⟨i, h⟩ else 0) else 0)
      = ∑ i ∈ range l, (if h : i < m then g ⟨i, h⟩ else 0) := by
    rw [← sum_filter]
    apply sum_congr
    · ext i; simp; omega
    · intros; rfl
  rw [← h2, ← this]
  apply sum_congr rfl
  intro i _
  simp

lemma abelFinR {m : ℕ} (a : Fin m → ℝ) (ha : Antitone a) (hnn : ∀ j, 0 ≤ a j)
    (N c : Fin m → ℝ)
    (hpre : ∀ l, l ≤ m → ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), N j
        ≤ ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), c j) :
    ∑ j, a j * N j ≤ ∑ j, a j * c j := by
  classical
  by_cases hm : m = 0
  · subst hm; simp
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  set af : ℕ → ℝ := fun i => if h : i < m then a ⟨i, h⟩ else 0 with haf
  set Nf : ℕ → ℝ := fun i => if h : i < m then N ⟨i, h⟩ else 0 with hNf
  set cf : ℕ → ℝ := fun i => if h : i < m then c ⟨i, h⟩ else 0 with hcf
  have key := abel_aux m af Nf cf 0 (a ⟨0, hm'⟩) le_rfl (hnn _)
    (fun j hj => by simp [haf, hj, hnn])
    (fun j hj => by simp only [haf, hj, dite_true]; exact ha (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    (fun i j hij hj => by
      simp only [haf, hj, dite_true, show i < m by omega]
      exact ha (Fin.mk_le_mk.mpr hij))
    (fun l hl => by
      rw [zero_add]
      have e1 := conv_sum N l hl
      have e2 := conv_sum c l hl
      rw [e1, e2]
      exact hpre l hl)
  have e3 := Fin.sum_univ_eq_sum_range (fun i => af i * Nf i) m
  have e4 := Fin.sum_univ_eq_sum_range (fun i => af i * cf i) m
  have e5 : ∑ j : Fin m, af j * Nf j = ∑ j, a j * N j := by
    apply sum_congr rfl; intro j _; simp [haf, hNf]
  have e6 : ∑ j : Fin m, af j * cf j = ∑ j, a j * c j := by
    apply sum_congr rfl; intro j _; simp [haf, hcf]
  rw [e5] at e3; rw [e6] at e4
  rw [e3, e4]; simpa using key

lemma split_succR {m : ℕ} (g : Fin m → ℝ) (l : ℕ) (hl : l < m) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val < l + 1), g i
      = ∑ i ∈ univ.filter (fun i : Fin m => i.val < l), g i + g ⟨l, hl⟩ := by
  have : univ.filter (fun i : Fin m => i.val < l + 1)
      = insert ⟨l, hl⟩ (univ.filter (fun i : Fin m => i.val < l)) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [this, sum_insert (by simp), add_comm]

lemma Fbar_nonneg {m : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) (l : ℕ) : 0 ≤ Fbar f l :=
  sum_nonneg (fun i _ => (hf.1 i).le)

lemma Fbar_succ {m : ℕ} (f : Fin m → ℝ) (l : ℕ) (hl : l < m) :
    Fbar f (l+1) = Fbar f l + f ⟨l, hl⟩ := split_succR f l hl

lemma Fbar_zero {m : ℕ} (f : Fin m → ℝ) : Fbar f 0 = 0 := by simp [Fbar]

lemma sStar_prefix {m : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) (n k : ℕ) :
    ∀ l, l ≤ m → ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), sStar f n k j
      = min (k : ℝ) (n * Fbar f l) := by
  intro l
  induction l with
  | zero => intro _; simp [Fbar_zero]
  | succ l ih =>
    intro hl
    have hl' : l < m := by omega
    rw [split_succR _ l hl', ih (by omega), Fbar_succ f l hl']
    unfold sStar
    have h0 : 0 ≤ (n:ℝ) * f ⟨l, hl'⟩ := mul_nonneg (Nat.cast_nonneg _) (hf.1 _).le
    have h1 : (0:ℝ) ≤ n * Fbar f l := mul_nonneg (Nat.cast_nonneg _) (Fbar_nonneg f hf l)
    show min (k:ℝ) (n * Fbar f l) + min ((n:ℝ) * f ⟨l, hl'⟩) (max 0 ((k:ℝ) - n * Fbar f l))
      = min (k:ℝ) (n * (Fbar f l + f ⟨l, hl'⟩))
    rcases le_total (k:ℝ) (n * Fbar f l) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith), min_eq_left]
      · ring
      · nlinarith
    · rw [min_eq_right h, max_eq_right (by linarith)]
      rcases le_total ((n:ℝ) * f ⟨l, hl'⟩) ((k:ℝ) - n * Fbar f l) with h2 | h2
      · rw [min_eq_left h2, min_eq_right]; · ring
        nlinarith
      · rw [min_eq_right h2, min_eq_left]; · ring
        nlinarith

lemma sStar_feas {m : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) (n k : ℕ) :
    ((∀ j, 0 ≤ sStar f n k j ∧ sStar f n k j ≤ (n : ℝ) * f j) ∧
      ∑ j, sStar f n k j ≤ (k : ℝ)) := by
  refine ⟨fun j => ⟨?_, min_le_left _ _⟩, ?_⟩
  · unfold sStar
    exact le_min (mul_nonneg (Nat.cast_nonneg _) (hf.1 j).le) (le_max_left _ _)
  · have := sStar_prefix f hf n k m le_rfl
    have hfl : univ.filter (fun i : Fin m => i.val < m) = univ := by ext i; simp
    rw [hfl] at this
    rw [this]; exact min_le_left _ _

lemma feas_le {m : ℕ} (a f : Fin m → ℝ) (ha : IsValues a) (hf : IsMasses f) (n k : ℕ)
    (s : Fin m → ℝ) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (n : ℝ) * f j) (hk : ∑ j, s j ≤ (k : ℝ)) :
    ∑ j, a j * s j ≤ ∑ j, a j * sStar f n k j := by
  apply abelFinR a ha.1.antitone (fun j => (ha.2 j).le)
  intro l hl
  rw [sStar_prefix f hf n k l hl]
  apply le_min
  · calc ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), s j ≤ ∑ j, s j :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (hs i).1)
      _ ≤ k := hk
  · calc ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), s j
        ≤ ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), (n:ℝ) * f j :=
          sum_le_sum (fun i _ => (hs i).2)
      _ = n * Fbar f l := by rw [← mul_sum]; rfl

lemma DR_eq {m : ℕ} (a f : Fin m → ℝ) (ha : IsValues a) (hf : IsMasses f) (n k : ℕ) :
    DR a f n k = ∑ j, a j * sStar f n k j := by
  have hfe := sStar_feas f hf n k
  unfold DR
  apply IsGreatest.csSup_eq
  refine ⟨⟨sStar f n k, hfe.1, hfe.2, rfl⟩, ?_⟩
  rintro v ⟨s, hs, hk, rfl⟩
  exact feas_le a f ha hf n k s hs hk

-- product measure facts
lemma prob_sum {m n : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) :
    ∑ x : Fin n → Fin m, prob f x = 1 := by
  unfold prob
  have := Finset.prod_univ_sum (fun (_ : Fin n) => (univ : Finset (Fin m))) (fun _ i => f i)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [hf.2]

lemma prob_ind {m n : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) (t : Fin n) (j : Fin m) :
    ∑ x : Fin n → Fin m, prob f x * (if x t = j then 1 else 0) = f j := by
  classical
  have := Finset.prod_univ_sum (fun (_ : Fin n) => (univ : Finset (Fin m)))
    (fun u i => if u = t then (if i = j then f i else 0) else f i)
  rw [Fintype.piFinset_univ] at this
  have e1 : ∀ x : Fin n → Fin m, prob f x * (if x t = j then 1 else 0)
      = ∏ u, (if u = t then (if x u = j then f (x u) else 0) else f (x u)) := by
    intro x
    unfold prob
    rw [← Finset.mul_prod_erase univ (fun u => f (x u)) (mem_univ t),
      ← Finset.mul_prod_erase univ
        (fun u => (if u = t then (if x u = j then f (x u) else 0) else f (x u))) (mem_univ t)]
    have : ∏ u ∈ univ.erase t, (if u = t then (if x u = j then f (x u) else 0) else f (x u))
        = ∏ u ∈ univ.erase t, f (x u) := by
      apply prod_congr rfl
      intro u hu
      rw [if_neg (ne_of_mem_erase hu)]
    rw [this]
    by_cases h : x t = j <;> simp [h]
  simp_rw [e1]
  rw [← this]
  rw [← Finset.mul_prod_erase univ _ (mem_univ t)]
  have : ∏ u ∈ univ.erase t, (∑ i, if u = t then (if i = j then f i else 0) else f i) = 1 := by
    apply prod_eq_one
    intro u hu
    have hu' : u ≠ t := ne_of_mem_erase hu
    simp only [hu', if_false]
    exact hf.2
  rw [this]
  simp

lemma count_exp {m n : ℕ} (f : Fin m → ℝ) (hf : IsMasses f) (j : Fin m) :
    ∑ x : Fin n → Fin m, prob f x * ((univ.filter (fun t : Fin n => x t = j)).card : ℝ)
      = n * f j := by
  classical
  have : ∀ x : Fin n → Fin m, ((univ.filter (fun t : Fin n => x t = j)).card : ℝ)
      = ∑ t : Fin n, (if x t = j then 1 else 0) := by
    intro x; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [this, mul_sum]
  rw [sum_comm]
  simp_rw [prob_ind f hf]
  simp

lemma sum_fiber {m n : ℕ} (a : Fin m → ℝ) (x : Fin n → Fin m) (S : Finset (Fin n)) :
    ∑ t ∈ S, a (x t) = ∑ j, a j * ((S.filter (fun t => x t = j)).card : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := x) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (g := fun _ => a j)]
  · simp [mul_comm]
  · intro t ht
    simp only [mem_filter] at ht
    rw [ht.2]

lemma Voff_le {m : ℕ} (a f : Fin m → ℝ) (ha : IsValues a) (hf : IsMasses f) (n k : ℕ) :
    Voff a f n k ≤ DR a f n k := by
  classical
  have hne : (univ.filter (fun S : Finset (Fin n) => S.card ≤ k)).Nonempty := ⟨∅, by simp⟩
  have hmax : ∀ x : Fin n → Fin m, ∃ S : Finset (Fin n), S.card ≤ k ∧
      offMax a k x = ∑ t ∈ S, a (x t) := by
    intro x
    obtain ⟨S, hS, hE⟩ := Finset.exists_mem_eq_sup' hne (fun S => ∑ t ∈ S, a (x t))
    exact ⟨S, (mem_filter.mp hS).2, hE⟩
  choose S hSk hSv using hmax
  set N : Fin m → (Fin n → Fin m) → ℝ :=
    fun j x => (((S x).filter (fun t => x t = j)).card : ℝ) with hN
  have hp : ∀ x : Fin n → Fin m, 0 ≤ prob f x := fun x =>
    prod_nonneg (fun t _ => (hf.1 _).le)
  set s : Fin m → ℝ := fun j => ∑ x, prob f x * N j x with hs
  have hNle : ∀ j x, N j x ≤ ((univ.filter (fun t : Fin n => x t = j)).card : ℝ) := by
    intro j x
    simp only [hN]
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
  have hfeas : (∀ j, 0 ≤ s j ∧ s j ≤ (n : ℝ) * f j) ∧ ∑ j, s j ≤ (k : ℝ) := by
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · exact sum_nonneg (fun x _ => mul_nonneg (hp x) (Nat.cast_nonneg _))
    · rw [← count_exp (n := n) f hf j]
      exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hNle j x) (hp x))
    · have : ∑ j, s j = ∑ x, prob f x * ((S x).card : ℝ) := by
        simp only [hs]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [← mul_sum]
        congr 1
        simp only [hN]
        rw [← Nat.cast_sum]
        congr 1
        exact (card_eq_sum_card_fiberwise (f := x) (fun _ _ => mem_univ _)).symm
      rw [this]
      calc ∑ x, prob f x * ((S x).card : ℝ) ≤ ∑ x, prob f x * (k : ℝ) :=
            sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hSk x) (hp x))
        _ = k := by rw [← sum_mul, prob_sum f hf, one_mul]
  have hV : Voff a f n k = ∑ j, a j * s j := by
    unfold Voff expect
    have : ∀ x : Fin n → Fin m, prob f x * offMax a k x
        = ∑ j, a j * (prob f x * N j x) := by
      intro x
      rw [hSv x, sum_fiber a x (S x), mul_sum]
      apply sum_congr rfl; intro j _; simp only [hN]; ring
    simp_rw [this]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [hs]
    rw [mul_sum]
  rw [hV, DR_eq a f ha hf]
  exact feas_le a f ha hf n k s hfeas.1 hfeas.2

theorem main {m : ℕ} (a f : Fin m → ℝ) (ha : IsValues a) (hf : IsMasses f)
    (n k : ℕ) (hkn : k ≤ n) :
    ((∀ j, 0 ≤ sStar f n k j ∧ sStar f n k j ≤ (n : ℝ) * f j) ∧
      ∑ j, sStar f n k j ≤ (k : ℝ)) ∧
    DR a f n k = ∑ j, a j * sStar f n k j ∧
    Voff a f n k ≤ DR a f n k :=
  ⟨sStar_feas f hf n k, DR_eq a f ha hf n k, Voff_le a f ha hf n k⟩

end MultiSecretary.NonAdaptive

theorem solution {m : ℕ} (a f : Fin m → ℝ) (ha : MultiSecretary.NonAdaptive.IsValues a)
    (hf : MultiSecretary.NonAdaptive.IsMasses f)
    (n k : ℕ) (hkn : k ≤ n) :
    ((∀ j, 0 ≤ MultiSecretary.NonAdaptive.sStar f n k j ∧
        MultiSecretary.NonAdaptive.sStar f n k j ≤ (n : ℝ) * f j) ∧
      ∑ j, MultiSecretary.NonAdaptive.sStar f n k j ≤ (k : ℝ)) ∧
    MultiSecretary.NonAdaptive.DR a f n k
      = ∑ j, a j * MultiSecretary.NonAdaptive.sStar f n k j ∧
    MultiSecretary.NonAdaptive.Voff a f n k ≤ MultiSecretary.NonAdaptive.DR a f n k :=
  MultiSecretary.NonAdaptive.main a f ha hf n k hkn
