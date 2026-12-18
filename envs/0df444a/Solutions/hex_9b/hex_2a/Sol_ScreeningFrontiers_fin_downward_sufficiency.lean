-- Prove2me | solution 1 for ScreeningFrontiers.fin_downward_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:59:53.898159+00:00
-- url     : https://prove2.me/submissions/cf05f7d3-c9ce-4023-9239-6c8e3ea83f88

import Mathlib

open MeasureTheory Set

noncomputable section

def fdsU {β : Type*} (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ) (x i : ℕ) : ℝ :=
  w (a x) (t i) - p x

def fdsFeas {β : Type*} (n : ℕ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ) (τ : ℕ → ℕ) : Prop :=
  (∀ i < n, ∀ j < i, fdsU w a p t (τ j) i ≤ fdsU w a p t (τ i) i) ∧
    ∀ i < n, 0 ≤ fdsU w a p t (τ i) i

def fdsObj {β : Type*} (n : ℕ) (μ lam : ℕ → ℝ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ)
    (τ : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, μ i * (lam i * fdsU w a p t (τ i) i + p (τ i))

def fdsS (n : ℕ) : Set (ℕ → ℕ) := {τ | ∀ i, (i < n → τ i < n) ∧ (n ≤ i → τ i = 0)}

lemma fdsS_finite (n : ℕ) : (fdsS n).Finite := by
  apply Set.Finite.subset (Set.finite_range
    (fun f : Fin n → Fin n => fun i => if h : i < n then (f ⟨i, h⟩ : ℕ) else 0))
  intro τ hτ
  refine ⟨fun i => ⟨τ i, (hτ i).1 i.2⟩, ?_⟩
  funext i
  by_cases h : i < n
  · simp [h]
  · simp [h, (hτ i).2 (not_lt.mp h)]

lemma fds_tail_nonneg (n : ℕ) (μ lam : ℕ → ℝ) (hμ : ∀ i < n, 0 ≤ μ i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, μ i * lam i ≤ ∑ i ∈ Finset.range n, μ i) (k : ℕ) (hk : k ≤ n) :
    0 ≤ ∑ i ∈ Finset.Ico k n, μ i * (1 - lam i) := by
  rcases Nat.lt_or_ge k n with hkn | hkn
  · by_cases h1 : lam k ≤ 1
    · apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Ico] at hi
      have := hlam k i hi.1 hi.2
      exact mul_nonneg (hμ i hi.2) (by linarith)
    · have h1' : 1 < lam k := not_le.mp h1
      have htot : 0 ≤ ∑ i ∈ Finset.range n, μ i * (1 - lam i) := by
        have : ∑ i ∈ Finset.range n, μ i * (1 - lam i) =
            ∑ i ∈ Finset.range n, μ i - ∑ i ∈ Finset.range n, μ i * lam i := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
        linarith
      have hhead : ∑ i ∈ Finset.range k, μ i * (1 - lam i) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        rw [Finset.mem_range] at hi
        have := hlam i k hi.le hkn
        exact mul_nonpos_of_nonneg_of_nonpos (hμ i (by omega)) (by linarith)
      have := Finset.sum_range_add_sum_Ico (fun i => μ i * (1 - lam i)) hk
      linarith
  · have : k = n := le_antisymm hk hkn
    subst this; simp

lemma fds_abel (n : ℕ) (ν G : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.Ico k n, ν i)
    (hG : ∀ i, i + 1 < n → G i ≤ G (i + 1)) (hG0 : 0 < n → 0 ≤ G 0) :
    0 ≤ ∑ i ∈ Finset.range n, ν i * G i := by
  have key : ∀ d k, k + d = n →
      (∑ i ∈ Finset.Ico k n, ν i) * G k ≤ ∑ i ∈ Finset.Ico k n, ν i * G i := by
    intro d
    induction d with
    | zero => intro k hk; subst hk; simp
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hkn, Finset.sum_eq_sum_Ico_succ_bot hkn]
      have h1 := ih (k + 1) (by omega)
      have h2 : 0 ≤ ∑ i ∈ Finset.Ico (k + 1) n, ν i := hc (k + 1) (by omega)
      rcases Nat.lt_or_ge (k + 1) n with h | h
      · have h3 := hG k h
        have h4 : (∑ i ∈ Finset.Ico (k + 1) n, ν i) * G k ≤
            (∑ i ∈ Finset.Ico (k + 1) n, ν i) * G (k + 1) := mul_le_mul_of_nonneg_left h3 h2
        nlinarith
      · have : Finset.Ico (k + 1) n = ∅ := Finset.Ico_eq_empty_of_le h
        simp [this]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have := key n 0 (by omega)
    rw [Finset.range_eq_Ico]
    exact le_trans (mul_nonneg (hc 0 (Nat.zero_le _)) (hG0 hn)) this

lemma fds_upper {β : Type*} (n : ℕ) (t μ lam : ℕ → ℝ) (hμ : ∀ i < n, 0 ≤ μ i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, μ i * lam i ≤ ∑ i ∈ Finset.range n, μ i)
    (w : β → ℝ → ℝ) (a : ℕ → β) (p : ℕ → ℝ) (τ : ℕ → ℕ) (hF : fdsFeas n w a p t τ) :
    fdsObj n μ lam w a p t τ ≤ ∑ i ∈ Finset.range n, μ i * (w (a (τ i)) (t i) - (1 - lam i) *
          ∑ j ∈ Finset.range i, (w (a (τ j)) (t (j + 1)) - w (a (τ j)) (t j))) := by
  set G : ℕ → ℝ := fun i => fdsU w a p t (τ i) i -
    ∑ j ∈ Finset.range i, (w (a (τ j)) (t (j + 1)) - w (a (τ j)) (t j)) with hGdef
  have hdiff : (∑ i ∈ Finset.range n, μ i * (w (a (τ i)) (t i) - (1 - lam i) *
          ∑ j ∈ Finset.range i, (w (a (τ j)) (t (j + 1)) - w (a (τ j)) (t j)))) -
        fdsObj n μ lam w a p t τ = ∑ i ∈ Finset.range n, (μ i * (1 - lam i)) * G i := by
    unfold fdsObj
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hGdef, fdsU]
    ring
  have hab := fds_abel n (fun i => μ i * (1 - lam i)) G
    (fun k hk => fds_tail_nonneg n μ lam hμ hlam hsum k hk)
    (by
      intro i hi
      have h1 := hF.1 (i + 1) hi i (Nat.lt_succ_self i)
      simp only [hGdef, fdsU, Finset.sum_range_succ] at h1 ⊢
      linarith)
    (by
      intro hn
      have := hF.2 0 hn
      simp only [hGdef, fdsU] at this ⊢
      simpa using this)
  linarith


def fdsGood {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β) (τ : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ m → j < n → le (a (τ i)) (a (τ j))

def fdsF {β : Type*} (n : ℕ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ) (τ : ℕ → ℕ) : Prop :=
  τ ∈ fdsS n ∧ fdsFeas n w a p t τ

def fdsO1 {β : Type*} (n : ℕ) (μ lam : ℕ → ℝ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ)
    (τ : ℕ → ℕ) : Prop :=
  fdsF n w a p t τ ∧ ∀ τ', fdsF n w a p t τ' →
    fdsObj n μ lam w a p t τ' ≤ fdsObj n μ lam w a p t τ

def fdsO {β : Type*} (n : ℕ) (μ lam : ℕ → ℝ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ)
    (τ : ℕ → ℕ) : Prop :=
  fdsO1 n μ lam w a p t τ ∧ ∀ τ', fdsO1 n μ lam w a p t τ' →
    fdsObj n (fun _ => (1:ℝ)) lam w a p t τ' ≤ fdsObj n (fun _ => (1:ℝ)) lam w a p t τ

lemma fds_obj_update {β : Type*} (n : ℕ) (m lam : ℕ → ℝ) (w : β → ℝ → ℝ) (a : ℕ → β)
    (p t : ℕ → ℝ) (τ : ℕ → ℕ) (k c : ℕ) (hk : k < n) :
    fdsObj n m lam w a p t (Function.update τ k c) = fdsObj n m lam w a p t τ
      - m k * (lam k * fdsU w a p t (τ k) k + p (τ k)) + m k * (lam k * fdsU w a p t c k + p c) := by
  unfold fdsObj
  have hm : k ∈ Finset.range n := Finset.mem_range.mpr hk
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have : ∑ x ∈ (Finset.range n).erase k, m x * (lam x * fdsU w a p t (Function.update τ k c x) x
      + p (Function.update τ k c x)) =
      ∑ x ∈ (Finset.range n).erase k, m x * (lam x * fdsU w a p t (τ x) x + p (τ x)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  ring

lemma fds_S_update (n : ℕ) (τ : ℕ → ℕ) (k c : ℕ) (hS : τ ∈ fdsS n) (hk : k < n) (hc : c < n) :
    Function.update τ k c ∈ fdsS n := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS ⊢
  intro i
  by_cases hik : i = k
  · subst hik
    rw [Function.update_self]
    exact ⟨fun _ => hc, fun h => absurd hk (by omega)⟩
  · rw [Function.update_of_ne hik]
    exact hS i

lemma fds_feas_update {β : Type*} (n : ℕ) (w : β → ℝ → ℝ) (a : ℕ → β) (p t : ℕ → ℝ)
    (τ : ℕ → ℕ) (k c : ℕ) (hF : fdsFeas n w a p t τ) (hk : k < n)
    (h1 : ∀ j < k, fdsU w a p t (τ j) k ≤ fdsU w a p t c k)
    (h2 : ∀ i < n, k < i → fdsU w a p t c i ≤ fdsU w a p t (τ i) i)
    (h3 : 0 ≤ fdsU w a p t c k) : fdsFeas n w a p t (Function.update τ k c) := by
  constructor
  · intro i hi j hj
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact h1 j hj
    · rw [Function.update_of_ne hik]
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_self]
        exact h2 i hi (by omega)
      · rw [Function.update_of_ne hjk]
        exact hF.1 i hi j hj
  · intro i hi
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      exact h3
    · rw [Function.update_of_ne hik]
      exact hF.2 i hi

lemma fds_M1 {β : Type*} (n : ℕ) (t : ℕ → ℝ) (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
           w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (a i) (t k) ≤ w (a i) (t l))
    (p : ℕ → ℝ) (τ : ℕ → ℕ) (hS : τ ∈ fdsS n) (hF : fdsFeas n w a p t τ) (k : ℕ)
    (hg : fdsGood n le a τ k) (hk : k + 1 < n) :
    fdsFeas n w a p t (Function.update τ (k+1) (τ k)) := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  apply fds_feas_update n w a p t τ (k+1) (τ k) hF hk
  · intro j hj
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have hle := hg j k hjk.le le_rfl (by omega)
      have h1 := hID (τ j) ((hS j).1 (by omega)) (τ k) ((hS k).1 (by omega)) hle k (k+1)
        (by omega) hk
      have h2 := hF.1 k (by omega) j hjk
      simp only [fdsU] at h2 ⊢
      linarith
    · have : j = k := by omega
      subst this
      exact le_rfl
  · intro i hi hki
    exact hF.1 i hi k (by omega)
  · have h1 := hmono (τ k) ((hS k).1 (by omega)) k (k+1) (by omega) hk
    have h2 := hF.2 k (by omega)
    simp only [fdsU] at h2 ⊢
    linarith

lemma fds_M2 {β : Type*} (n : ℕ) (t : ℕ → ℝ) (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
           w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (p : ℕ → ℝ) (τ : ℕ → ℕ) (hS : τ ∈ fdsS n) (hF : fdsFeas n w a p t τ) (k : ℕ)
    (hk : k + 1 < n) (hyx : le (a (τ (k+1))) (a (τ k))) :
    fdsFeas n w a p t (Function.update τ k (τ (k+1))) := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  have hkey : fdsU w a p t (τ k) k ≤ fdsU w a p t (τ (k+1)) k := by
    have h1 := hID (τ (k+1)) ((hS _).1 hk) (τ k) ((hS k).1 (by omega)) hyx k (k+1) (by omega) hk
    have h2 := hF.1 (k+1) hk k (by omega)
    simp only [fdsU] at h2 ⊢
    linarith
  apply fds_feas_update n w a p t τ k (τ (k+1)) hF (by omega)
  · intro j hj
    exact le_trans (hF.1 k (by omega) j hj) hkey
  · intro i hi hki
    rcases Nat.lt_or_ge (k+1) i with h | h
    · exact hF.1 i hi (k+1) h
    · have : i = k + 1 := by omega
      subst this
      exact le_rfl
  · exact le_trans (hF.2 k (by omega)) hkey

lemma fds_bracket (lk lk1 D D' px py : ℝ) (h0 : 0 ≤ lk1) (hl : lk1 ≤ lk) (hD : 0 ≤ D)
    (hD' : D ≤ D') (h : -(lk1 * D) + (px - py) ≤ 0) : 0 ≤ lk * D' + (py - px) := by
  have e1 : lk * D ≤ lk * D' := mul_le_mul_of_nonneg_left hD' (by linarith)
  have e2 : lk1 * D ≤ lk * D := mul_le_mul_of_nonneg_right hl hD
  linarith

lemma fds_good_zero {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i)) (τ : ℕ → ℕ) (hS : τ ∈ fdsS n) : fdsGood n le a τ 0 := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  intro i j hij hj hjn
  have h1 : j = 0 := by omega
  have h2 : i = 0 := by omega
  subst h1; subst h2
  exact hrefl _ ((hS 0).1 hjn)

lemma fds_good_mono {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β) (τ : ℕ → ℕ)
    (m m' : ℕ) (hg : fdsGood n le a τ m) (h : m' ≤ m) : fdsGood n le a τ m' :=
  fun i j hij hj hjn => hg i j hij (le_trans hj h) hjn

lemma fds_good_congr {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β) (τ τ' : ℕ → ℕ)
    (m : ℕ) (hg : fdsGood n le a τ m) (h : ∀ i ≤ m, τ' i = τ i) : fdsGood n le a τ' m := by
  intro i j hij hj hjn
  rw [h i (le_trans hij hj), h j hj]
  exact hg i j hij hj hjn

lemma fds_good_succ {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i))
    (htrans : ∀ i < n, ∀ j < n, ∀ k < n, le (a i) (a j) → le (a j) (a k) → le (a i) (a k))
    (τ : ℕ → ℕ) (hS : τ ∈ fdsS n) (m : ℕ) (hg : fdsGood n le a τ m)
    (h : m + 1 < n → le (a (τ m)) (a (τ (m+1)))) : fdsGood n le a τ (m+1) := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  intro i j hij hj hjn
  rcases Nat.lt_or_ge m j with hmj | hmj
  · have : j = m + 1 := by omega
    subst this
    rcases Nat.lt_or_ge m i with hmi | hmi
    · have : i = m + 1 := by omega
      subst this
      exact hrefl _ ((hS _).1 hjn)
    · exact htrans _ ((hS i).1 (by omega)) _ ((hS m).1 (by omega)) _ ((hS _).1 hjn)
        (hg i m hmi le_rfl (by omega)) (h hjn)
  · exact hg i j hij hmj hjn

lemma fds_good_block {β : Type*} (n : ℕ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i))
    (τ : ℕ → ℕ) (hS : τ ∈ fdsS n) (k M : ℕ) (hg : fdsGood n le a τ k)
    (hb : ∀ l, k ≤ l → l ≤ M → τ l = τ k) : fdsGood n le a τ M := by
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  intro i j hij hj hjn
  rcases Nat.lt_or_ge k j with hkj | hkj
  · rw [hb j hkj.le hj]
    rcases Nat.lt_or_ge k i with hki | hki
    · rw [hb i hki.le (by omega)]
      exact hrefl _ ((hS k).1 (by omega))
    · exact hg i k hki le_rfl (by omega)
  · exact hg i j hij hkj hjn


lemma fds_swap {β : Type*} (n : ℕ) (t μ lam : ℕ → ℝ)
    (hμ : ∀ i < n, 0 ≤ μ i) (hlam0 : ∀ i < n, 0 ≤ lam i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (htot : ∀ i < n, ∀ j < n, le (a i) (a j) ∨ le (a j) (a i))
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
           w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (a i) (t k) ≤ w (a i) (t l))
    (p : ℕ → ℝ) (τ : ℕ → ℕ) (k : ℕ) (hO : fdsO n μ lam w a p t τ)
    (hg : fdsGood n le a τ k) (hk : k + 1 < n) (hnle : ¬ le (a (τ k)) (a (τ (k+1)))) :
    fdsO n μ lam w a p t (Function.update τ k (τ (k+1))) := by
  have hS : τ ∈ fdsS n := hO.1.1.1
  have hF : fdsFeas n w a p t τ := hO.1.1.2
  have hS' := hS
  simp only [fdsS, Set.mem_ofPred_eq] at hS'
  have hxn : τ k < n := (hS' k).1 (by omega)
  have hyn : τ (k+1) < n := (hS' (k+1)).1 hk
  have hyx : le (a (τ (k+1))) (a (τ k)) := (htot _ hxn _ hyn).resolve_left hnle
  have hF1 : fdsF n w a p t (Function.update τ (k+1) (τ k)) :=
    ⟨fds_S_update n τ (k+1) (τ k) hS hk hxn, fds_M1 n t w le a hID hmono p τ hS hF k hg hk⟩
  have e1 := fds_obj_update n μ lam w a p t τ (k+1) (τ k) hk
  have e1' := fds_obj_update n (fun _ => (1:ℝ)) lam w a p t τ (k+1) (τ k) hk
  simp only [one_mul] at e1'
  have hB1 : -(lam (k+1) * (fdsU w a p t (τ (k+1)) (k+1) - fdsU w a p t (τ k) (k+1)))
      + (p (τ k) - p (τ (k+1))) ≤ 0 := by
    by_contra hpos
    replace hpos := not_le.mp hpos
    have hJ : fdsObj n μ lam w a p t τ ≤ fdsObj n μ lam w a p t (Function.update τ (k+1) (τ k)) := by
      have := mul_nonneg (hμ (k+1) hk) hpos.le
      rw [e1]
      nlinarith
    have hO1 : fdsO1 n μ lam w a p t (Function.update τ (k+1) (τ k)) :=
      ⟨hF1, fun τ' h => le_trans (hO.1.2 τ' h) hJ⟩
    have := hO.2 _ hO1
    rw [e1'] at this
    linarith
  have hD : 0 ≤ fdsU w a p t (τ (k+1)) (k+1) - fdsU w a p t (τ k) (k+1) := by
    have := hF.1 (k+1) hk k (by omega)
    linarith
  have hD' : fdsU w a p t (τ (k+1)) (k+1) - fdsU w a p t (τ k) (k+1) ≤
      fdsU w a p t (τ (k+1)) k - fdsU w a p t (τ k) k := by
    have h1 := hID (τ (k+1)) hyn (τ k) hxn hyx k (k+1) (by omega) hk
    simp only [fdsU]
    linarith
  have hB2 := fds_bracket (lam k) (lam (k+1)) _ _ (p (τ k)) (p (τ (k+1))) (hlam0 (k+1) hk)
    (hlam k (k+1) (by omega) hk) hD hD' hB1
  have hF2 : fdsF n w a p t (Function.update τ k (τ (k+1))) :=
    ⟨fds_S_update n τ k (τ (k+1)) hS (by omega) hyn, fds_M2 n t w le a hID p τ hS hF k hk hyx⟩
  have e2 := fds_obj_update n μ lam w a p t τ k (τ (k+1)) (by omega)
  have e2' := fds_obj_update n (fun _ => (1:ℝ)) lam w a p t τ k (τ (k+1)) (by omega)
  simp only [one_mul] at e2'
  have hJ2 : fdsObj n μ lam w a p t τ ≤ fdsObj n μ lam w a p t (Function.update τ k (τ (k+1))) := by
    have := mul_nonneg (hμ k (by omega)) hB2
    rw [e2]
    nlinarith
  have hJ2' : fdsObj n (fun _ => (1:ℝ)) lam w a p t τ ≤
      fdsObj n (fun _ => (1:ℝ)) lam w a p t (Function.update τ k (τ (k+1))) := by
    rw [e2']
    linarith
  exact ⟨⟨hF2, fun τ' h => le_trans (hO.1.2 τ' h) hJ2⟩, fun τ' h => le_trans (hO.2 τ' h) hJ2'⟩


lemma fds_main {β : Type*} (n : ℕ) (t μ lam : ℕ → ℝ)
    (hμ : ∀ i < n, 0 ≤ μ i) (hlam0 : ∀ i < n, 0 ≤ lam i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i))
    (htrans : ∀ i < n, ∀ j < n, ∀ k < n, le (a i) (a j) → le (a j) (a k) → le (a i) (a k))
    (htot : ∀ i < n, ∀ j < n, le (a i) (a j) ∨ le (a j) (a i))
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
           w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (a i) (t k) ≤ w (a i) (t l))
    (p : ℕ → ℝ) (τ0 : ℕ → ℕ) (h0 : fdsF n w a p t τ0) :
    ∃ τ, fdsF n w a p t τ ∧ fdsGood n le a τ n ∧
      fdsObj n μ lam w a p t τ0 ≤ fdsObj n μ lam w a p t τ := by
  have hFfin : {τ | fdsF n w a p t τ}.Finite := (fdsS_finite n).subset (fun τ h => h.1)
  obtain ⟨τA, hA, hAmax⟩ := Set.exists_max_image {τ | fdsF n w a p t τ}
    (fdsObj n μ lam w a p t) hFfin ⟨τ0, h0⟩
  have hO1fin : {τ | fdsO1 n μ lam w a p t τ}.Finite := hFfin.subset (fun τ h => h.1)
  obtain ⟨τB, hB, hBmax⟩ := Set.exists_max_image {τ | fdsO1 n μ lam w a p t τ}
    (fdsObj n (fun _ => (1:ℝ)) lam w a p t) hO1fin ⟨τA, hA, fun τ' h => hAmax τ' h⟩
  have hOB : fdsO n μ lam w a p t τB := ⟨hB, fun τ' h => hBmax τ' h⟩
  have hcasc : ∀ m c k, ∀ τ, fdsO n μ lam w a p t τ → fdsGood n le a τ k → k ≤ m → m + 1 < n →
      (∀ l, k < l → l ≤ m + 1 → τ l = c) → ¬ le (a (τ k)) (a c) →
      ∃ τ', fdsO n μ lam w a p t τ' ∧ fdsGood n le a τ' (m+1) := by
    intro m c k
    induction k with
    | zero =>
      intro τ hO hg hkm hmn hblock hnle
      have hc : τ 1 = c := hblock 1 (by omega) (by omega)
      have hnle' : ¬ le (a (τ 0)) (a (τ (0+1))) := by rw [hc]; exact hnle
      have hO2 := fds_swap n t μ lam hμ hlam0 hlam w le a htot hID hmono p τ 0 hO hg
        (by omega) hnle'
      refine ⟨_, hO2, ?_⟩
      apply fds_good_block n le a hrefl _ hO2.1.1.1 0 (m+1)
        (fds_good_zero n le a hrefl _ hO2.1.1.1)
      intro l _ hl
      rw [Function.update_self]
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), hblock l h hl, hc]
    | succ k ih =>
      intro τ hO hg hkm hmn hblock hnle
      have hc : τ (k+2) = c := hblock (k+2) (by omega) (by omega)
      have hnle' : ¬ le (a (τ (k+1))) (a (τ (k+1+1))) := by rw [hc]; exact hnle
      have hO2 := fds_swap n t μ lam hμ hlam0 hlam w le a htot hID hmono p τ (k+1) hO hg
        (by omega) hnle'
      have hgk : fdsGood n le a (Function.update τ (k+1) (τ (k+1+1))) k := by
        apply fds_good_congr n le a τ _ k (fds_good_mono n le a τ (k+1) k hg (by omega))
        intro i hi
        rw [Function.update_of_ne (by omega)]
      have hval : ∀ l, k < l → l ≤ m + 1 → Function.update τ (k+1) (τ (k+1+1)) l = c := by
        intro l h1 h2
        by_cases hl : l = k + 1
        · subst hl; rw [Function.update_self, hc]
        · rw [Function.update_of_ne hl]; exact hblock l (by omega) h2
      by_cases hle : le (a (τ k)) (a c)
      · refine ⟨_, hO2, ?_⟩
        have hgk1 := fds_good_succ n le a hrefl htrans _ hO2.1.1.1 k hgk (by
          intro _
          rw [Function.update_of_ne (by omega), hval (k+1) (by omega) (by omega)]
          exact hle)
        apply fds_good_block n le a hrefl _ hO2.1.1.1 (k+1) (m+1) hgk1
        intro l h1 h2
        rw [hval l (by omega) h2, hval (k+1) (by omega) (by omega)]
      · apply ih _ hO2 hgk (by omega) hmn hval
        rw [Function.update_of_ne (by omega)]
        exact hle
  have hall : ∀ m, ∃ τ, fdsO n μ lam w a p t τ ∧ fdsGood n le a τ m := by
    intro m
    induction m with
    | zero => exact ⟨τB, hOB, fds_good_zero n le a hrefl τB hOB.1.1.1⟩
    | succ m ih =>
      obtain ⟨τ, hO, hg⟩ := ih
      by_cases h : m + 1 < n
      · by_cases hle : le (a (τ m)) (a (τ (m+1)))
        · exact ⟨τ, hO, fds_good_succ n le a hrefl htrans τ hO.1.1.1 m hg (fun _ => hle)⟩
        · exact hcasc m (τ (m+1)) m τ hO hg le_rfl h
            (fun l h1 h2 => by rw [show l = m + 1 by omega]) hle
      · exact ⟨τ, hO, fds_good_succ n le a hrefl htrans τ hO.1.1.1 m hg
          (fun h' => absurd h' h)⟩
  obtain ⟨τ, hO, hg⟩ := hall n
  exact ⟨τ, hO.1.1, hg, hO.1.2 τ0 h0⟩

end

theorem solution {β : Type*} (n : ℕ) (t μ lam : ℕ → ℝ)
    (ht : ∀ i j, i < j → j < n → t i < t j)
    (hμ : ∀ i < n, 0 ≤ μ i) (hlam0 : ∀ i < n, 0 ≤ lam i)
    (hlam : ∀ i j, i ≤ j → j < n → lam j ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, μ i * lam i ≤ ∑ i ∈ Finset.range n, μ i)
    (w : β → ℝ → ℝ) (le : β → β → Prop) (a : ℕ → β)
    (hrefl : ∀ i < n, le (a i) (a i))
    (htrans : ∀ i < n, ∀ j < n, ∀ k < n, le (a i) (a j) → le (a j) (a k) → le (a i) (a k))
    (htot : ∀ i < n, ∀ j < n, le (a i) (a j) ∨ le (a j) (a i))
    (hID : ∀ i < n, ∀ j < n, le (a i) (a j) → ∀ k l, k ≤ l → l < n →
      w (a j) (t k) - w (a i) (t k) ≤ w (a j) (t l) - w (a i) (t l))
    (hmono : ∀ i < n, ∀ k l, k ≤ l → l < n → w (a i) (t k) ≤ w (a i) (t l))
    (p : ℕ → ℝ)
    (hdic : ∀ i < n, ∀ j < i, w (a j) (t i) - p j ≤ w (a i) (t i) - p i)
    (hir : ∀ i < n, 0 ≤ w (a i) (t i) - p i) :
    ∃ σ : ℕ → ℕ, (∀ i < n, σ i < n) ∧ (∀ i j, i ≤ j → j < n → le (a (σ i)) (a (σ j))) ∧
      ∑ i ∈ Finset.range n, μ i * (lam i * (w (a i) (t i) - p i) + p i) ≤
        ∑ i ∈ Finset.range n, μ i * (w (a (σ i)) (t i) - (1 - lam i) *
          ∑ j ∈ Finset.range i, (w (a (σ j)) (t (j + 1)) - w (a (σ j)) (t j))) := by
  let τ0 : ℕ → ℕ := fun i => if i < n then i else 0
  have hτ0 : ∀ i < n, τ0 i = i := fun i hi => if_pos hi
  have h0S : τ0 ∈ fdsS n := by
    simp only [fdsS, Set.mem_ofPred_eq]
    intro i
    refine ⟨fun hi => by rw [hτ0 i hi]; exact hi, fun hi => ?_⟩
    show (if i < n then i else 0) = 0
    rw [if_neg (by omega)]
  have h0F : fdsFeas n w a p t τ0 := by
    constructor
    · intro i hi j hj
      simp only [fdsU]
      rw [hτ0 i hi, hτ0 j (by omega)]
      exact hdic i hi j hj
    · intro i hi
      simp only [fdsU]
      rw [hτ0 i hi]
      exact hir i hi
  obtain ⟨τ, hF, hg, hJ⟩ := fds_main n t μ lam hμ hlam0 hlam w le a hrefl htrans htot hID hmono p
    τ0 ⟨h0S, h0F⟩
  have hS := hF.1
  simp only [fdsS, Set.mem_ofPred_eq] at hS
  refine ⟨τ, fun i hi => (hS i).1 hi, fun i j hij hj => hg i j hij hj.le hj, ?_⟩
  have hL : ∑ i ∈ Finset.range n, μ i * (lam i * (w (a i) (t i) - p i) + p i) =
      fdsObj n μ lam w a p t τ0 := by
    unfold fdsObj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hτ0 i (Finset.mem_range.mp hi)]
    rfl
  rw [hL]
  exact le_trans hJ (fds_upper n t μ lam hμ hlam hsum w a p τ hF.2)
