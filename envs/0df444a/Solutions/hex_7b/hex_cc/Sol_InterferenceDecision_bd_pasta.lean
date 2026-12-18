-- Prove2me | solution 1 for InterferenceDecision.bd_pasta
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:24:51.662649+00:00
-- url     : https://prove2.me/submissions/19ba4496-0fae-4840-a44a-0be5ef98e679

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec

open Finset

namespace BSp
open InterferenceDecision

variable {K : ℕ}

/-- extend a Fin-vector to ℕ by 0 -/
def extv (v : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := if h : j < K + 1 then v ⟨j, h⟩ else 0

@[simp] lemma extv_coe (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : extv v m = v m := by
  simp [extv, m.isLt]

lemma extv_of_gt (v : Fin (K + 1) → ℝ) (j : ℕ) (hj : K < j) : extv v j = 0 := by
  simp [extv]; omega

lemma sum_fin_eq (g : ℕ → ℝ) : ∑ m : Fin (K + 1), g m = ∑ m ∈ range (K + 1), g m :=
  Fin.sum_univ_eq_sum_range g (K + 1)

/-- natural-index interarrival kernel -/
noncomputable def Mn (lam : ℝ) (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then (∏ κ ∈ Ioc k m, t κ / (lam + t κ)) * (lam / (lam + t k)) else 0

lemma interKernel_eq (P : Platform K) (m k : Fin (K + 1)) :
    P.interKernel m k = Mn P.lam (extv P.tau) m k := by
  unfold Platform.interKernel Mn
  have hle : (k ≤ m) ↔ ((k : ℕ) ≤ m) := Fin.le_iff_val_le_val
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (hle.1 h), extv_coe]
    congr 1
    refine Finset.prod_bij (fun κ _ => (κ : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_Ioc]
      exact ⟨hκ.1, hκ.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.lt_def.2 hb.1, Fin.le_iff_val_le_val.2 hb.2⟩
    · intro κ _; simp
  · rw [if_neg h, if_neg (fun h' => h (hle.2 h'))]

section nat
variable (lam : ℝ) (t : ℕ → ℝ)

lemma Mn_gt {m k : ℕ} (h : m < k) : Mn lam t m k = 0 := by
  simp [Mn]; omega

lemma Mn_self (m : ℕ) : Mn lam t m m = lam / (lam + t m) := by
  simp [Mn]

lemma Mn_succ {m k : ℕ} (h : k ≤ m) :
    Mn lam t (m + 1) k = t (m + 1) / (lam + t (m + 1)) * Mn lam t m k := by
  simp only [Mn, if_pos h, if_pos (Nat.le_succ_of_le h), Finset.prod_Ioc_succ_top h]
  ring

lemma Mn_nonneg (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (m k : ℕ) : 0 ≤ Mn lam t m k := by
  unfold Mn
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg; intro κ _
      exact div_nonneg (ht κ) (by linarith [ht κ])
    · exact div_nonneg hl.le (by linarith [ht k])
  · rfl

lemma Mn_rowsum (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), Mn lam t m k = 1 := by
  induction m with
  | zero => simp [Mn, ht0, hl.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Mn_self]
    rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
      ← Finset.mul_sum, ih]
    have : lam + t (m + 1) ≠ 0 := by linarith [ht (m + 1)]
    field_simp
    ring

/-- the telescoping identity behind PASTA -/
lemma pasta_nat (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (π a : ℕ → ℝ)
    (ha : ∀ m, lam * a m = lam * π m + π m * t m - π (m + 1) * t (m + 1)) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n + 1), lam * a m * Mn lam t m k =
      if n < k then 0 else lam * π k - lam / (lam + t k) * (π (n + 1) * t (n + 1)) *
        ∏ κ ∈ Ioc k n, t κ / (lam + t κ) := by
  have hpos : ∀ j, lam + t j ≠ 0 := fun j => by linarith [ht j]
  intro n
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Mn_self, lt_irrefl, if_false, Finset.Ioc_self, Finset.prod_empty, mul_one, ha]
      have := hpos 0
      field_simp
      try ring
    · rw [Mn_gt lam t hk, if_pos hk]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_trichotomy (n + 1) k with h | h | h
    · rw [if_pos (by omega), if_pos h, Mn_gt lam t h]; ring
    · subst h
      rw [if_pos (by omega), if_neg (lt_irrefl _), Mn_self, Finset.Ioc_self, Finset.prod_empty, ha]
      have := hpos (n + 1)
      field_simp
      try ring
    · rw [if_neg (by omega), if_neg (by omega), Mn_succ lam t (by omega),
        Finset.prod_Ioc_succ_top (by omega : k ≤ n)]
      have hn : k ≤ n := by omega
      simp only [Mn, if_pos hn]
      rw [ha]
      have h1 := hpos (n + 1)
      field_simp
      try ring

end nat

lemma bookStep_eq (ν q : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    Platform.bookStep ν q m = extv ν m * (1 - extv q m) +
      (if (m : ℕ) = 0 then 0 else extv ν ((m : ℕ) - 1) * extv q ((m : ℕ) - 1)) := by
  unfold Platform.bookStep
  by_cases h : m = 0
  · subst h; simp [extv]
  · have hm : (m : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    rw [if_neg h, if_neg hm, extv_coe, extv_coe]
    have : ((m - 1 : Fin (K + 1)) : ℕ) = (m : ℕ) - 1 := by
      rw [Fin.coe_sub_one, if_neg h]
    rw [← this, extv_coe, extv_coe]

end BSp

open InterferenceDecision BSp in
theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (q : Fin (K + 1) → ℝ)
    (hq : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < q k) (hqK : q (Fin.last K) = 0) (k' : Fin (K + 1)) :
    ∑ m, Platform.bookStep (ctmcStationary (fun k => P.lam * q k) P.tau) q m * P.interKernel m k' =
      ctmcStationary (fun k => P.lam * q k) P.tau k' := by
  obtain ⟨_, hl, _, _, ⟨ht0, htp, _⟩⟩ := hP
  set π := ctmcStationary (fun k => P.lam * q k) P.tau with hπ
  have hspec := bd_ctmcStationary_spec (fun k => P.lam * q k) P.tau
    (fun k hk => mul_pos hl (hq k hk)) htp
  obtain ⟨_, _, hdb⟩ := hspec
  set t := extv P.tau with ht_def
  set πn := extv π
  set qn := extv q
  have htnn : ∀ j, 0 ≤ t j := by
    intro j; simp only [ht_def, extv]; split_ifs with h
    · by_cases h0 : (⟨j, h⟩ : Fin (K + 1)) = 0
      · rw [h0, ht0]
      · exact (htp _ h0).le
    · rfl
  have ht0' : t 0 = 0 := by simp [ht_def, extv]; exact ht0
  -- detailed balance on ℕ
  have hdbn : ∀ j, P.lam * qn j * πn j = πn (j + 1) * t (j + 1) := by
    intro j
    rcases lt_trichotomy j K with h | h | h
    · have := hdb ⟨j, h⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at this
      have e1 : πn (j + 1) = π ⟨j + 1, by omega⟩ := extv_coe π ⟨j + 1, by omega⟩
      have e2 : t (j + 1) = P.tau ⟨j + 1, by omega⟩ := extv_coe P.tau ⟨j + 1, by omega⟩
      have e3 : qn j = q ⟨j, by omega⟩ := extv_coe q ⟨j, by omega⟩
      have e4 : πn j = π ⟨j, by omega⟩ := extv_coe π ⟨j, by omega⟩
      rw [e1, e2, e3, e4, this]
    · subst h
      have : qn j = 0 := by
        have := extv_coe q (Fin.last j); simp only [Fin.val_last] at this
        show extv q j = 0; rw [this, hqK]
      show P.lam * extv q j * extv π j = extv π (j + 1) * extv P.tau (j + 1)
      rw [show extv q j = 0 from this, extv_of_gt π (j + 1) (by omega)]; ring
    · show P.lam * extv q j * extv π j = extv π (j + 1) * extv P.tau (j + 1)
      rw [extv_of_gt π _ (by omega), extv_of_gt π _ (by omega)]; ring
  set a : ℕ → ℝ := fun m => πn m * (1 - qn m) + (if m = 0 then 0 else πn (m - 1) * qn (m - 1)) with ha_def
  have ha : ∀ m, P.lam * a m = P.lam * πn m + πn m * t m - πn (m + 1) * t (m + 1) := by
    intro m
    simp only [ha_def]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp only [if_true, ht0']
      have := hdbn 0; simp only [zero_add] at this; nlinarith [this]
    · rw [if_neg (by omega)]
      have h1 := hdbn m
      have h2 := hdbn (m - 1)
      rw [Nat.sub_add_cancel h] at h2
      linear_combination (-1 : ℝ) * h1 + h2
  have key := pasta_nat P.lam t hl htnn πn a ha k' K
  have hz : πn (K + 1) = 0 := extv_of_gt π (K + 1) (by omega)
  rw [if_neg (by omega), hz, zero_mul, mul_zero, zero_mul, sub_zero] at key
  have hsum : ∑ m, Platform.bookStep π q m * P.interKernel m k' =
      ∑ m ∈ range (K + 1), a m * Mn P.lam t m k' := by
    rw [← sum_fin_eq (fun m => a m * Mn P.lam t m k')]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [bookStep_eq, interKernel_eq]
  rw [hsum]
  have : ∑ m ∈ range (K + 1), a m * Mn P.lam t m k' =
      (∑ m ∈ range (K + 1), P.lam * a m * Mn P.lam t m k') / P.lam := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun m _ => ?_); field_simp
  rw [this, key, show πn k' = π k' from extv_coe π k']; field_simp
