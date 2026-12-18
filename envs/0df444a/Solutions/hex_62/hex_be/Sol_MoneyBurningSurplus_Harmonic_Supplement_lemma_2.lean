-- Prove2me | solution 1 for MoneyBurningSurplus.Harmonic.Supplement.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T07:09:46.636106+00:00
-- url     : https://prove2.me/submissions/7f1aa6b4-6b0d-4c0d-86c5-49a09b55a6bd

import Mathlib
import Definitions.hex_ae.hex_bd.Def_MoneyBurningSurplus_Harmonic_Model
import Definitions.hex_cb.hex_53.Def_MoneyBurningSurplus_Harmonic_Supplement_Range

set_option autoImplicit false

open MoneyBurningSurplus.Harmonic MoneyBurningSurplus.Harmonic.Supplement

open Finset
open scoped BigOperators

variable {n : ℕ} {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]

private lemma valuation_nonneg {v : Fin n → O → ℝ}
    (hv : AGT.IsValProfile valuationDomain v) (i : Fin n) (o : O) : 0 ≤ v i o := by
  exact hv i o

private lemma rangeMax_le' {S : Finset O} (hS : S.Nonempty) {g : O → ℝ} {B : ℝ}
    (hg : ∀ o ∈ S, g o ≤ B) : rangeMax S g ≤ B := by
  unfold rangeMax
  simp only [dif_pos hS]
  exact Finset.sup'_le hS g hg

private lemma le_rangeMax' {S : Finset O} {g : O → ℝ} {o : O}
    (ho : o ∈ S) : g o ≤ rangeMax S g := by
  unfold rangeMax
  simp only [dif_pos (show S.Nonempty from ⟨o, ho⟩)]
  exact Finset.le_sup' g ho

private lemma rangeMax_nonneg' {S : Finset O} {g : O → ℝ}
    (hg : ∀ o ∈ S, 0 ≤ g o) : 0 ≤ rangeMax S g := by
  by_cases hS : S.Nonempty
  · rw [rangeMax, dif_pos hS]
    obtain ⟨o, ho⟩ := hS
    exact (hg o ho).trans (Finset.le_sup' (s := S) (f := g) ho)
  · rw [rangeMax, dif_neg hS]

private lemma sum_erase_le_total {v : Fin n → O → ℝ}
    (hv : AGT.IsValProfile valuationDomain v) (i : Fin n) (o : O) :
    (∑ j ∈ Finset.univ.erase i, v j o) ≤ ∑ j, v j o := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact le_add_of_nonneg_right (valuation_nonneg hv i o)

private lemma rangeMaximizers_nonempty' (S : Finset O)
    (hS : S.Nonempty) (T : Finset (Fin n)) (v : Fin n → O → ℝ) :
    (rangeMaximizers S v T).Nonempty := by
  obtain ⟨o, ho, heq⟩ := Finset.exists_mem_eq_sup' hS (fun o => ∑ i ∈ T, v i o)
  refine ⟨o, ?_⟩
  rw [rangeMaximizers, mem_filter]
  refine ⟨ho, ?_⟩
  unfold rangeWelfare rangeMax
  simp only [dif_pos hS, heq]

private lemma vcgOutcome_mem' (tb : Finset O → O) (htb : IsTieBreak tb)
    (S : Finset O) (hS : S.Nonempty) (T : Finset (Fin n)) (v : Fin n → O → ℝ) :
    rangeVCGOutcome tb S T v ∈ S := by
  have hmax := rangeMaximizers_nonempty' S hS T v
  exact (mem_filter.mp (htb _ hmax)).1

private lemma vcgOutcome_max' (tb : Finset O → O) (htb : IsTieBreak tb)
    (S : Finset O) (hS : S.Nonempty) (T : Finset (Fin n)) (v : Fin n → O → ℝ) :
    (∑ j ∈ T, v j (rangeVCGOutcome tb S T v)) = rangeWelfare S v T := by
  have hmax := rangeMaximizers_nonempty' S hS T v
  exact (mem_filter.mp (htb _ hmax)).2

private lemma rangeWelfare_le_global' (S : Finset O) (hS : S.Nonempty)
    (T : Finset (Fin n)) (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v) :
    rangeWelfare S v T ≤ rangeWelfare S v Finset.univ := by
  unfold rangeWelfare
  apply rangeMax_le' hS
  intro o ho
  by_cases hT : T = Finset.univ
  · subst hT
    simpa using le_rangeMax' (g := fun o => ∑ i, v i o) ho
  · have hi : ∃ i : Fin n, i ∉ T := by
      by_contra hn
      push_neg at hn
      exact hT (Finset.eq_univ_of_forall hn)
    obtain ⟨i, hi⟩ := hi
    have hsub : T ⊆ Finset.univ.erase i := Finset.subset_erase.mpr ⟨Finset.subset_univ T, hi⟩
    calc
      (∑ j ∈ T, v j o) ≤ ∑ j ∈ Finset.univ.erase i, v j o :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => valuation_nonneg hv j o)
      _ ≤ ∑ j, v j o := sum_erase_le_total hv i o
      _ ≤ rangeMax S (fun o => ∑ i, v i o) := by simpa using le_rangeMax' (g := fun o => ∑ i, v i o) ho

private lemma utility_identity' (tb : Finset O → O) (htb : IsTieBreak tb)
    (S : Finset O) (hS : S.Nonempty) (v : Fin n → O → ℝ) (i : Fin n) :
    v i (rangeVCGOutcome tb S Finset.univ v) - rangeVCGPay tb S Finset.univ i v =
      rangeWelfare S v Finset.univ - rangeWelfare S v (Finset.univ.erase i) := by
  rw [rangeVCGPay, if_pos (Finset.mem_univ i)]
  have hs : (∑ j ∈ Finset.univ.erase i, v j (rangeVCGOutcome tb S Finset.univ v)) =
      (∑ j, v j (rangeVCGOutcome tb S Finset.univ v)) -
        v i (rangeVCGOutcome tb S Finset.univ v) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  rw [hs, vcgOutcome_max' tb htb S hS Finset.univ v]
  ring

private lemma utility_nonneg' (tb : Finset O → O) (htb : IsTieBreak tb)
    (S : Finset O) (hS : S.Nonempty) (v : Fin n → O → ℝ)
    (hv : AGT.IsValProfile valuationDomain v) (i : Fin n) :
    0 ≤ v i (rangeVCGOutcome tb S Finset.univ v) - rangeVCGPay tb S Finset.univ i v := by
  rw [utility_identity' tb htb S hS]
  exact sub_nonneg.mpr (rangeWelfare_le_global' S hS (Finset.univ.erase i) v hv)

private lemma utility_eq_val_of_same' (tb : Finset O → O) (htb : IsTieBreak tb)
    (S : Finset O) (hS : S.Nonempty) (v : Fin n → O → ℝ) (i : Fin n)
    (hi : rangeVCGOutcome tb S (Finset.univ.erase i) v =
      rangeVCGOutcome tb S Finset.univ v) :
    v i (rangeVCGOutcome tb S Finset.univ v) - rangeVCGPay tb S Finset.univ i v =
      v i (rangeVCGOutcome tb S Finset.univ v) := by
  rw [utility_identity' tb htb S hS, ← vcgOutcome_max' tb htb S hS (Finset.univ.erase i) v, hi]
  have htot : rangeWelfare S v Finset.univ = ∑ j, v j (rangeVCGOutcome tb S Finset.univ v) :=
    (vcgOutcome_max' tb htb S hS Finset.univ v).symm
  rw [htot, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  ring

theorem solution
    {n : ℕ} (hn : 2 ≤ n) {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (tb : Finset O → O) (htb : IsTieBreak tb)
    (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v)
    (S : Finset O) (hS : S.Nonempty) :
    outcomeGap tb S v ≤
      ∑ i : Fin n, (v i (rangeVCGOutcome tb S Finset.univ v) -
        rangeVCGPay tb S Finset.univ i v) := by
  classical
  by_cases hother : ∃ i : Fin n,
      rangeVCGOutcome tb S (Finset.univ.erase i) v ≠ rangeVCGOutcome tb S Finset.univ v
  · obtain ⟨i, hi⟩ := hother
    have hleft := vcgOutcome_max' tb htb S hS (Finset.univ.erase i) v
    have hmem : rangeVCGOutcome tb S (Finset.univ.erase i) v ∈
        S.erase (rangeVCGOutcome tb S Finset.univ v) :=
      mem_erase.mpr ⟨hi, vcgOutcome_mem' tb htb S hS (Finset.univ.erase i) v⟩
    have hR : rangeWelfare S v (Finset.univ.erase i) ≤
        rangeMax (S.erase (rangeVCGOutcome tb S Finset.univ v)) (fun o => ∑ j, v j o) := by
      rw [← hleft]
      have h_le : (∑ j, v j (rangeVCGOutcome tb S (Finset.univ.erase i) v)) ≤
          rangeMax (S.erase (rangeVCGOutcome tb S Finset.univ v)) (fun o => ∑ j, v j o) :=
        le_rangeMax' (g := fun o => ∑ j, v j o) hmem
      exact le_trans (sum_erase_le_total hv i _) h_le
    have hu : outcomeGap tb S v ≤
        v i (rangeVCGOutcome tb S Finset.univ v) - rangeVCGPay tb S Finset.univ i v := by
      rw [utility_identity' tb htb S hS]
      unfold outcomeGap rangeWelfare at *
      linarith
    exact hu.trans (Finset.single_le_sum (fun j _ => utility_nonneg' tb htb S hS v hv j)
      (Finset.mem_univ i))
  · push_neg at hother
    have hsum : (∑ i : Fin n, (v i (rangeVCGOutcome tb S Finset.univ v) -
        rangeVCGPay tb S Finset.univ i v)) = rangeWelfare S v Finset.univ := by
      rw [← vcgOutcome_max' tb htb S hS Finset.univ v]
      apply Finset.sum_congr rfl
      intro i hi
      exact utility_eq_val_of_same' tb htb S hS v i (hother i)
    have hnonneg : 0 ≤ rangeMax (S.erase (rangeVCGOutcome tb S Finset.univ v))
        (fun o => ∑ j, v j o) := by
      apply rangeMax_nonneg'
      intro o ho
      exact Finset.sum_nonneg fun j _ => valuation_nonneg hv j o
    unfold outcomeGap
    rw [hsum]
    change rangeWelfare S v Finset.univ - _ ≤ rangeWelfare S v Finset.univ
    exact sub_le_self _ hnonneg

#print axioms solution
