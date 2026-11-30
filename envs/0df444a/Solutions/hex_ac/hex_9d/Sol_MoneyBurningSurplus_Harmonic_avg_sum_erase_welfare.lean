-- Prove2me | solution 1 for MoneyBurningSurplus.Harmonic.avg_sum_erase_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:14.805072+00:00
-- url     : https://prove2.me/submissions/0b7df176-ca2b-4082-bc95-9bcecc699487

import Mathlib
import Definitions.hex_ae.hex_bd.Def_MoneyBurningSurplus_Harmonic_Model

namespace MBAvgAux
open MoneyBurningSurplus.Harmonic Finset

theorem sum_powersetCard_erase {n : ℕ} (f : Finset (Fin n) → ℝ) (k : ℕ) :
    (∑ R ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ∑ i ∈ R, f (R.erase i)) =
      ((n : ℝ) - k) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, f S := by
  classical
  rw [Finset.sum_comm' (t' := univ)
    (s' := fun i => ((univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun R => i ∈ R))
    (h := by intro R i; simp)]
  have key : ∀ i : Fin n,
      (∑ R ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun R => i ∈ R), f (R.erase i))
        = ∑ S ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S => i ∉ S), f S := by
    intro i
    refine Finset.sum_nbij' (fun R => R.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hR ⊢
      refine ⟨?_, by simp⟩
      rw [Finset.card_erase_of_mem hR.2, hR.1]; rfl
    · intro S hS
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
      refine ⟨?_, by simp⟩
      rw [Finset.card_insert_of_notMem hS.2, hS.1]
    · intro R hR
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hR
      exact Finset.insert_erase hR.2
    · intro S hS
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
      exact Finset.erase_insert hS.2
    · intro R _; rfl
  simp_rw [key]
  rw [Finset.sum_comm' (t' := (univ : Finset (Fin n)).powersetCard k)
    (s' := fun S => (univ : Finset (Fin n)).filter (fun i => i ∉ S))
    (h := by intro i S; simp [and_comm])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hc : ((univ : Finset (Fin n)).filter (fun i => i ∉ S)).card = n - k := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.1 hS).2]
  have hkn : k ≤ n := by
    have := (Finset.mem_powersetCard.1 hS)
    have h2 := Finset.card_le_univ S
    simp only [Fintype.card_fin] at h2
    omega
  rw [hc, Nat.cast_sub hkn]

end MBAvgAux

open MoneyBurningSurplus.Harmonic Finset MBAvgAux

theorem solution
    {n : ℕ} (hn : 2 ≤ n) {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]
    (v : Fin n → O → ℝ) (hv : AGT.IsValProfile valuationDomain v)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ)⁻¹ *
      (∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ R, welfare v (R.erase i)) =
      (k : ℝ) * avgWelfare v (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [sum_powersetCard_erase (fun S => welfare v S) m]
  simp only [avgWelfare, Nat.add_sub_cancel]
  -- (m+1) * C(n, m+1) = (n - m) * C(n, m)
  have hmn : m ≤ n := by omega
  have hrel : ((m : ℝ) + 1) * (Nat.choose n (m + 1) : ℝ) = ((n : ℝ) - m) * (Nat.choose n m : ℝ) := by
    have h := Nat.choose_succ_right_eq n m
    have : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by
      rw [h]
    push_cast [Nat.cast_sub hmn] at this
    linarith
  have hc1 : (Nat.choose n (m + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc0 : (Nat.choose n m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hC : (Nat.choose n (m + 1) : ℝ)⁻¹ * ((n : ℝ) - m) = ((m : ℝ) + 1) * (Nat.choose n m : ℝ)⁻¹ := by
    field_simp
    linarith
  push_cast
  calc (Nat.choose n (m + 1) : ℝ)⁻¹ * (((n : ℝ) - m) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, welfare v S)
      = ((Nat.choose n (m + 1) : ℝ)⁻¹ * ((n : ℝ) - m)) * ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, welfare v S := by ring
    _ = _ := by rw [hC]; ring

