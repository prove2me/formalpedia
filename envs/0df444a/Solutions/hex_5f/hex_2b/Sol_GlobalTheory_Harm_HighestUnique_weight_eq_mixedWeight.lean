-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.weight_eq_mixedWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:07.084617+00:00
-- url     : https://prove2.me/submissions/66510e9a-0fca-4225-9cbf-4ad2a651259a

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_0a.hex_e6.Thm_GlobalTheory_Harm_HighestUnique_weight_of_mem_support
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_Harm_HighestUnique_casimir_rows
import Theorems.hex_65.hex_65.Thm_GlobalTheory_Harm_HighestUnique_sum_filter_pad
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Harm_HighestUnique_sum_filter_pad_rev
import Theorems.hex_fc.hex_a2.Thm_GlobalTheory_Capelli_casimir_mixedOp
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_Harm_antitone_mixedWeight
import Theorems.hex_91.hex_27.Thm_GlobalTheory_Harm_casimir_value_mixedWeight
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_Harm_casimir_value_strict
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_Harm_mixedWeight_apply
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_Harm_sum_dite_rev_lt
import Theorems.hex_50.hex_33.Thm_GlobalTheory_Harm_sum_mixedWeight
import Theorems.hex_3d.hex_e2.Thm_GlobalTheory_casimir_on_highest
import Theorems.hex_c1.hex_7d.Thm_GlobalTheory_column_degree_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
variable [DecidableEq σ] (h : p + q ≤ n) (z : Fin p × Fin n → σ) (hz : Function.Injective z)
  (y : Fin q × Fin n → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
  {P : MvPolynomial σ K} (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a) (hb : Antitone b)
  (hrz : ∀ i, ∀ m ∈ P.support, ∑ k, m (z (i, k)) = a i)
  (hry : ∀ i, ∀ m ∈ P.support, ∑ k, m (y (i, k)) = b i)
  (hiz : ∀ i j : Fin p, i < j → ∀ t : K,
    bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P)
  (hiy : ∀ i j : Fin q, i < j → ∀ t : K,
    bind₁ (fun s => X s + ∑ k, if s = y (j, k) then C t * X (y (i, k)) else 0) P = P)
  (hharm : ∀ i j, ∑ l, pderiv (z (i, l)) (pderiv (y (j, l)) P) = 0)
  (κ : Fin n → ℤ) (hκ : Antitone κ)
  (hup : ∀ k l, k < l → mixedOp K z y k l P = 0)
  (hwt : ∀ k, mixedOp K z y k k P = (κ k : K) • P)
include h hz hy hzy ha hb hrz hry hiz hiy hharm hκ hup hwt
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution (hP : P ≠ 0) : κ = mixedWeight n a b := by
  obtain ⟨m, hm⟩ := support_nonempty.2 hP
  have hw := fun k => weight_of_mem_support z y (hwt k) hm
  have hsa : ∑ k, ∑ i, (m (z (i, k)) : ℤ) = ∑ i, (a i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hrz i m hm
  have hsb : ∑ k, ∑ i, (m (y (i, k)) : ℤ) = ∑ i, (b i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hry i m hm
  refine casimir_value_strict κ _ hκ (antitone_mixedWeight n ha hb) (fun i => ?_) ?_ (le_of_eq ?_)
  · have h₁ := column_degree_le z hz P a hrz hiz
      (Finset.univ.filter fun k : Fin n => (k : ℕ) < i) m hm
    have h₂ := column_degree_le y hy P b hry hiy
      (Finset.univ.filter fun k : Fin n => ¬ (k : ℕ) < i) m hm
    have c₁ : (Finset.univ.filter fun k : Fin n => (k : ℕ) < i).card = min n i :=
      Fin.card_filter_val_lt
    have c₂ : (Finset.univ.filter fun k : Fin n => ¬ (k : ℕ) < i).card = n - i := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun k : Fin n => (k : ℕ) < i)
      rw [c₁, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [c₁, Finset.filter_congr (q := fun j : Fin p => (j : ℕ) < i)
      (fun j _ => by have := j.2; omega), Finset.sum_comm] at h₁
    rw [c₂, Finset.sum_comm] at h₂
    rw [← Nat.cast_le (α := ℤ)] at h₁ h₂
    simp only [Nat.cast_sum] at h₁ h₂
    rw [← sum_filter_pad (show p ≤ n by omega)] at h₁
    rw [← sum_filter_pad_rev (show q ≤ n by omega)] at h₂
    have e₁ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < i)
      fun k => ∑ j, (m (y (j, k)) : ℤ)
    have e₂ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < i)
      fun k => if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0
    rw [sum_dite_rev_lt (show q ≤ n by omega) fun i => (b i : ℤ)] at e₂
    simp only [← hw, mixedWeight_apply, Finset.sum_sub_distrib]
    linarith
  · rw [sum_mixedWeight h, ← hsa, ← hsb, ← Finset.sum_sub_distrib]
    simp only [hw]
  · have c := casimir_mixedOp z hz y hy hzy P
    rw [casimir_on_highest _ (mixedOp_lie z hz y hy hzy) P κ hup hwt,
      casimir_rows z hz a hrz hiz, casimir_rows y hy b hry hiy] at c
    simp only [hharm, mul_zero, Finset.sum_const_zero, smul_zero, sub_zero] at c
    rw [← add_smul, ← Int.cast_add, ← casimir_value_mixedWeight h] at c
    exact (Int.cast_injective (smul_left_injective K hP c)).symm
end GlobalTheory.Harm.HighestUnique
