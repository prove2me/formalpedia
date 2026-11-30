-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.notMem_vars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:36:17.894004+00:00
-- url     : https://prove2.me/submissions/90b9c136-4b92-4de3-aa9a-2157268037f2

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
import Theorems.hex_5f.hex_2b.Thm_GlobalTheory_Harm_HighestUnique_weight_eq_mixedWeight
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_Harm_mixedWeight_apply
import Theorems.hex_08.hex_a8.Thm_GlobalTheory_Harm_sum_dite_lt
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_Harm_sum_dite_rev_lt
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
theorem _root_.solution : (∀ i (k : Fin n), p ≤ k → z (i, k) ∉ P.vars) ∧
    ∀ j (k : Fin n), (k : ℕ) < n - q → y (j, k) ∉ P.vars := by
  by_cases hP : P = 0
  · simp [hP]
  obtain rfl := weight_eq_mixedWeight h z hz y hy hzy a b ha hb hrz hry hiz hiy hharm κ hκ hup hwt hP
  have key : ∀ m ∈ P.support, (∀ i (k : Fin n), p ≤ k → m (z (i, k)) = 0) ∧
      ∀ j (k : Fin n), (k : ℕ) < n - q → m (y (j, k)) = 0 := by
    intro m hm
    have hw := fun k => weight_of_mem_support z y (hwt k) hm
    have hsa : ∑ k, ∑ i, (m (z (i, k)) : ℤ) = ∑ i, (a i : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hrz i m hm
    have hsb : ∑ k, ∑ i, (m (y (i, k)) : ℤ) = ∑ i, (b i : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hry i m hm
    constructor
    · have h₁ : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          (if h : (k : ℕ) < p then (a ⟨k, h⟩ : ℤ) else 0) ≤ ∑ i, (m (z (i, k)) : ℤ) := by
        intro k _
        have h₂ := hw k
        have h₃ : 0 ≤ ∑ i, (m (y (i, k)) : ℤ) := by positivity
        have := k.2
        rw [mixedWeight_apply] at h₂
        split_ifs with hk
        · rw [dif_pos hk, dif_neg (by omega)] at h₂
          linarith
        · positivity
      have h₄ := (Finset.sum_eq_sum_iff_of_le h₁).1
        ((sum_dite_lt (by omega) fun i => (a i : ℤ)).trans hsa.symm)
      intro i k hk
      have h₅ := h₄ k (Finset.mem_univ _)
      rw [dif_neg (by omega), eq_comm,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h₅
      exact_mod_cast h₅ i (Finset.mem_univ _)
    · have h₁ : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          (if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0) ≤
            ∑ i, (m (y (i, k)) : ℤ) := by
        intro k _
        have h₂ := hw k
        have h₃ : 0 ≤ ∑ i, (m (z (i, k)) : ℤ) := by positivity
        have := k.2
        rw [mixedWeight_apply] at h₂
        split_ifs with hk
        · rw [dif_pos hk, dif_neg (by omega)] at h₂
          linarith
        · positivity
      have h₄ := (Finset.sum_eq_sum_iff_of_le h₁).1
        ((sum_dite_rev_lt (by omega) fun i => (b i : ℤ)).trans hsb.symm)
      intro i k hk
      have h₅ := h₄ k (Finset.mem_univ _)
      rw [dif_neg (by omega), eq_comm,
        Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at h₅
      exact_mod_cast h₅ i (Finset.mem_univ _)
  constructor
  · intro i k hk hv
    obtain ⟨m, hm, hv⟩ := (mem_vars_iff_mem_support _).1 hv
    exact Finsupp.mem_support_iff.1 hv ((key m hm).1 i k hk)
  · intro i k hk hv
    obtain ⟨m, hm, hv⟩ := (mem_vars_iff_mem_support _).1 hv
    exact Finsupp.mem_support_iff.1 hv ((key m hm).2 i k hk)
end GlobalTheory.Harm.HighestUnique
