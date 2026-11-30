-- Prove2me | solution 1 for GlobalTheory.CompactHarm.rows_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:17.376837+00:00
-- url     : https://prove2.me/submissions/b139e665-47bb-47f9-a479-c722f201011d

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_26.hex_1c.Thm_GlobalTheory_CompactHarm_row_degree
import Theorems.hex_dd.hex_03.Thm_GlobalTheory_CompactHarm_row_invariant
import Theorems.hex_31.hex_8a.Thm_GlobalTheory_CompactHarm_rows_le
import Theorems.hex_fc.hex_a2.Thm_GlobalTheory_Capelli_casimir_mixedOp
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_Harm_HighestUnique_casimir_rows
import Theorems.hex_65.hex_65.Thm_GlobalTheory_Harm_HighestUnique_sum_filter_pad
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Harm_HighestUnique_sum_filter_pad_rev
import Theorems.hex_0a.hex_e6.Thm_GlobalTheory_Harm_HighestUnique_weight_of_mem_support
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_Harm_antitone_mixedWeight
import Theorems.hex_91.hex_27.Thm_GlobalTheory_Harm_casimir_value_mixedWeight
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_Harm_casimir_value_strict
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_Harm_mixedWeight_apply
import Theorems.hex_08.hex_a8.Thm_GlobalTheory_Harm_sum_dite_lt
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_Harm_sum_dite_rev_lt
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
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (z : Fin p × Fin m → σ) (hz : Function.Injective z)
    (y : Fin q × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (a : Fin p → ℕ) (b : Fin q → ℕ) (ha : Antitone a) (hb : Antitone b)
    (ha0 : ∀ c, 0 < a c) (hb0 : ∀ c, 0 < b c) (κ : Fin m → ℤ) (hκ : Antitone κ)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0)
    (hJ : JointTop z y (fun i => κ i) (fun c => a c) (fun d => b d) P) :
    p + q ≤ m ∧ κ = mixedWeight m a b := by
  classical
  obtain ⟨hup, hwt, g3, g4, g5, g6, hharm⟩ := hJ
  have hrz : ∀ i, ∀ s ∈ P.support, ∑ k, s (z (i, k)) = a i := fun i s hs =>
    Nat.cast_injective (R := ℂ) (row_degree z (g4 i) hs)
  have hry : ∀ i, ∀ s ∈ P.support, ∑ k, s (y (i, k)) = b i := fun i s hs =>
    Nat.cast_injective (R := ℂ) (row_degree y (g6 i) hs)
  have hiz := fun i j hij => (row_invariant z hz P hij).1 (g3 i j hij)
  have hiy := fun i j hij => (row_invariant y hy P hij).1 (g5 i j hij)
  have hp := rows_le z hz hP a ha0 hrz hiz
  have hq := rows_le y hy hP b hb0 hry hiy
  set A : Fin m → ℤ := fun i => if h : (i : ℕ) < p then (a ⟨i, h⟩ : ℤ) else 0 with hA
  set B : Fin m → ℤ := fun i => if h : m - 1 - (i : ℕ) < q then (b ⟨m - 1 - i, h⟩ : ℤ) else 0
    with hB
  have hA0 : ∀ i, 0 ≤ A i := fun i => by simp only [hA]; split_ifs <;> positivity
  have hB0 : ∀ i, 0 ≤ B i := fun i => by simp only [hB]; split_ifs <;> positivity
  have hmw : mixedWeight m a b = fun i => A i - B i := rfl
  have c := casimir_mixedOp z hz y hy hzy P
  rw [casimir_on_highest _ (mixedOp_lie z hz y hy hzy) P κ hup hwt,
    casimir_rows z hz a hrz hiz, casimir_rows y hy b hry hiy] at c
  simp only [hharm, mul_zero, Finset.sum_const_zero, smul_zero, sub_zero] at c
  rw [← add_smul, ← Int.cast_add] at c
  have c' := Int.cast_injective (smul_left_injective ℂ hP c)
  have ca := casimir_value_mixedWeight (m := m) (q := 0) hp a Fin.elim0
  have cb := casimir_value_mixedWeight (m := m) (p := 0) (by omega) Fin.elim0 b
  have ea : mixedWeight m a (Fin.elim0 : Fin 0 → ℕ) = A := by
    funext i; simp [mixedWeight_apply, hA]
  have eb : mixedWeight m (Fin.elim0 : Fin 0 → ℕ) b = fun i => -B i := by
    funext i; simp [mixedWeight_apply, hB]
  rw [ea] at ca
  rw [eb] at cb
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, zero_add] at ca cb
  rw [← ca, ← cb] at c'
  have hid : ∑ i : Fin m, (A i - B i) * (A i - B i + m - 1 - 2 * (i : ℕ)) =
      ∑ i : Fin m, κ i * (κ i + m - 1 - 2 * (i : ℕ)) - 2 * ∑ i, A i * B i := by
    rw [c', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAB : 0 ≤ ∑ i, A i * B i := Finset.sum_nonneg fun i _ => mul_nonneg (hA0 i) (hB0 i)
  obtain ⟨s, hm⟩ := support_nonempty.2 hP
  have hw := fun k => weight_of_mem_support z y (hwt k) hm
  have hsa : ∑ k, ∑ i, (s (z (i, k)) : ℤ) = ∑ i, (a i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hrz i s hm
  have hsb : ∑ k, ∑ i, (s (y (i, k)) : ℤ) = ∑ i, (b i : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hry i s hm
  have hκe : κ = mixedWeight m a b := by
    refine casimir_value_strict κ _ hκ (antitone_mixedWeight m ha hb) (fun i => ?_) ?_ ?_
    · have h₁ := column_degree_le z hz P a hrz hiz
        (Finset.univ.filter fun k : Fin m => (k : ℕ) < i) s hm
      have h₂ := column_degree_le y hy P b hry hiy
        (Finset.univ.filter fun k : Fin m => ¬ (k : ℕ) < i) s hm
      have c₁ : (Finset.univ.filter fun k : Fin m => (k : ℕ) < i).card = min m i :=
        Fin.card_filter_val_lt
      have c₂ : (Finset.univ.filter fun k : Fin m => ¬ (k : ℕ) < i).card = m - i := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun k : Fin m => (k : ℕ) < i)
        rw [c₁, Finset.card_univ, Fintype.card_fin] at this
        omega
      rw [c₁, Finset.filter_congr (q := fun j : Fin p => (j : ℕ) < i)
        (fun j _ => by have := j.2; omega), Finset.sum_comm] at h₁
      rw [c₂, Finset.sum_comm] at h₂
      rw [← Nat.cast_le (α := ℤ)] at h₁ h₂
      simp only [Nat.cast_sum] at h₁ h₂
      rw [← sum_filter_pad hp] at h₁
      rw [← sum_filter_pad_rev hq] at h₂
      have e₁ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => (k : ℕ) < i)
        fun k => ∑ j, (s (y (j, k)) : ℤ)
      have e₂ := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => (k : ℕ) < i)
        fun k => if h : m - 1 - (k : ℕ) < q then (b ⟨m - 1 - k, h⟩ : ℤ) else 0
      rw [sum_dite_rev_lt hq fun i => (b i : ℤ)] at e₂
      simp only [← hw, mixedWeight_apply, Finset.sum_sub_distrib]
      linarith
    · simp only [mixedWeight_apply, Finset.sum_sub_distrib]
      rw [sum_dite_lt hp fun i => (a i : ℤ), sum_dite_rev_lt hq fun i => (b i : ℤ),
        ← hsa, ← hsb, ← Finset.sum_sub_distrib]
      simp only [hw]
    · simp only [hmw]
      linarith
  refine ⟨?_, hκe⟩
  have h0 : ∑ i, A i * B i = 0 := by
    rw [hκe] at hid
    simp only [hmw] at hid
    linarith
  by_contra hlt
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hA0 i) (hB0 i)).1 h0
    ⟨p - 1, by omega⟩ (Finset.mem_univ _)
  simp only [hA, hB] at this
  rw [dif_pos (by omega), dif_pos (by omega)] at this
  exact absurd this (mul_pos (by exact_mod_cast ha0 _) (by exact_mod_cast hb0 _)).ne'
end GlobalTheory.CompactHarm
